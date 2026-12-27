import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s21080 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026943867054456839) (lf 155653) (lf 155653)) (node (lf 33538393350187) (lf 9150611991234194735176) (lf 33538393350187) (lf 33538393350187)) (node (lf 123709085573321) (lf 972885277557686292) (lf 123709085573321) (lf 123709085573321)) (lf 3318163)) (node (node (lf 7527046280383705464964) (lf 8486457122796149047324) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015642841255) (lf 9150593986731289870426) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558297154224275530) (lf 6272613645666841002010) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244369)) (node (node (lf 2214764553) (lf 1008900880974135340) (lf 2214764553) (lf 2214764553)) (node (lf 97926090784102505085681668) (lf 6125039683181291503624) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280612) (lf 7969930279830390702118) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3506557)) (node (node (lf 2886000675) (lf 7822320309438543102010) (lf 2886000675) (lf 2886000675)) (node (lf 128107132035269) (lf 7453160222693544607756) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315497005) (lf 1071978770393186374) (lf 7315497005) (lf 7315497005)) (lf 1116992772206690358))) (node (node (node (lf 1335435) (lf 1117019159478976523) (lf 1335435) (lf 1335435)) (node (lf 95119165653132) (lf 981896876067078220) (lf 95119165653132) (lf 95119165653132)) (node (lf 981901281160872082) (lf 828750302432985110) (lf 981901281160872082) (lf 981901281160872082)) (lf 3293455)) (node (node (lf 1695903) (lf 1008892085552283676) (lf 1695903) (lf 1695903)) (node (lf 11584834534455804051498) (lf 101164197519368) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1745053) (lf 882806692772347936) (lf 1745053) (lf 1745053)) (lf 3244383)) (node (node (lf 102815008776339) (lf 9150620983040286703660) (lf 102815008776339) (lf 102815008776339)) (node (lf 7822338331541218279556) (lf 6494001586253917896712) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407277777095) (lf 936849889374634032) (lf 131407277777095) (lf 131407277777095)) (lf 900805696441352220)) (node (node (lf 125905692565667) (lf 8412670162993851039802) (lf 125905692565667) (lf 125905692565667)) (node (lf 99739700883462732043010058) (lf 6494019602851450667020) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 811059) (lf 1116994970222804999))) (node (node (node (lf 13221798021) (lf 6863008536317934354460) (lf 13221798021) (lf 13221798021)) (node (lf 16040583343) (lf 1117009263874195540) (lf 16040583343) (lf 16040583343)) (node (lf 1777753) (lf 7453250300183650320406) (lf 1777753) (lf 1777753)) (lf 3391789)) (node (node (lf 14026940553) (lf 7379535393577343860780) (lf 14026940553) (lf 14026940553)) (node (lf 12819325103) (lf 630578715964833800) (lf 12819325103) (lf 12819325103)) (node (lf 123160269373598) (lf 1071947981785448484) (lf 123160269373598) (lf 123160269373598)) (lf 3408231)) (node (node (lf 10805813403) (lf 7822338321638029361206) (lf 10805813403) (lf 10805813403)) (node (lf 1035941177349128326) (lf 936849886690279432) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032807) (lf 130854635896894) (lf 8121032807) (lf 8121032807)) (lf 837764098019508268)) (node (node (lf 819750800901554310) (lf 9150593969139103825978) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713566560397) (lf 101165136265236) (lf 112713566560397) (lf 112713566560397)) (lf 8121147479) (lf 954875280248963148))) (node (node (node (lf 109960827576454) (lf 8486340029205837201436) (lf 109960827576454) (lf 109960827576454)) (node (lf 12282388627) (lf 1035947767908483158) (lf 12282388627) (lf 12282388627)) (node (lf 8120901717) (lf 7305793441184017317910) (lf 8120901717) (lf 8120901717)) (lf 3547567)) (node (node (lf 3691175955) (lf 9150485875051465343020) (lf 3691175955) (lf 3691175955)) (node (lf 13356277955) (lf 999873890375335944) (lf 13356277955) (lf 13356277955)) (node (lf 15101272225) (lf 7969786164642314584102) (lf 15101272225) (lf 15101272225)) (lf 3391859)) (node (node (lf 12819095707) (lf 100062672371766) (lf 12819095707) (lf 12819095707)) (node (lf 57729259970569) (lf 8191327221019652587528) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 999917876880851032) (lf 128108541542600) (lf 128108541542600)) (lf 918834388870463542)) (node (node (lf 1333122666856742920) (lf 954873079279550536) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 14966972619) (lf 909815090625380372) (lf 14966972619) (lf 14966972619)) (lf 1693419988130267224) (lf 1117009265149542484)))) (node (node (node (node (lf 548883) (lf 1035951068926492768) (lf 548883) (lf 548883)) (node (lf 33538393350181) (lf 8043735291414593568844) (lf 33538393350181) (lf 33538393350181)) (node (lf 941365585509941392) (lf 130855440302100) (lf 941365585509941392) (lf 941365585509941392)) (lf 3547567)) (node (node (lf 1187979) (lf 1008892084881113116) (lf 1187979) (lf 1187979)) (node (lf 9076626847213796245654) (lf 9150621008329054142554) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287405265141786) (lf 828753601236353050) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3424597)) (node (node (lf 1261056276323024916) (lf 1116987273641639980) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 117111478853827) (lf 7305631303900850290696) (lf 117111478853827) (lf 117111478853827)) (node (lf 127558718603460) (lf 1071978768245702694) (lf 127558718603460) (lf 127558718603460)) (lf 3408255)) (node (node (lf 11476967587) (lf 900822187169611834) (lf 11476967587) (lf 11476967587)) (node (lf 128107668971721) (lf 6272586616372495335436) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040706222) (lf 8560262142076933308496) (lf 16040706222) (lf 16040706222)) (lf 918836583665713159))) (node (node (node (lf 1597603) (lf 6715389547731715719196) (lf 1597603) (lf 1597603)) (node (lf 4228259887) (lf 9150593979034708475980) (lf 4228259887) (lf 4228259887)) (node (lf 12544308436063486623764) (lf 7969714098252183502870) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3490073)) (node (node (lf 2214731789) (lf 1035913683316555804) (lf 2214731789) (lf 2214731789)) (node (lf 104466155389082) (lf 122053643190292) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332690034775) (lf 972878685319921696) (lf 53332690034775) (lf 53332690034775)) (lf 3408225)) (node (node (lf 8043618172539944263818) (lf 7822257256844736544822) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8412670172896167501956) (lf 7969741112153366380552) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9076870068535266394310) (lf 7674737344151785357360) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 85770967367708)) (node (node (lf 125905692565637) (lf 1026922976333447226) (lf 125905692565637) (lf 125905692565637)) (node (lf 981897982156300426) (lf 882806691430170636) (lf 981897982156300426) (lf 981897982156300426)) (lf 2023635) (lf 918844284475113544))) (node (node (node (lf 319495) (lf 819740899860201500) (lf 319495) (lf 319495)) (node (lf 401425) (lf 9150566961834990714964) (lf 401425) (lf 401425)) (node (lf 5973401685) (lf 8560081966206000955414) (lf 5973401685) (lf 5973401685)) (lf 3408183)) (node (node (lf 1204243) (lf 8043618180232095678508) (lf 1204243) (lf 1204243)) (node (lf 12819308721) (lf 693629111150739464) (lf 12819308721) (lf 12819308721)) (node (lf 1843297) (lf 7453277329477995986980) (lf 1843297) (lf 1843297)) (lf 3391851)) (node (node (lf 4228128799) (lf 918834386655871030) (lf 4228128799) (lf 4228128799)) (node (lf 57729259987013) (lf 130854232850440) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738633) (lf 130855038550084) (lf 66527500738633) (lf 66527500738633)) (lf 94567328825388)) (node (node (lf 8486322024707295297670) (lf 9150620990736868098106) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758931085) (lf 1044917583901540372) (lf 13758931085) (lf 13758931085)) (lf 974903) (lf 1035940073541779532))) (node (node (node (lf 614411) (lf 7822320292945868685340) (lf 614411) (lf 614411)) (node (lf 12349489316) (lf 1035951066443415638) (lf 12349489316) (lf 12349489316)) (node (lf 8120901705) (lf 7674737329858134196246) (lf 8120901705) (lf 8120901705)) (lf 3162439)) (node (node (lf 5838921751) (lf 8412634126500250615852) (lf 5838921751) (lf 5838921751)) (node (lf 13624729795) (lf 6051207670890045292552) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 891813892429758502) (lf 1859683) (lf 1859683)) (lf 3424633)) (node (node (lf 14966841503) (lf 8486484158687564480566) (lf 14966841503) (lf 14966841503)) (node (lf 57730333745161) (lf 1071984263790657544) (lf 57730333745161) (lf 57730333745161)) (node (lf 1630362445917470762) (lf 130856783380574) (lf 1630362445917470762) (lf 1630362445917470762)) (lf 100064618528822)) (node (node (lf 58827831894059) (lf 1026930672914841672) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040845519) (lf 1044923081459761172) (lf 16040845519) (lf 16040845519)) (lf 136905708339384) (lf 126450683002887)))) (node (node (node (node (lf 1204357) (lf 1117015860944044043) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307651596) (lf 9150539935839179931724) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5839167571) (lf 1044953867785797652) (lf 5839167571) (lf 5839167571)) (lf 3244301)) (node (node (lf 1695889) (lf 1116978477548617756) (lf 1695889) (lf 1695889)) (node (lf 16711622839) (lf 1035951066711900256) (lf 16711622839) (lf 16711622839)) (node (lf 1843419) (lf 7453250302382673575962) (lf 1843419) (lf 1843419)) (lf 3359063)) (node (node (lf 1269787) (lf 9150566939844758159404) (lf 1269787) (lf 1269787)) (node (lf 125907840344261) (lf 8560009900915381501960) (lf 125907840344261) (lf 125907840344261)) (node (lf 127558718357668) (lf 1044936280029069354) (lf 127558718357668) (lf 127558718357668)) (lf 3539327)) (node (node (lf 12013887651) (lf 8265060181606887161914) (lf 12013887651) (lf 12013887651)) (node (lf 8560262142083443769540) (lf 828750301761896460) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 202317388120112) (lf 1071984269562019934) (lf 202317388120112) (lf 202317388120112)) (lf 981886982677020730))) (node (node (node (lf 1409392645) (lf 7822194192156302082076) (lf 1409392645) (lf 1409392645)) (node (lf 11879702695) (lf 1035940071595622476) (lf 11879702695) (lf 11879702695)) (node (lf 14564368581) (lf 7674584207470803320854) (lf 14564368581) (lf 14564368581)) (lf 3326235)) (node (node (lf 5436088337) (lf 7527091331768779194412) (lf 5436088337) (lf 5436088337)) (node (lf 4094009373) (lf 130853024735270) (lf 4094009373) (lf 4094009373)) (node (lf 6376087639) (lf 7969930276531855818784) (lf 6376087639) (lf 6376087639)) (lf 3539297)) (node (node (lf 18143888236565) (lf 837769593363054646) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217785703672605851654) (lf 7453277314084833198088) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 8191327243009885143088) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 1035913685262712860)) (node (node (lf 3691307043) (lf 8265123232001670463546) (lf 3691307043) (lf 3691307043)) (node (lf 44535388921925) (lf 130854232883212) (lf 44535388921925) (lf 44535388921925)) (lf 1728691) (lf 981894679258415176))) (node (node (node (lf 1368199) (lf 9150404801462079504412) (lf 1368199) (lf 1368199)) (node (lf 1466419) (lf 9150593983432754987092) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 891813891356016662) (lf 66526426882121) (lf 66526426882121)) (lf 3391803)) (node (node (lf 5570224147) (lf 837764095804915756) (lf 5570224147) (lf 5570224147)) (node (lf 12752191664) (lf 792708304429285384) (lf 12752191664) (lf 12752191664)) (node (lf 1585320401054597152) (lf 1044936279626416164) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3285391)) (node (node (lf 6375596059) (lf 8412670160794827784246) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453641) (lf 7969876220142187741192) (lf 44535120453641) (lf 44535120453641)) (node (lf 860233) (lf 1044943977549987910) (lf 860233) (lf 860233)) (lf 94567328989228)) (node (node (lf 3288653833) (lf 8043699260418551283784) (lf 3288653833) (lf 3288653833)) (node (lf 6376005711) (lf 855768595756695572) (lf 6376005711) (lf 6376005711)) (lf 16712130791) (lf 1117004867103031372))) (node (node (node (lf 1663115) (lf 900805694495195164) (lf 1663115) (lf 1663115)) (node (lf 1499191) (lf 125351439925334) (lf 1499191) (lf 1499191)) (node (lf 136904298930377) (lf 7969930271034297679894) (lf 136904298930377) (lf 136904298930377)) (lf 3408201)) (node (node (lf 100066162565254) (lf 954857684774584364) (lf 100066162565254) (lf 100066162565254)) (node (lf 8338874188302428700867) (lf 7231799291609604079624) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181459491) (lf 999900283486847014) (lf 7181459491) (lf 7181459491)) (lf 3539321)) (node (node (lf 10805829789) (lf 8486511180285328752694) (lf 10805829789) (lf 10805829789)) (node (lf 128106595147973) (lf 765688905285664780) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742821) (lf 7674737355146901635140) (lf 7315742821) (lf 7315742821)) (lf 1008906381149601846)) (node (node (lf 102815948431523) (lf 8265123239698251857992) (lf 102815948431523) (lf 102815948431523)) (node (lf 6510223439) (lf 792726996127137812) (lf 6510223439) (lf 6510223439)) (lf 208914994790460) (lf 136347495612427)))) (node (node (node (node (lf 1204359) (lf 125351439925259) (lf 1204359) (lf 1204359)) (node (lf 97318390243469) (lf 112157300277324) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 5903651740395191353366) (lf 14295916739) (lf 14295916739)) (lf 3162383)) (node (node (lf 1302663) (lf 981870487788011548) (lf 1302663) (lf 1302663)) (node (lf 34638710399019) (lf 9150621013826612281444) (lf 34638710399019) (lf 34638710399019)) (node (lf 1843413) (lf 6494001599448057430048) (lf 1843413) (lf 1843413)) (lf 3391835)) (node (node (lf 85232590831888008332066826) (lf 9150593961442522431532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377247941) (lf 7674584199774221926408) (lf 125908377247941) (lf 125908377247941)) (node (lf 65427854647335) (lf 1071975469979205674) (lf 65427854647335) (lf 65427854647335)) (lf 819740903148535836)) (node (node (lf 6778298403) (lf 9150503897146556252218) (lf 6778298403) (lf 6778298403)) (node (lf 8560262142083443769480) (lf 7969732107153134878732) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 958547) (lf 1026922978950807610))) (node (node (node (lf 11074084997) (lf 8412490002516081475612) (lf 11074084997) (lf 11074084997)) (node (lf 12819226795) (lf 1008922871206690900) (lf 12819226795) (lf 12819226795)) (node (lf 47834326425623) (lf 7969741119849947774998) (lf 47834326425623) (lf 47834326425623)) (lf 3309863)) (node (node (lf 11879456909) (lf 8412535047308448284716) (lf 11879456909) (lf 11879456909)) (node (lf 4228309039) (lf 15973417077) (lf 4228309039) (lf 4228309039)) (node (lf 105784551419033653416149022) (lf 828753601907441700) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3457381)) (node (node (lf 33537319477269) (lf 900819986804178998) (lf 33537319477269) (lf 33537319477269)) (node (lf 127007486189767) (lf 855785093397463048) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274597) (lf 909831590682116158) (lf 7047274597) (lf 7047274597)) (lf 1116978478823964700)) (node (node (lf 6912663591) (lf 9150566947541339553850) (lf 6912663591) (lf 6912663591)) (node (lf 44535388872717) (lf 693636807732150292) (lf 44535388872717) (lf 44535388872717)) (lf 958549) (lf 1035937874518523976))) (node (node (node (lf 79174032212100) (lf 837755298369716252) (lf 79174032212100) (lf 79174032212100)) (node (lf 1466531) (lf 9150621005030519259220) (lf 1466531) (lf 1466531)) (node (lf 66526963769429) (lf 999900282413105174) (lf 66526963769429) (lf 66526963769429)) (lf 3277117)) (node (node (lf 12013756563) (lf 8043681230626878980140) (lf 12013756563) (lf 12013756563)) (node (lf 1597507) (lf 891787497707831304) (lf 1597507) (lf 1597507)) (node (lf 123710025179345) (lf 828755801064947750) (lf 123710025179345) (lf 123710025179345)) (lf 3457393)) (node (node (lf 10805829783) (lf 981884780365398070) (lf 10805829783) (lf 10805829783)) (node (lf 48933703852101) (lf 8560181037701221892104) (lf 48933703852101) (lf 48933703852101)) (node (lf 136904835915977) (lf 972891881070067792) (lf 136904835915977) (lf 136904835915977)) (lf 900819985864507399)) (node (node (lf 7046832165) (lf 954873077937373256) (lf 7046832165) (lf 7046832165)) (node (lf 14027448523) (lf 765699900402040852) (lf 14027448523) (lf 14027448523)) (lf 2039929) (lf 1035944469373550603))) (node (node (node (lf 81000834017446539126980612) (lf 918820093004709916) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437512780695877238806) (lf 136347495776342) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136354476007624) (lf 1071975468637028374) (lf 136354476007624) (lf 136354476007624)) (lf 3342667)) (node (node (lf 5972877333) (lf 8486457131592242069548) (lf 5972877333) (lf 5972877333)) (node (lf 55530505183301) (lf 8191029983444245594120) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007331) (lf 7674737338654227218470) (lf 15504007331) (lf 15504007331)) (lf 3391869)) (node (node (lf 15100813457) (lf 9150611981338590085174) (lf 15100813457) (lf 15100813457)) (node (lf 128107668906183) (lf 5682272791614206427148) (lf 128107668906183) (lf 128107668906183)) (node (lf 893005) (lf 8560262135479863541828) (lf 893005) (lf 893005)) (lf 1026920779927552054)) (node (node (lf 837764100167843978) (lf 1008916274808094792) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6510223433) (lf 118759604551700) (lf 6510223433) (lf 6510223433)) (lf 25636356158) (lf 119856096428122))))) (node (node (node (node (node (lf 286725) (lf 1026943869403299936) (lf 286725) (lf 286725)) (node (lf 26941055131661) (lf 9150620998433449492552) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085524113) (lf 936857579513495572) (lf 123709085524113) (lf 123709085524113)) (lf 3449251)) (node (node (lf 7527046286980976582794) (lf 954848890023739420) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7010591510958326464662) (lf 8486529214475047567450) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224275482) (lf 7010483408616565243930) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3342673)) (node (node (lf 5972959253) (lf 1026915279752052780) (lf 5972959253) (lf 5972959253)) (node (lf 97926681079912863791333380) (lf 6493974564656153624584) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678058756990325784612) (lf 8191327237512327004198) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3539325)) (node (node (lf 3422871587) (lf 900822185827434554) (lf 3422871587) (lf 3422871587)) (node (lf 114912455598217) (lf 7674521151578461880332) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040902862) (lf 1071984267951407174) (lf 16040902862) (lf 16040902862)) (lf 1116992771199516683))) (node (node (node (lf 1597579) (lf 1117019160754192486) (lf 1597579) (lf 1597579)) (node (lf 96768634421388) (lf 9150566957436944203852) (lf 96768634421388) (lf 96768634421388)) (node (lf 46734814781461) (lf 7231844335302459260950) (lf 46734814781461) (lf 46734814781461)) (lf 3326223)) (node (node (lf 1695919) (lf 9150593952646429409308) (lf 1695919) (lf 1695919)) (node (lf 11584834534455804051482) (lf 720652914045222924) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1679517) (lf 891813892027105312) (lf 1679517) (lf 1679517)) (lf 3277151)) (node (node (lf 120409073868947) (lf 1116987273641803820) (lf 120409073868947) (lf 120409073868947)) (node (lf 8412634141899923931268) (lf 828753600028393480) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777063) (lf 1044936280431722544) (lf 131407277777063) (lf 131407277777063)) (lf 900805696709787676)) (node (node (lf 15369281699) (lf 954865382698156090) (lf 15369281699) (lf 15369281699)) (node (lf 99740291179273090748661770) (lf 7453250294686092181516) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 679987) (lf 1116994971498381370))) (node (node (node (lf 1105927) (lf 7379517370382741323804) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 8265123246295321624660) (lf 1450033) (lf 1450033)) (node (lf 53332287348821) (lf 828759098526138390) (lf 53332287348821) (lf 53332287348821)) (lf 3457325)) (node (node (lf 11879587985) (lf 7527109346167288709164) (lf 11879587985) (lf 11879587985)) (node (lf 12819325087) (lf 5534653800828964536328) (lf 12819325087) (lf 12819325087)) (node (lf 1008928926708908190) (lf 7969759141945038684196) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3424615)) (node (node (lf 10805813389) (lf 918834385313693750) (lf 10805813389) (lf 10805813389)) (node (lf 1646665) (lf 972878683709308936) (lf 1646665) (lf 1646665)) (node (lf 8121032805) (lf 909834889216999492) (lf 8121032805) (lf 8121032805)) (lf 900814492802809900)) (node (node (lf 1035923583015338118) (lf 1026922976736215098) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027432133) (lf 936831191234035732) (lf 14027432133) (lf 14027432133)) (lf 8121147447) (lf 112159246434380))) (node (node (node (lf 106507) (lf 837755299711893532) (lf 106507) (lf 106507)) (node (lf 12550824099) (lf 119853881704534) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769417) (lf 7453367393773962166294) (lf 66526963769417) (lf 66526963769417)) (lf 3178821)) (node (node (lf 5838659603) (lf 918828887755554860) (lf 5838659603) (lf 5838659603)) (node (lf 13624713411) (lf 1044909887320129544) (lf 13624713411) (lf 13624713411)) (node (lf 15101206689) (lf 8560081975002093977638) (lf 15101206689) (lf 15101206689)) (lf 3252619)) (node (node (lf 14966579355) (lf 1116992771199778870) (lf 14966579355) (lf 14966579355)) (node (lf 57730333810761) (lf 8560262102494514708488) (lf 57730333810761) (lf 57730333810761)) (node (lf 136355080093896) (lf 1044953873154637912) (lf 136355080093896) (lf 136355080093896)) (lf 954863185621057590)) (node (node (lf 1333122667527831560) (lf 9150539933640156676168) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 16040714443) (lf 936836688792256532) (lf 16040714443) (lf 16040714443)) (lf 136905775325369) (lf 119855827861590)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154362876000) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 8265096220299510841420) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008921229322190992) (lf 972891874627551252) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3383707)) (node (node (lf 1187975) (lf 1026906483659030556) (lf 1187975) (lf 1187975)) (node (lf 9076653869361651826838) (lf 1117012562409242714) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967070875) (lf 7674593216869081333786) (lf 14967070875) (lf 14967070875)) (lf 3473749)) (node (node (lf 1261056275651919880) (lf 8265123224305089069100) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 125907571876035) (lf 7674566185375712411656) (lf 125907571876035) (lf 125907571876035)) (node (lf 127558718603428) (lf 1071984265803923494) (lf 127558718603428) (lf 127558718603428)) (lf 3441023)) (node (node (lf 11476983971) (lf 9150485882748046737466) (lf 11476983971) (lf 11476983971)) (node (lf 119311039013001) (lf 7010456379322219577356) (lf 119311039013001) (lf 119311039013001)) (node (lf 131407076245678) (lf 1071975472529342544) (lf 131407076245678) (lf 131407076245678)) (lf 918836587893719098))) (node (node (node (lf 7158066364012550996100) (lf 6862963500321660567580) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228243499) (lf 8486529206778466173004) (lf 4228243499) (lf 4228243499)) (node (lf 102762974708232082422267924) (lf 8191075027137100775446) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3522841)) (node (node (lf 3288473613) (lf 9150620974244193681436) (lf 3288473613) (lf 3288473613)) (node (lf 102816283967642) (lf 792721503199559712) (lf 102816283967642) (lf 102816283967642)) (node (lf 6510338139) (lf 999900283084193824) (lf 6510338139) (lf 6510338139)) (lf 3440993)) (node (node (lf 8043618171440365453450) (lf 8043618185729653817398) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 8560036922513145774088) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 7969885249331675054128) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 981870490002604060)) (node (node (lf 15369281669) (lf 1035930175722405946) (lf 15369281669) (lf 15369281669)) (node (lf 981896882577490058) (lf 909828289194442764) (lf 981896882577490058) (lf 981896882577490058)) (lf 2023603) (lf 954873081225707592))) (node (node (node (lf 581639) (lf 8043600157037493141532) (lf 581639) (lf 581639)) (node (lf 11879702701) (lf 8412724220483030745172) (lf 11879702701) (lf 11879702701)) (node (lf 53332287348809) (lf 1071953478404145174) (lf 53332287348809) (lf 53332287348809)) (lf 3424567)) (node (node (lf 1812111379) (lf 8264979109117012951084) (lf 1812111379) (lf 1812111379)) (node (lf 12819308705) (lf 720650709317615624) (lf 12819308705) (lf 12819308705)) (node (lf 53332689952801) (lf 7969786163542802956324) (lf 53332689952801) (lf 53332689952801)) (lf 3441003)) (node (node (lf 6375612447) (lf 9150503894947532996662) (lf 6375612447) (lf 6375612447)) (node (lf 40136939708425) (lf 1071961174046130184) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032805) (lf 936857586492899398) (lf 8121032805) (lf 8121032805)) (lf 981879286095626284)) (node (node (lf 3288653861) (lf 1116994970223198266) (lf 3288653861) (lf 3288653861)) (node (lf 936861435992506508) (lf 130851950215188) (lf 936861435992506508) (lf 936861435992506508)) (lf 7986798679) (lf 112159515033676))) (node (node (node (lf 1155211) (lf 900805693153017884) (lf 1155211) (lf 1155211)) (node (lf 1507506) (lf 123152416637014) (lf 1507506) (lf 1507506)) (node (lf 123709622493385) (lf 7969885235038023893014) (lf 123709622493385) (lf 123709622493385)) (lf 3211591)) (node (node (lf 84023517546408279781031942) (lf 8486421102795223040044) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14161600707) (lf 6124994647185017716744) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 909828290939273254) (lf 6913040483) (lf 6913040483)) (lf 3449251)) (node (node (lf 1318945) (lf 981884781439172662) (lf 1318945) (lf 1318945)) (node (lf 99135754527527676485861384) (lf 675616911396077580) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1630362445917274154) (lf 130857454469224) (lf 1630362445917274154) (lf 1630362445917274154)) (lf 100061329932299)) (node (node (lf 58827831861283) (lf 1035937872303800392) (lf 58827831861283) (lf 58827831861283)) (node (lf 8781650092566125297862) (lf 891802890870751252) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 136905708208312) (lf 126452897726550)))) (node (node (node (node (lf 1335429) (lf 1117015862219309152) (lf 1335429) (lf 1335429)) (node (lf 90673421238057828838834188) (lf 1008918473160179788) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107603027) (lf 130856379940884) (lf 6107603027) (lf 6107603027)) (lf 3260685)) (node (node (lf 1302667) (lf 8265123215508996046876) (lf 1302667) (lf 1302667)) (node (lf 16711622839) (lf 9150621011627589025888) (lf 16711622839) (lf 16711622839)) (node (lf 1794261) (lf 936849887898239002) (lf 1794261) (lf 1794261)) (lf 3424599)) (node (node (lf 50029859676187) (lf 8412724198492798189612) (lf 50029859676187) (lf 50029859676187)) (node (lf 125908377215173) (lf 6125057697579801018376) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 130854233129002) (lf 1892455) (lf 1892455)) (lf 100064618266635)) (node (node (lf 15235113123) (lf 8412634134196832010298) (lf 15235113123) (lf 15235113123)) (node (lf 7969930299079227113608) (lf 7010483400919983849484) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 202317387923504) (lf 1008908580441292858))) (node (node (node (lf 4630618117) (lf 774704903586414620) (lf 4630618117) (lf 4630618117)) (node (lf 12819243183) (lf 9150621000632472748108) (lf 12819243183) (lf 12819243183)) (node (lf 118761551708356) (lf 6494001593950499291158) (lf 118761551708356) (lf 118761551708356)) (lf 3440925)) (node (node (lf 5436219409) (lf 7822239236948668891180) (lf 5436219409) (lf 5436219409)) (node (lf 1423171021246398492) (lf 130853293170730) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 6376087631) (lf 8560226086891635212320) (lf 6376087631) (lf 6376087631)) (lf 3375461)) (node (node (lf 18143888236557) (lf 9150422830154240180278) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217821735768159698950) (lf 7674638242969750470664) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870067985174806694) (lf 8560262124484747264048) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1035913683047514123)) (node (node (lf 6912532515) (lf 8412697184591615311930) (lf 6912532515) (lf 6912532515)) (node (lf 44535388921869) (lf 7453340366678639755276) (lf 44535388921869) (lf 44535388921869)) (lf 135255098540210) (lf 1008916276754251848))) (node (node (node (lf 1630343) (lf 7379535384781250838556) (lf 1630343) (lf 1630343)) (node (lf 3959873587) (lf 1026937270387376212) (lf 3959873587) (lf 3959873587)) (node (lf 5973401673) (lf 909828289865531414) (lf 5973401673) (lf 5973401673)) (lf 3506491)) (node (node (lf 10403111059) (lf 9150422824656682041388) (lf 10403111059) (lf 10403111059)) (node (lf 12752191648) (lf 101164196724744) (lf 12752191648) (lf 12752191648)) (node (lf 15101321433) (lf 8560262117887677497380) (lf 15101321433) (lf 15101321433)) (lf 3375473)) (node (node (lf 6375596055) (lf 8486457137089800208438) (lf 6375596055) (lf 6375596055)) (node (lf 57730333745223) (lf 8560172030501967134728) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121032777) (lf 130855172767814) (lf 8121032777) (lf 8121032777)) (lf 1116987274916986924)) (node (node (lf 7046832167) (lf 8265060189303468556360) (lf 7046832167) (lf 7046832167)) (node (lf 5302214727) (lf 972862187813158932) (lf 5302214727) (lf 5302214727)) (lf 16712130743) (lf 116557292945492))) (node (node (node (lf 42334217805837) (lf 9150485866255372320796) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638307581975) (lf 1117018059967332438) (lf 34638307581975) (lf 34638307581975)) (node (lf 123159866671304) (lf 8560226081394077073430) (lf 123159866671304) (lf 123159866671304)) (lf 3162443)) (node (node (lf 819742003734659206) (lf 8043735273822407524396) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1613893) (lf 7305586267904576503816) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 1044936279760633894) (lf 15504023779) (lf 15504023779)) (lf 3187075)) (node (node (lf 15100813471) (lf 1008906379203444790) (lf 15100813471) (lf 15100813471)) (node (lf 110514274869385) (lf 855760899175251980) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742797) (lf 7969885260326791331908) (lf 7315742797) (lf 7315742797)) (lf 1008906378532012043)) (node (node (lf 6862972516324592599178) (lf 8412697192288196706376) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750395977) (lf 104465953177620) (lf 53331750395977) (lf 53331750395977)) (lf 25636552798) (lf 1008926172627337306)))) (node (node (node (node (lf 1335431) (lf 1117018060974129252) (lf 1335431) (lf 1335431)) (node (lf 792728653582860428) (lf 1117004865827684428) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916691) (lf 828747003898052630) (lf 14295916691) (lf 14295916691)) (lf 3211535)) (node (node (lf 1433735) (lf 9150566931048665137180) (lf 1433735) (lf 1433735)) (node (lf 34638710399003) (lf 1117018059967381604) (lf 34638710399003) (lf 34638710399003)) (node (lf 1843405) (lf 828753601639006240) (lf 1843405) (lf 1843405)) (lf 3440987)) (node (node (lf 102815008792731) (lf 1026915280154820652) (lf 102815008792731) (lf 102815008792731)) (node (lf 125907840311429) (lf 7969732104954111623176) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400238713586335814) (lf 855785096081817648) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 819740903416971292)) (node (node (lf 6778363941) (lf 954865381355978810) (lf 6778363941) (lf 6778363941)) (node (lf 8560262142083443753096) (lf 6272640659568023879692) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 974947) (lf 1035930175722176523))) (node (node (node (lf 13221568645) (lf 8486276978811053899804) (lf 13221568645) (lf 13221568645)) (node (lf 16040452267) (lf 1026937269984608340) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 8191102048734865047574) (lf 52232641372183) (lf 52232641372183)) (lf 3457321)) (node (node (lf 14026940557) (lf 8486322023603420708908) (lf 14026940557) (lf 14026940557)) (node (lf 4228309023) (lf 999906877268279364) (lf 4228309023) (lf 4228309023)) (node (lf 123710025195727) (lf 7305658340891777351716) (lf 123710025195727) (lf 123710025195727)) (lf 3506533)) (node (node (lf 33537050976269) (lf 8412616117599299239990) (lf 33537050976269) (lf 33537050976269)) (node (lf 927851487757353094) (lf 882806691161735176) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8121032807) (lf 936853188446388286) (lf 8121032807) (lf 8121032807)) (lf 819749699241558060)) (node (node (lf 88859811120685952352403462) (lf 8412724206189379584058) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12249124497688531386436) (lf 720658405899026452) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2023543) (lf 1035937874786959432))) (node (node (node (lf 900799099506311300) (lf 8043618171436002656284) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1466515) (lf 1117009263874359380) (lf 1466515) (lf 1466515)) (node (lf 6510288981) (lf 1044936278686892054) (lf 6510288981) (lf 6510288981)) (lf 3309885)) (node (node (lf 14161240211) (lf 8265042159511796252716) (lf 14161240211) (lf 14161240211)) (node (lf 4765294659) (lf 909801896485748744) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179297) (lf 7453250308979743342630) (lf 123710025179297) (lf 123710025179297)) (lf 3482023)) (node (node (lf 12819112095) (lf 1008906378532274230) (lf 12819112095) (lf 12819112095)) (node (lf 57729796874309) (lf 1071965572092706824) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899593) (lf 999913478834339920) (lf 136904835899593) (lf 136904835899593)) (lf 900819990092513334)) (node (node (lf 7046733833) (lf 8043735289215570313288) (lf 7046733833) (lf 7046733833)) (node (lf 14027448519) (lf 101165807435796) (lf 14027448519) (lf 14027448519)) (lf 13872496543863466164312) (lf 116557561544788))) (node (node (node (lf 112711552966797) (lf 9150503880653881835548) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957927) (lf 8412724223781565628506) (lf 101717107957927) (lf 101717107957927)) (node (lf 1117015867454554312) (lf 8560289131788860375062) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3375437)) (node (node (lf 2214780937) (lf 954857686116761644) (lf 2214780937) (lf 2214780937)) (node (lf 55531042054213) (lf 8559964864919107715080) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 7969885243834116915238) (lf 1876069) (lf 1876069)) (lf 3416479)) (node (node (lf 1008894837821505680) (lf 9150620988537844842550) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 119310502125705) (lf 5903633720499123699724) (lf 119310502125705) (lf 119310502125705)) (node (lf 892973) (lf 7969930297422576746566) (lf 892973) (lf 892973)) (lf 1035927978913873974)) (node (node (lf 837765199679471754) (lf 9150593976835685220424) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436416017) (lf 122058139484180) (lf 5436416017) (lf 5436416017)) (lf 3162371) (lf 1117012563415990362))))) (node (node (node (node (node (lf 548869) (lf 1035951068658057312) (lf 548869) (lf 548869)) (node (lf 33538124898341) (lf 1117002666804592712) (lf 33538124898341) (lf 33538124898341)) (node (lf 1008921229322191048) (lf 972886377069330452) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3482023)) (node (node (lf 7527046286980775231620) (lf 9150539909450900865052) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076653869361651925158) (lf 1026940568922259546) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224209946) (lf 7969714100451206758426) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3375445)) (node (node (lf 5972860937) (lf 1035922479141011500) (lf 5972860937) (lf 5972860937)) (node (lf 97926681115941660810297348) (lf 828750301493461000) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076773038304034852) (lf 8560262118987189125158) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3359103)) (node (node (lf 6644097059) (lf 8265042167208377647162) (lf 6644097059) (lf 6644097059)) (node (lf 128107668906181) (lf 7969669056758351577100) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040902830) (lf 8560262138778398425162) (lf 16040902830) (lf 16040902830)) (lf 1116992772475125814))) (node (node (node (lf 1335443) (lf 136347495776267) (lf 1335443) (lf 1335443)) (node (lf 3288719403) (lf 8412724216084984234060) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 7305631311597431685142) (lf 48933972254741) (lf 48933972254741)) (lf 3227927)) (node (node (lf 7600842271574581133446) (lf 1026906484061798428) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 104466155454634) (lf 792710508083281932) (lf 104466155454634) (lf 104466155454634)) (node (lf 1008926177527169180) (lf 909828290536620064) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3318163)) (node (node (lf 6862900449933387776138) (lf 7379535399074901999670) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8412670170696942895236) (lf 7305658325498614562824) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805324288199) (lf 130854233178160) (lf 135805324288199) (lf 135805324288199)) (lf 918820094950866972)) (node (node (lf 11611185285) (lf 9150539925943575281722) (lf 11611185285) (lf 11611185285)) (node (lf 8043708269824413548682) (lf 7969759128750899150860) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 13651122103079349665842) (lf 918844280247222279))) (node (node (node (lf 73735) (lf 7527091322972686172188) (lf 73735) (lf 73735)) (node (lf 401455) (lf 8412697198885266473044) (lf 401455) (lf 401455)) (node (lf 48934106603593) (lf 7969786155846221561878) (lf 48934106603593) (lf 48934106603593)) (lf 3522861)) (node (node (lf 14027071633) (lf 7822257251347178405932) (lf 14027071633) (lf 14027071633)) (node (lf 12819292335) (lf 6272523563778688778248) (lf 12819292335) (lf 12819292335)) (node (lf 123160269275294) (lf 828759099465662500) (lf 123160269275294) (lf 123160269275294)) (lf 3457383)) (node (node (lf 87971467575436) (lf 8412634131997808754742) (lf 87971467575436) (lf 87971467575436)) (node (lf 44535120453701) (lf 999900281473581064) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258185) (lf 936856486981271620) (lf 7047258185) (lf 7047258185)) (lf 918828891312324652)) (node (node (lf 1035927981061849222) (lf 9150611983537613340730) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724033677) (lf 972859988789870612) (lf 114912724033677) (lf 114912724033677)) (lf 974951) (lf 981896878281670732))) (node (node (node (lf 221195) (lf 9150422815860589019164) (lf 221195) (lf 221195)) (node (lf 12550824083) (lf 1117012562409111638) (lf 12550824083) (lf 12550824083)) (node (lf 6510288969) (lf 7674728322658879438870) (lf 6510288969) (lf 6510288969)) (lf 3195205)) (node (node (lf 3691241495) (lf 8043699245025388494892) (lf 3691241495) (lf 3691241495)) (node (lf 14161584323) (lf 130851010674696) (lf 14161584323) (lf 14161584323)) (node (lf 123709622460577) (lf 855785095410728998) (lf 123709622460577) (lf 123709622460577)) (lf 3375481)) (node (node (lf 12819095703) (lf 8265123229802647207990) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852041) (lf 1071975467697504264) (lf 48933703852041) (lf 48933703852041)) (node (lf 136355080077512) (lf 130856380727384) (lf 136355080077512) (lf 136355080077512)) (lf 954863182198259723)) (node (node (lf 1400875) (lf 981894675970048072) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 972865486348091412) (lf 14966972615) (lf 14966972615)) (lf 136904835801273) (lf 123154362794070)))) (node (node (node (node (lf 1106053) (lf 123154631311456) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307651620) (lf 8412670172889455689804) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1008921229322158224) (lf 1044949469739221012) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3178765)) (node (node (lf 1302673) (lf 1035913683047989276) (lf 1302673) (lf 1302673)) (node (lf 9076653868811560468630) (lf 1026943867457142880) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245001371) (lf 6494019610548032061466) (lf 122610245001371) (lf 122610245001371)) (lf 3490133)) (node (node (lf 1261056276323024904) (lf 8486484153190006341676) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 125907840311491) (lf 7969714090555602108424) (lf 125907840311491) (lf 125907840311491)) (node (lf 1044961022799544484) (lf 7969786166841337839658) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3473791)) (node (node (lf 12013854883) (lf 7822338323837052616762) (lf 12013854883) (lf 12013854883)) (node (lf 128107132035209) (lf 7969687071156861091852) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407076245678) (lf 8560289168072744091736) (lf 131407076245678) (lf 131407076245678)) (lf 954865384912748602))) (node (node (node (lf 872488965) (lf 7379472334386467536924) (lf 872488965) (lf 872488965)) (node (lf 4228243495) (lf 1026932872340865100) (lf 4228243495) (lf 4228243495)) (node (lf 12544308434414017740820) (lf 8560009908611962896406) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3277083)) (node (node (lf 5435957261) (lf 1116978477548781596) (lf 5435957261) (lf 5435957261)) (node (lf 4094124077) (lf 101165808132128) (lf 4094124077) (lf 4094124077)) (node (lf 6510338135) (lf 1044936279357980704) (lf 6510338135) (lf 6510338135)) (lf 3490145)) (node (node (lf 8043618172539877081226) (lf 8264979114614571089974) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 56630687899719) (lf 1071947979906400264) (lf 56630687899719) (lf 56630687899719)) (node (lf 8781695141208057757862) (lf 8560181059691454447664) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 1008892087498440732)) (node (node (lf 1026915284114751620) (lf 102261695627322) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982089117834) (lf 936849886958714892) (lf 981897982089117834) (lf 981897982089117834)) (lf 1859795) (lf 109960223178824))) (node (node (node (lf 1122439) (lf 8412535038512355262492) (lf 1122439) (lf 1122439)) (node (lf 11879686289) (lf 8486511196778003169364) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769431) (lf 855785094336987158) (lf 66526963769431) (lf 66526963769431)) (lf 3522871)) (node (node (lf 1812127763) (lf 8412553061706957799468) (lf 1812127763) (lf 1812127763)) (node (lf 12819243169) (lf 738665108095533064) (lf 12819243169) (lf 12819243169)) (node (lf 1585320401457315920) (lf 8560081973902582349860) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457387)) (node (node (lf 2080595991) (lf 954863182332723254) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852103) (lf 7305793433487435923464) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121032777) (lf 972886383511928902) (lf 8121032777) (lf 8121032777)) (lf 1008900883859898412)) (node (node (lf 2617548809) (lf 7822338331533634011208) (lf 2617548809) (lf 2617548809)) (node (lf 5436465227) (lf 747682203089190932) (lf 5436465227) (lf 5436465227)) (lf 7986798647) (lf 1117004866834595916))) (node (node (node (lf 1269899) (lf 8043681221830785957916) (lf 1269899) (lf 1269899)) (node (lf 1458340) (lf 1117015860944044118) (lf 1458340) (lf 1458340)) (node (lf 136904298930389) (lf 8191246163922941165590) (lf 136904298930389) (lf 136904298930389)) (lf 3227975)) (node (node (lf 86871553228934) (lf 918828889097732140) (lf 86871553228934) (lf 86871553228934)) (node (lf 15235342531) (lf 6493929528659879837704) (lf 15235342531) (lf 15235342531)) (node (lf 7181475939) (lf 936849888703545382) (lf 7181475939) (lf 7181475939)) (lf 3473785)) (node (node (lf 6509830173) (lf 9150566945342316298294) (lf 6509830173) (lf 6509830173)) (node (lf 114912455614661) (lf 693631310173995020) (lf 114912455614661) (lf 114912455614661)) (node (lf 13355929156955920744490) (lf 7969930293024530235454) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 981884783385329718)) (node (node (lf 90067113590792198824411146) (lf 109958277021768) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712209) (lf 101166210138132) (lf 1712209) (lf 1712209)) (lf 136904768684216) (lf 126453166162006)))) (node (node (node (node (lf 1597573) (lf 1035953267681312868) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307602444) (lf 1026932871938097228) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5704933443) (lf 130856782643220) (lf 5704933443) (lf 5704933443)) (lf 3293453)) (node (node (lf 1433739) (lf 8412697168098940895260) (lf 1433739) (lf 1433739)) (node (lf 2039993) (lf 1117015860944126048) (lf 2039993) (lf 2039993)) (node (lf 1794253) (lf 1044936278955327514) (lf 1794253) (lf 1794253)) (lf 3490135)) (node (node (lf 50031738724379) (lf 8486511174787770613804) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111478853765) (lf 6493992579054663139336) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273252903) (lf 7453340383171314171946) (lf 57731273252903) (lf 57731273252903)) (lf 9060401163)) (node (node (lf 8338730055520019054755) (lf 8486421110491804434490) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8560226109437932765320) (lf 7453205258689818394636) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1657384043480219696) (lf 1026922976333217799))) (node (node (node (lf 2483200005) (lf 8043555121041219354652) (lf 2483200005) (lf 2483200005)) (node (lf 16040468655) (lf 1117004865827848268) (lf 16040468655) (lf 16040468655)) (node (lf 52232775721031) (lf 828753600967917590) (lf 52232775721031) (lf 52232775721031)) (lf 3490077)) (node (node (lf 9731940489) (lf 8043600165833586163756) (lf 9731940489) (lf 9731940489)) (node (lf 1564735) (lf 114361558278224) (lf 1564735) (lf 1564735)) (node (lf 6376087583) (lf 8560262115688654241824) (lf 6376087583) (lf 6376087583)) (lf 3391845)) (node (node (lf 15944730714125) (lf 7527172402059630149686) (lf 15944730714125) (lf 15944730714125)) (node (lf 113812943986883) (lf 7969786148149640167432) (lf 113812943986883) (lf 113812943986883)) (node (lf 1908841) (lf 1071975470381858864) (lf 1908841) (lf 1908841)) (lf 85771235967004)) (node (node (lf 3691372583) (lf 8486484160886587736122) (lf 3691372583) (lf 3691372583)) (node (lf 42336231399437) (lf 8560262104693537964044) (lf 42336231399437) (lf 42336231399437)) (lf 991349) (lf 1026930672914726919))) (node (node (node (lf 139273) (lf 7527109337371195686940) (lf 139273) (lf 139273)) (node (lf 1499315) (lf 9150611997831264501844) (lf 1499315) (lf 1499315)) (node (lf 8120901719) (lf 936849887629803542) (lf 8120901719) (lf 8120901719)) (lf 3522875)) (node (node (lf 12013723795) (lf 7822320301741961707564) (lf 12013723795) (lf 12013723795)) (node (lf 12752126112) (lf 855758700151996424) (lf 12752126112) (lf 12752126112)) (node (lf 15101321425) (lf 1071975469576552484) (lf 15101321425) (lf 15101321425)) (lf 3408241)) (node (node (lf 6375858207) (lf 954863183674900534) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964745) (lf 7674737322161552801800) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835916005) (lf 936859785516154954) (lf 136904835916005) (lf 136904835916005)) (lf 837769595309211702)) (node (node (lf 7046750217) (lf 918844282260521032) (lf 7046750217) (lf 7046750217)) (node (lf 6375989323) (lf 130852218683412) (lf 6375989323) (lf 6375989323)) (lf 16577781943) (lf 1008922874092453972))) (node (node (node (lf 80999653353768227677749252) (lf 918820091662532636) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11437512784544503578662) (lf 126450951569494) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136354476007636) (lf 8191327228716233981974) (lf 136354476007636) (lf 136354476007636)) (lf 3195211)) (node (node (lf 2214780949) (lf 8265096202707324796972) (lf 2214780949) (lf 2214780949)) (node (lf 55531042021443) (lf 7674521149379438624776) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789635) (lf 130854233096230) (lf 15369789635) (lf 15369789635)) (lf 3219847)) (node (node (lf 10805813393) (lf 9150593966940080570422) (lf 10805813393) (lf 10805813393)) (node (lf 128107132035271) (lf 909804095509004300) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742765) (lf 8560181070686570725444) (lf 7315742765) (lf 7315742765)) (lf 1008906381418037302)) (node (node (lf 783720904639398026) (lf 981894677043822664) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436448841) (lf 108863999754260) (lf 5436448841) (lf 5436448841)) (lf 25636552766) (lf 1026940568519524359)))) (node (node (node (node (lf 1597575) (lf 1117018061242564708) (lf 1597575) (lf 1597575)) (node (lf 96768634470564) (lf 8265123241897275113548) (lf 96768634470564) (lf 96768634470564)) (node (lf 14698569923) (lf 7010456384819777716246) (lf 14698569923) (lf 14698569923)) (lf 3244303)) (node (node (lf 1695879) (lf 8412724189696705167388) (lf 1695879) (lf 1695879)) (node (lf 33539064422427) (lf 1117019159479009382) (lf 33539064422427) (lf 33539064422427)) (node (lf 1843357) (lf 8560036935707285307424) (lf 1843357) (lf 1843357)) (lf 3473755)) (node (node (lf 102814874558611) (lf 9150611975841031946284) (lf 102814874558611) (lf 102814874558611)) (node (lf 125908377182341) (lf 8560027915313891016712) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400238713586335782) (lf 891813893100847152) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 837755301658050588)) (node (node (lf 6778298373) (lf 8043735281518988918842) (lf 6778298373) (lf 6778298373)) (node (lf 58829979623499) (lf 828753600296828940) (lf 58829979623499) (lf 58829979623499)) (lf 974931) (lf 1035930178205564986))) (node (node (node (lf 11074117765) (lf 774704904928591900) (lf 11074117765) (lf 11074117765)) (node (lf 12819226791) (lf 1035944469373567060) (lf 12819226791) (lf 12819226791)) (node (lf 65426780905495) (lf 8560036930209727168534) (lf 65426780905495) (lf 65426780905495)) (lf 3522857)) (node (node (lf 10805715081) (lf 819749697295401004) (lf 10805715081) (lf 10805715081)) (node (lf 11732412989545260630046) (lf 999910175803162698) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123160269373646) (lf 7969741127546529169444) (lf 123160269373646) (lf 123160269373646)) (lf 3539301)) (node (node (lf 10478020867438799962132) (lf 900819988146356278) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1035937878814244998) (lf 891813890416492552) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274569) (lf 999903583229689918) (lf 7047274569) (lf 7047274569)) (lf 819749699509993516)) (node (node (lf 127005875298467) (lf 8486511182484352008250) (lf 127005875298467) (lf 127005875298467)) (node (lf 12249124497688531386380) (lf 747680004065902612) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 991351) (lf 109960491778120))) (node (node (node (lf 900799099506311300) (lf 8264979100320919928860) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12550856883) (lf 1008926169741606998) (lf 12550856883) (lf 12550856883)) (node (lf 66526426865737) (lf 130854232965142) (lf 66526426865737) (lf 66526426865737)) (lf 3309887)) (node (node (lf 5704491029) (lf 8412616112101741101100) (lf 5704491029) (lf 5704491029)) (node (lf 5033730115) (lf 936823494652624904) (lf 5033730115) (lf 5033730115)) (node (lf 123710025113761) (lf 828759099599880230) (lf 123710025113761) (lf 123710025113761)) (lf 3506545)) (node (node (lf 14966595743) (lf 1026920777310191670) (lf 14966595743) (lf 14966595743)) (node (lf 44535120437257) (lf 7969930263337716285448) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129425608) (lf 1044949475108126800) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 900819985864507403)) (node (node (lf 7046832137) (lf 8265096218100487585864) (lf 7046832137) (lf 7046832137)) (node (lf 16040730831) (lf 855771894291628052) (lf 16040730831) (lf 16040730831)) (lf 1693419988264583272) (lf 1117009264881107028))) (node (node (node (lf 6346382602072256233604) (lf 8265096193911231774748) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015777091751) (lf 8486511200076538052698) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 1071984264730181654) (lf 1794139) (lf 1794139)) (lf 3178833)) (node (node (lf 5972959255) (lf 9150539918246993887276) (lf 5972959255) (lf 5972959255)) (node (lf 55531042086981) (lf 6272586614173472079880) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 8560181054193896308774) (lf 57731139018789) (lf 57731139018789)) (lf 3441021)) (node (node (lf 2617548835) (lf 1116992771199942710) (lf 2617548835) (lf 2617548835)) (node (lf 128106595147913) (lf 828744804203675660) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693645) (lf 8560226107782356140102) (lf 7315693645) (lf 7315693645)) (lf 1035927979182309430)) (node (node (lf 1417261) (lf 8486529204579442917448) (lf 1417261) (lf 1417261)) (node (lf 6510223377) (lf 127555697704980) (lf 6510223377) (lf 6510223377)) (lf 3195139) (lf 1117012562409111563))))) (node (node (node (node (node (lf 286739) (lf 1035951066443415563) (lf 286739) (lf 286739)) (node (lf 24741897609229) (lf 954875276960628812) (lf 24741897609229) (lf 24741897609229)) (node (lf 8265082710607389065360) (lf 1044943972181000212) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3514795)) (node (node (lf 81605370723245044590002182) (lf 981870486714236956) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076653869361651925142) (lf 9150612001129799385178) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558295504352788506) (lf 6272640667264605274138) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3391829)) (node (node (lf 5972959241) (lf 94565114232876) (lf 5972959241) (lf 5972959241)) (node (lf 97926681115943860034904068) (lf 7231844327605877866504) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108474179749) (lf 1071975469710770214) (lf 128108474179749) (lf 128108474179749)) (lf 3383707)) (node (node (lf 11208532131) (lf 8412616119798322495546) (lf 11208532131) (lf 11208532131)) (node (lf 119310502109321) (lf 6125012663782550487052) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407076245678) (lf 1071978770661621834) (lf 131407076245678) (lf 131407076245678)) (lf 900822189384204346))) (node (node (node (lf 1597587) (lf 136348770959466) (lf 1597587) (lf 1597587)) (node (lf 3288719399) (lf 1008918473831350348) (lf 3288719399) (lf 3288719399)) (node (lf 12544308436063486623812) (lf 7674566193072293806102) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3424537)) (node (node (lf 1140957193) (lf 9150611967044938924060) (lf 1140957193) (lf 1140957193)) (node (lf 104466155454618) (lf 999876090942701580) (lf 104466155454618) (lf 104466155454618)) (node (lf 1826911) (lf 936849888300892192) (lf 1826911) (lf 1826911)) (lf 3375457)) (node (node (lf 8043492070650799079562) (lf 7527109351664846848054) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8412670172895966150788) (lf 7674593206973476683784) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108608413863) (lf 7969876242132420296752) (lf 128108608413863) (lf 128108608413863)) (lf 918820095219302428)) (node (node (lf 15369347237) (lf 1008908577555529786) (lf 15369347237) (lf 15369347237)) (node (lf 927853687049044106) (lf 7969786150348663422988) (lf 927853687049044106) (lf 927853687049044106)) (lf 2023651) (lf 918844284206678088))) (node (node (node (lf 188423) (lf 7822239228152575868956) (lf 188423) (lf 188423)) (node (lf 401453) (lf 981901274113589332) (lf 401453) (lf 401453)) (node (lf 66526426882133) (lf 8191147084731138834454) (lf 66526426882133) (lf 66526426882133)) (lf 3359031)) (node (node (lf 14027202705) (lf 837764094462738476) (lf 14027202705) (lf 14027202705)) (node (lf 860289795624386718) (lf 675614712372822024) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122610177917086) (lf 7305703376888051138596) (lf 122610177917086) (lf 122610177917086)) (lf 3359083)) (node (node (lf 2214846487) (lf 8486421108292781178934) (lf 2214846487) (lf 2214846487)) (node (lf 48933166964805) (lf 1044936277747367944) (lf 48933166964805) (lf 48933166964805)) (node (lf 860261) (lf 972885284000301124) (lf 860261) (lf 860261)) (lf 954857688331354156)) (node (node (lf 1035927981531652230) (lf 1035930175990972474) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027432077) (lf 999881586956746772) (lf 14027432077) (lf 14027432077)) (lf 974935) (lf 1008918476045942860))) (node (node (node (lf 352267) (lf 7527172387765978988572) (lf 352267) (lf 352267)) (node (lf 12416606373) (lf 1026943867054456918) (lf 12416606373) (lf 12416606373)) (node (lf 8120967257) (lf 7969876227838769135638) (lf 8120967257) (lf 8120967257)) (lf 3227973)) (node (node (lf 5838725143) (lf 8265060173910305767468) (lf 5838725143) (lf 5838725143)) (node (lf 15235326147) (lf 5903633718300100444168) (lf 15235326147) (lf 15235326147)) (node (lf 1013431976446263456) (lf 882806693175001126) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3408249)) (node (node (lf 14966579351) (lf 8412697182392592056374) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874249) (lf 8560289124092278980616) (lf 57729796874249) (lf 57729796874249)) (node (lf 1630362445917470794) (lf 1044957171689521246) (lf 1630362445917470794) (lf 1630362445917470794)) (lf 954863185889493046)) (node (node (lf 58827831877675) (lf 1008916274136924232) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714439) (lf 999887084514967572) (lf 16040714439) (lf 16040714439)) (lf 136905708339416) (lf 125353654517846)))) (node (node (node (node (lf 1138821) (lf 1117015861950873696) (lf 1138821) (lf 1138821)) (node (lf 90673421184014633310388236) (lf 954875278302806092) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1008921229187940496) (lf 999917870841004052) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3195149)) (node (node (lf 1433745) (lf 85769021210652) (lf 1433745) (lf 1433745)) (node (lf 1515703) (lf 9150612004428334268512) (lf 1515703) (lf 1515703)) (node (lf 999919527894007962) (lf 7010528444612839030810) (lf 999919527894007962) (lf 999919527894007962)) (lf 3539285)) (node (node (lf 1261056276323008520) (lf 981879283881033772) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 125908377182403) (lf 8191075019440519381000) (lf 125908377182403) (lf 125908377182403)) (node (lf 125909249589412) (lf 936849888971980842) (lf 125909249589412) (lf 125909249589412)) (lf 3506559)) (node (node (lf 15235080355) (lf 918836584336949306) (lf 15235080355) (lf 15235080355)) (node (lf 128107668906121) (lf 6272613637970259607564) (lf 128107668906121) (lf 128107668906121)) (node (lf 202317388120144) (lf 1071984269159366744) (lf 202317388120144) (lf 202317388120144)) (lf 102263910219834))) (node (node (node (lf 1409359877) (lf 7527046286976412385308) (lf 1409359877) (lf 1409359877)) (node (lf 11879702699) (lf 9150611993433217990732) (lf 11879702699) (lf 11879702699)) (node (lf 12544308436063486509076) (lf 828752501456273430) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3293467)) (node (node (lf 5435957257) (lf 6863008545114027376684) (lf 5435957257) (lf 5435957257)) (node (lf 4094124061) (lf 999890384593862694) (lf 4094124061) (lf 4094124061)) (node (lf 6510338127) (lf 130854233047072) (lf 6510338127) (lf 6510338127)) (lf 3514795)) (node (node (lf 1286173) (lf 8412553067204515938358) (lf 1286173) (lf 1286173)) (node (lf 98530627489893313900199942) (lf 828759097586614280) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076843046387410583718) (lf 7969930285327948841008) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 1026906486276390940)) (node (node (lf 1368103) (lf 1116994970223034426) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 1044936278015803404) (lf 1679437) (lf 1679437)) (lf 1859763) (lf 981894678989979720))) (node (node (node (lf 1237127) (lf 819740901202378780) (lf 1237127) (lf 1237127)) (node (lf 97318457409680) (lf 1008922871877861460) (lf 97318457409680) (lf 97318457409680)) (node (lf 6510288983) (lf 882806692101259286) (lf 6510288983) (lf 6510288983)) (lf 3359035)) (node (node (lf 3422740499) (lf 8486340038001930223660) (lf 3422740499) (lf 3422740499)) (node (lf 12416589985) (lf 747672307484491784) (lf 12416589985) (lf 12416589985)) (node (lf 1585320401457315872) (lf 855785095276511268) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3506539)) (node (node (lf 4228112411) (lf 8265096208204882935862) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874311) (lf 7674728314962298044424) (lf 57729796874311) (lf 57729796874311)) (node (lf 991337) (lf 999907981276201030) (lf 991337) (lf 991337)) (lf 94565113888779)) (node (node (lf 7046750245) (lf 918844280918343752) (lf 7046750245) (lf 7046750245)) (node (lf 5436465223) (lf 765696601867108372) (lf 5436465223) (lf 5436465223)) (lf 7986667575) (lf 1117004865827602443))) (node (node (node (lf 1400971) (lf 8412616103305648078876) (lf 1400971) (lf 1400971)) (node (lf 1507492) (lf 1035953265466703958) (lf 1507492) (lf 1507492)) (node (lf 136903762026697) (lf 7674755344256643710998) (lf 136903762026697) (lf 136903762026697)) (lf 3260743)) (node (node (lf 100065692762246) (lf 9150503889449974857772) (lf 100065692762246) (lf 100065692762246)) (node (lf 15235375299) (lf 828744803935240200) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 972878685722574886) (lf 7181492323) (lf 7181492323)) (lf 3506553)) (node (node (lf 6509830161) (lf 8412724203990356328502) (lf 6509830161) (lf 6509830161)) (node (lf 119310502125765) (lf 720652908340871180) (lf 119310502125765) (lf 119310502125765)) (node (lf 893035) (lf 1071984267414536254) (lf 893035) (lf 893035)) (lf 981884780365135883)) (node (node (lf 102816082665643) (lf 1117002666804428872) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465229) (lf 891803990382395412) (lf 5436465229) (lf 5436465229)) (lf 892989) (lf 136348502523990)))) (node (node (node (node (lf 1138823) (lf 1035953267949748324) (lf 1138823) (lf 1138823)) (node (lf 97318390292645) (lf 1035940071327055948) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 130857453813780) (lf 6107619411) (lf 6107619411)) (lf 3326221)) (node (node (lf 1695883) (lf 8486484144393913319452) (lf 1695883) (lf 1695883)) (node (lf 1531963) (lf 1035953265735155812) (lf 1531963) (lf 1531963)) (node (lf 1794205) (lf 7674701303260138422298) (lf 1794205) (lf 1794205)) (lf 3359067)) (node (node (lf 85231410240267290920763402) (lf 1008900881645305900) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907571875973) (lf 7453223270889304653832) (lf 125907571875973) (lf 125907571875973)) (node (lf 56631493189671) (lf 7969930282029413957674) (lf 56631493189671) (lf 56631493189671)) (lf 774704907143184412)) (node (node (lf 1351717) (lf 918836585679126586) (lf 1351717) (lf 1351717)) (node (lf 8560262138234951729288) (lf 7969714092754625363980) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 958563) (lf 1026922976333217803))) (node (node (node (lf 9463472261) (lf 8264916049926136627228) (lf 9463472261) (lf 9463472261)) (node (lf 11745452199) (lf 981901273039814740) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 7674593214670058078230) (lf 48934106488855) (lf 48934106488855)) (lf 3227943)) (node (node (lf 10805715085) (lf 8264961094718503436332) (lf 10805715085) (lf 10805715085)) (node (lf 4228341815) (lf 122058139672670) (lf 4228341815) (lf 4228341815)) (node (lf 6376054863) (lf 6494001601647080685604) (lf 6376054863) (lf 6376054863)) (lf 3424613)) (node (node (lf 18143888187405) (lf 7822320307239519846454) (lf 18143888187405) (lf 18143888187405)) (node (lf 127007083520195) (lf 8560081958509419560968) (lf 127007083520195) (lf 127007083520195)) (node (lf 7047274597) (lf 891817192172601406) (lf 7047274597) (lf 7047274597)) (lf 1116978478555529244)) (node (node (lf 6912598055) (lf 981886980462428218) (lf 6912598055) (lf 6912598055)) (node (lf 59928820162629) (lf 1071978766500872204) (lf 59928820162629) (lf 59928820162629)) (lf 958565) (lf 1026930672914726923))) (node (node (node (lf 598025) (lf 7822257242551085383708) (lf 598025) (lf 598025)) (node (lf 1532083) (lf 1035944469642133588) (lf 1532083) (lf 1532083)) (node (lf 53332287332425) (lf 972878684648833046) (lf 53332287332425) (lf 53332287332425)) (lf 3178813)) (node (node (lf 14161207443) (lf 900814489246040108) (lf 14161207443) (lf 14161207443)) (node (lf 12349472928) (lf 882780298318872584) (lf 12349472928) (lf 12349472928)) (node (lf 15101321377) (lf 1071984265669705764) (lf 15101321377) (lf 15101321377)) (lf 3441009)) (node (node (lf 10805829787) (lf 9150539923744552026166) (lf 10805829787) (lf 10805829787)) (node (lf 57729259986953) (lf 7969885227341442498568) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608659657) (lf 1044946176573243466) (lf 128108608659657) (lf 128108608659657)) (lf 837769595577647158)) (node (node (lf 3288637449) (lf 9150503904843137646664) (lf 3288637449) (lf 3288637449)) (node (lf 6375989319) (lf 747685501624123412) (lf 6375989319) (lf 6375989319)) (lf 136356019617974) (lf 1035944471588290644))) (node (node (node (lf 81000833945388945089052676) (lf 8412634117704157593628) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11437512784544503578646) (lf 1117019159478976598) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136354006204616) (lf 8560262110191096102934) (lf 136354006204616) (lf 136354006204616)) (lf 3260747)) (node (node (lf 1543675913) (lf 8412670155297269645356) (lf 1543675913) (lf 1543675913)) (node (lf 46734412161093) (lf 7969669054559328321544) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789603) (lf 7969876236634862157862) (lf 15369789603) (lf 15369789603)) (lf 3375485)) (node (node (lf 15100813469) (lf 1026920777712959542) (lf 15100813469) (lf 15100813469)) (node (lf 114912455614601) (lf 972854491231715340) (lf 114912455614601) (lf 114912455614601)) (node (lf 893029) (lf 7969930296323065118788) (lf 893029) (lf 893029)) (lf 1026920779659116598)) (node (node (lf 837765199746654346) (lf 9150566955237920948296) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6510223437) (lf 114361557975060) (lf 6510223437) (lf 6510223437)) (lf 210014640521278) (lf 1035947767908483083)))) (node (node (node (node (lf 1204363) (lf 126450951569419) (lf 1204363) (lf 1204363)) (node (lf 96768634470540) (lf 8412697194487219961932) (lf 96768634470540) (lf 96768634470540)) (node (lf 14698569875) (lf 7674539171474529533974) (lf 14698569875) (lf 14698569875)) (lf 3260687)) (node (node (lf 1433759) (lf 8486511165991677591580) (lf 1433759) (lf 1433759)) (node (lf 34638576050203) (lf 74774642589704) (lf 34638576050203) (lf 34638576050203)) (node (lf 1745101) (lf 8560081971703559094304) (lf 1745101) (lf 1745101)) (lf 3490139)) (node (node (lf 120409073885339) (lf 1035922479409578028) (lf 120409073885339) (lf 120409073885339)) (node (lf 8412670172896167502018) (lf 1071946880394756104) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 135805726957799) (lf 909828291610361904) (lf 135805726957799) (lf 135805726957799)) (lf 837755301926486044)) (node (node (lf 11611185315) (lf 8265096210403906191418) (lf 11611185315) (lf 11611185315)) (node (lf 58829979639883) (lf 7453232280287582666764) (lf 58829979639883) (lf 58829979639883)) (lf 811091) (lf 102263910383674))) (node (node (node (lf 13221601413) (lf 9150359765465805717532) (lf 13221601413) (lf 13221601413)) (node (lf 16040452263) (lf 116555346788436) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 828755799991205910) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3309867)) (node (node (lf 11879456905) (lf 9150404810258172526636) (lf 11879456905) (lf 11879456905)) (node (lf 12819325111) (lf 130856380178520) (lf 12819325111) (lf 12819325111)) (node (lf 1008928926708908190) (lf 8560036937906308562980) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359079)) (node (node (lf 10478020867438799962124) (lf 9150485880549023481910) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1035941177416278150) (lf 909828288926007304) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 860263) (lf 1044939579503476798) (lf 860263) (lf 860263)) (lf 837764092583575559)) (node (node (lf 127005875364007) (lf 1008908578226700346) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980293) (lf 792716001010696212) (lf 13758980293) (lf 13758980293)) (lf 8121147495) (lf 1117002667811340360))) (node (node (node (lf 109960357789828) (lf 8412553052910864777244) (lf 109960357789828) (lf 109960357789828)) (node (lf 12282388643) (lf 1026940568519524438) (lf 12282388643) (lf 12282388643)) (node (lf 5973385289) (lf 7305766419586253045782) (lf 5973385289) (lf 5973385289)) (lf 3350935)) (node (node (lf 1237015) (lf 900814490588217388) (lf 1237015) (lf 1237015)) (node (lf 5033746499) (lf 972852292208459784) (lf 5033746499) (lf 5033746499)) (node (lf 15101272273) (lf 7305703377987562766374) (lf 15101272273) (lf 15101272273)) (lf 3359091)) (node (node (lf 10671579287) (lf 1035927976699150390) (lf 10671579287) (lf 10671579287)) (node (lf 48933166948361) (lf 8560226073697495678984) (lf 48933166948361) (lf 48933166948361)) (node (lf 136355080093924) (lf 130855843856464) (lf 136355080093924) (lf 136355080093924)) (lf 918834388602028086)) (node (node (lf 1333122667527847972) (lf 8412670170690432434248) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 13893198023) (lf 891800691847462932) (lf 13893198023) (lf 13893198023)) (lf 1693419988264583256) (lf 1117009263874179083))) (node (node (node (lf 7526974222789667537028) (lf 8412670146501176623132) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015777091735) (lf 1008926170412744794) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 6125039693076896153626) (lf 52232909840411) (lf 52232909840411)) (lf 3211601)) (node (node (lf 5972877321) (lf 981879282807259180) (lf 5972877321) (lf 5972877321)) (node (lf 55531042021381) (lf 7010456377123196321800) (lf 55531042021381) (lf 55531042021381)) (node (lf 107598678076773038304280644) (lf 1071967773129261094) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3473789)) (node (node (lf 2885984291) (lf 7527172404258653405242) (lf 2885984291) (lf 2885984291)) (node (lf 119311039013061) (lf 7231799293808627335180) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315693613) (lf 8560262136579375169606) (lf 7315693613) (lf 7315693613)) (lf 100064887128118)) (node (node (lf 26941055131685) (lf 1026930673317609544) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553310987325458780586000) (lf 891820483057057812) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3227907) (lf 1117012563684425818))))))
set_option maxRecDepth 524288 in
private def p21080 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x390612a8268994b0b346524e3f802236e271ec00f1b7136ae0278daa9c6309741554dcb85860292383c2db065d1c0e1f2833a8e030ee403b46ff87b60cea37ec2670b651bee28385e50ac91bde01483228deb095c15546f3807236e2375c2db06611b8e2bb86728db719f41ff46d18a0e0c92173c16501e10b9617382e50b650a2e37c86ad09990a0e14185ab051507b603381ec8d9b14d46e546c380c638c21b1c36506c5140e2db8502822f019408b407980c601e208cc06502310cc6025833080eb018c03a43a380d20e8a197c04b065d0cce0258332837701240dd43a180d20e8203bc06300ed10ae2dc842a885f16e4217442d8b7210b2214c5b9085117762da85dc8bc316d42f044278b72109a282c5b70a0913fe2db84fe8a0316dc28046b78dd61b0a349c6eb0d25192e375864a8c4f1bac31346af8dd61ada339c6fb0ded190637d864080171b8c00546198de618622fdc6f30bf5198637986728cab198432a46458cc2191231ec6610c7918ae330862a8d5b1abc356469f8d5e1a7a346c6af0d1918d635786348d8f1b6c36646c58db61b1235cc6db0d71169638385a48d7f1c1c36346a58e0e1afa2ffc6a50bfd196636886588d471b4435146658dea19922f8c7030be11be638085f08def1be42f846df8dee17c232dc6ff0be1195e37e85f08b4b1b7c2d242b38cae0aca32cc659056517fe32d82b2801717fc00545fb8bf6002a70fc29f029e08ac15e4ddb80a2387a6e0c06f1bb50e9603883a4810b01ac042408180d602020e0c05103810e9e03883a6875701c41d541c980a207220e2c0510389070e02881c2838f01440e341fb80de07ea0f9c06f03e507d603781f483ef01bc0fb4da980de36a20fcc06f03f103ce02780f280c30134030407f80d601fa03ec06b00f9020e035808281db013c076405d809a017206dc06d01b5049e0368126824b01b4092412b80da04aa19ec05306790cfe029833e97c30ba46e040ef809e03ba5cacb95026604c45ba4b95972a04d45f0434180a60d0232ec6a50cb9347e68f81d1167d38ee675827318a519e625688fe8cbf197c33c4e39804e0c9a6d5c1590149131e0468091098d187e0378daa810f187c0434059806e013402c4dbb807236ea6e7c0391b9d38de53f84ad14c538d62da8d9e8ceb1bd433a43a980e20ea2719c0c302f50eb603883ac8d931b2437d87090be538c601680789c5f0f3402282df06a20cc2716c3e30b11188e31180869c57023404f824e9c530c3428746198c32021a370c6fb0dc2169230dc0a1013e16222fec00b010e186c2fe463f8d4a18fa713c04f02ce03b2333c6e30ccd07b614f81ec9c4b105c25484829bff01446ff4a2b95060e745154e2380ce07b270bc68303be18ec37646838b6a385a328c6fb0ca1185e341865f0c2d185631f86a50c29382603580b904323822710c19704d9387e11881c09c3b177470dc5f10dce1bec37c463b8db618ea2efc5b5082611842ef46078c0e1a326ffc2311bfd386620784ce9c2f16f42ee46998df61a62374c6eb0dd1188631080868d2b1a54357870e8d0f1bec3434e158b8e12b42fb4e1382c20b1a708c253056e0a8a707c3dd0b11373612085888c6f00e46e646258dc618da078c04f01e1016605a805881d7011c043862501d5193e383864e9c1b0284163460f8dea183a6d6c5f70e0b17c46d687049c1736643594e09807a01f230ec61d010d19b6371866c8cd301c41ec80a48c4b1894371861c8c5b1b4431646398de619a230dc6f50c3504a603681288c03180431c4e078e12381637d86c8870f0e1c02f412d80da034c0964e03811e0b1a700c051047a37fe0c381c080bf013402f46d980a208f40c381c28c0b181436c4dfd8b7a37ee2fa8d9b0bb5016e01d805a9baf01b40964d9f8b7a367a326c46307f215346eb46098c1219320c7c18d031e16ca2efc4290d1a177c303c6070ddd37e60b684ce827b045409e460b8dca182c3828df78b7a17da6fac25504d537ce26785b908221aac34484289be317242fb46478e0e191a6f7c0a3098937b62668deb8d0e1bec3544de98b6a177a6f3c3f90999379607482768c6718cc344c6eb0d1118a630386289bc7015c2298af68ca71a7c35786528d2f1c1c34b46038c06192c13b4de18d0a1a4638386909bbf173c2278ddd81d210fa6edc23703e937662f9858f0e0a1c1c3694dd78bb61334207c6e90dd61aaa202c4050122103a6eac5b9088a10442134dd38022009c1904dd1854e0aac0378189047207d26e7c04d017e01626e6c04d071e017a6e5cdcb16ba0d3c5ab4dcb86c62d7c1a98b549b930244050817a86c70d8c1a68b588677014c19d4dc784ae09a26e2c097013a00aa6e1c5f10d6e1bac37e4dc180a60f7c19d4dbf8bca11ea6dec0bd02b205ea6ddc0bd1b73013402c4db788e217b26dac5650ac2135e2e885ea898308d42c544bd82ba135c0bd43838982028425e405b809a03041c1805a9b6706ac0d1802a9b63170c23385de9b5f17c434b8dad8e0e1bda6d5c23b03ed36a60c581f29b4f15cc1ce856a9b4b16d42ee85011b471b9c35ac6fb0d69190e2f886430db61bfa6d0c39d090d367e2ee8d9d8bea366e3728d998e0e1c126cbc5b50b8211542ef40db81b6049a20dc5b50b86177a20cc419083600aa6cac4a9082e12022edc5b50bb5364e1fa83f91451) (ReplayFast.packedGroup 6 0xb2416781df16e61f2c1398b6b026204d45bd476780d601bc11047618a9e1642395c06b00de01b460c4727852a1f84760809500421c9c3ab81c10e5612743c9876709421b9c3c6868700e201ac036876708b21bbc35684970f22104c213814502d60b2c25184d10f160ec41dc8bb3170209cc5cf472b8ec216d438f82b10e561e4c70d8767883611343c747618aea1e7a395c71f09321e3439584910f211cae24d878b00e601c4035879f01ba0e745ba4727852a1f8476087610efe01bc04a80210382024c044806b0ff22de416782cb02f62bf4248849b0ece1c9c39580730f8a2b140e88b9a8e5701c4037871b170e1caa5bcc7f30e361cd476582530b6a064a3fcc0891c791f6e2da82b71b3d1dfe04a81fd0112093c3bf47cb80d601b45bc8b728eff3b0414a87e10ec2025404987db0ff11d9e15685b50efe1d9c2e184930922125476287cb0b022db672a86568fb7079c04980890fb61d9c248817a8fb7024c044806b00da1cd40bd849909361f6c3e580dd00e62db257ec09500420704037806d190e32340e88afc8f8b01ac0378ba1026a2fc2393c727022a1f125b8c5b104d91f562da87d4901b13b428047f9858e0b523f9c06f179e1fcc099813517b11fce5e7806b00de2dc40988b8e8fab386c3bac54f0bb91d9e3fc87348ec312743b384a30ec11d9e04a802103820ab42da806b00da160425084970ece0514165877508b21f1e32b86e91cd51dd6038806f0eea1fcc5c3880c8ecf16d43b387d51c3636c23b0c2ad0b6a1d843e38db10dd2195c2ba87ca97730e742b34b95873a12025b7c41308512dae5dc8b6b02662eea57fc5cf1bc9204e208844908511f86760809501260224038806b001e00843d18aff179a1ce408a87ff0922124c24a88130fc21f446dc817b0382037422d816d172a2f945eb8b6f15960ecc23d81d517c60e245f44c1d8b9e03a422480dd087e37842144bcd8f0a025401081c100d601bc0368bcd0ea6306610f82cf02892f3624b87ff09461f44038806b00de01b40a282cb104e2e1e0f3839d1a2a31041398cda95ff2bfc39c8785012e0254044806b00de008403681c1170e1d4c251849d043e1f44409840b05920fdc64b8c8b04e6307a5c3c07100de01b42518497104e1f443ff81e7073a324257fc06f00da2bfc640882703ce323c1658bce95ff1e143a982b715fd2de65c382731772306409b8b7895ff0224035800f00de01b410f82c9059e30746dc8c8301f62bfa5c3c06b00da31fc5e68137170d3b4632d8ecf8c0a163a640c2b70f092f3e035806f00da2e246408137179d2e2e2768b8a9d9b069c1104ecb856e1c6a764ce670ad11bc613b86f10bb91c1638285f483270ab40c947f9822a1fe25eec5af04d92e2e2a5850096e701ac0368b7317152e4e2e18ec896e72dcc5ee81351725180e301870a97172e2c6414ec984ee37a4378c6090de13b1e25584829d8b1f6c22c880c9d87181c2144ec1803e024c0794e6d8c0a196a72fce6d0cad2f462da8e5e97172f4409b8b8a96e704c40998b72972f04d45cb4ebf846e062c0e141938aea079c36f864f054106460c881930b653af634c86a9099d3aee03382250c413ae60c381c29d6f01240be85fa9d6b01a41ea861897670ec41dc8bb29d6717142fa4eb181863abe0ae80a49a8f351c1ae8d589d5b08bc10b81f3831207ca403c577100d3aae6d185dc9d531644609c6050dd92f2e5e580f7020a31e25e5cc1301fe2f2a61cc1d118713a9e01683b300ed3a9610180750c2a388a751c6ad0df13a8611e81c09d3f17542d94e9d8122023c2c44e9b82be034c0794e998ad23a5e15a81e505493a5634f870f0d3a1b1c2b3859b0be53a2615f825d054912ce25985f29cc30adc20d8d9b0bed395e11982c68fef1fdc25686851be736642f94821895a18d441082b51cad20862218df2900f13ac28047f78822110c2144635882218d23ecc4ad1c2a1e6e26787338d5a1c3a31ac4431c2a10a4344870a827f1f6441087f70e661e6c74486cf0d3e04fc7308806827f18d43fb813f0e651e6e157879b1d270a5440fc25704d51fde3fb849d100d1fde24b87f700ca01a40338e730d3a1b1c40f4e8b8d5e1b2a194ce8b085d0c7e18f801506513a4632d86050b293a3e01f83c105c60c82746c5af0a1d3a2e34686f89d1301a4033881e9d0f12ac267456d8ae215b2742c6870d6a13fc2cf8426891312c424447d980d2019c3ec86e71c0a207e731881e9d07069c1364e81834e39fe12b826c827f0194031816d027d15ae2ba86df0d7e15aa3ecc7d9100e39f62de84671bd11f6624c87d908c239aa73dc2b5054d39e635484cc9cef0c4c2844e7589ee00aa739c4ab090939c634686ef1bd139be0328069090e104c34d8e6d8d1210a2735c5bd1bd119fe332867e877b0fdc2bc83bc9cd313dc27a802a9ccf1afc36f4e6580d2019c731c56f0ad539860328069092212643fb84870fb1397e70d85da9cbb095c1524e5b831207d22b6c06900ce15b272cce251caa1a6a72bc16b05a539563748de88adb13b42b644878826121a729c06b016e0292728c03f00fd393e307866a9c9b04dc03a4e4b8c42197415e4e49806e01fa723c15f01a60492381c2e10e0501e60568033077201e2722c38b00c138ee0b280ec85db05a426242eb85da0bac2d94d399c7634e2721c4130901)) (q (ReplayFast.packedGroup 6 0x3182071cb8701c50bd60268b3a836f014c0db835106ba2ffa0dbc053009a2b641a28ad681cf013c0268c7e81c7039c64380e30f7217940278b9f17b5039e64380e308de1ee4073875b036e1eb2073cc870f72179421b83f901cd06de0748c870bca013c0268aee81cf1dc462087e481c71ee45eb8731190e11cc21b8b8f190e17942ac8385191632345e783fd07e2205462087130ef606dc0d9804f009a010c5778b3b01ce038c17f82f50bf93106027804d01d22bba398c4370f722f5c5c78c870a6a11cc2ac8c8b191a2f3c1fb881503a207342bb87310ef6201c35a87c98daa1642398c411183a06e439884a30f9130fe727807697af321c3dc85e500a201345918c870f7201442f2804f186a01445d0c0f717d91ee6643843707da014c0268c190f7211bc1ca82f3052a321c22085e90b76174461f8bd718822e8428a8d6697431dec3eb87eb082203a45d04c198ba60a4c2f447b98f7210dc0298295187e30641a88d4e8f73014c028804f0eb6326414a85e90ba230fc3dc8c3b18da145463d4c9981d21eb264bc411084d321e14a8c86970f174c1488b86971f15545c783f9179d2c960298051009a2c9465d81d719bd32460298051009a0d341b28b24971f15542ad8b8e902b1ddc0dc8814966b072c0e68b34991f323c3f284650f59323e22784530f6532363eb81b90ec510de14a8436979f1dc40dc8804886f2f3c61f804f00a601446b08d4f18b233c421b85eb0ba2174c645c7eb03721da2643c09d0132013c6438c8b01fe131462c4c8b813a02642628d60990f027404c804d098a2d12641cb4301fa2bba5e7cc3f179d31fe5ed8c7f15a6013c0268c8181ea2bba63fc04f17b601345824bdb97b603ec0808bc097b72f6c07b8c2098a7128c3984c3f813a02642624bf181ee31525e7cbcf052a2fc260cc04d16892c3e027804d15f22c3c07a8ae097c72d1462c80f717f52f3e04c809d098a30640278c3f052a2f3c5f1877b0e9a1faa620c051052a33c261fc09d0136014c02885130b1634246c085151b2130662f283891ab52fc65ba8d5a8d4f37cc3534be3813a026c02980510ba22f662c4853097af014c6a74bcf8ba617a25e6c4a109460c825ddc05300a20d5c0ea8cf896072c040e98b02976707540ee8c98974310fc6f08426973f026404584a102f52e6e029804f009a314459e80fb19452e3e3ad81b90f712e2e0d38e8d04d12e1e028804f04aa0a225bfc05300a22dee279852e96f3014c0268b3d03a234725bac09d0116103259fc38f00c118be0af80ec870f0b6c1a3832e806f00dc59f429f80760e1a08bc015003a008c0148419086501d664f81d11939001e1e082e30749000e0c781c080030a7c1018003022e00040038b74800718bc316863f0c2607b4001807496eb08947524b7385960a9259fc0b500b9202632d86c70acd1fce363869c8fdb16fc2ed43bb8b020eea3ddc2fb0f3313b427f46c98ade12ac3cc859f0b3a1b242b34799895615bc74a878c8f2313cc3f9478f84b609b23c6c4ab09011de627785668c7b0c2c18b802a8b0f004471c40558f2618f402a877d0b0e1de43c6806b00de201c0cb82208f1b18f402a85870ef215dc35a86d50e2e025404982c70f170b4412185908b0f1f143c940559d821c5c2c3809500aa024c037806d0fda03a461f8c1b053e0b1c62645878e2e025401081c1012e02542c381b919e91e1628086af0dad1d5e29f88228c7b153c31e853500aa1c5c04b80950126154429f88230efa1eec6db87ed058e131440484ad0ea118f602a8717012e0254049863d0ba20b1c2a78785056e16246a0463d8a9e1c5c29a85e90f2618562a387c51039015638b80550a6a14fc2a7879d0f46077e2e885e880ab1e7c3c987c50f3215dc5b981970eae07f438b8ec100d601bc27685010d7a18f43c583af043e090c0ef81e3036a06c402a878d187e2df471186150d851e363c787568f171e4c3e2879900e23b0438b8757012a00840e08089001e36e459f80230f160e743c884930f1a0c9c17e8c4f0f1f03a43c74b3f98a633ac59f8d391a3e03ec6524b738ece1e4a57ec691087d2b1606e88128fe7155c284472b8b721caa3f3c50b0b5e09a23f0c05716751f2e0cd85048f271c5c04a809301120b1c12782d08eff1dfc5c183b116fd1dfe1d983b518c91d4615b8d3c8e9b03a462c474b812e02242064747812a1d1601081c085170fdc14547419d46133a39ecdf30dbd1cae129872a8e5f16c4135472b856e064a393c68d084d1c7e339871b8dce178238bcec1052a1f84393871f0e361cf43978717055e170c2da87410e8e124c24f874b0e8a045439587498be2195470847418e2e118473880dd10261d22397c73d0b8616d424e84a10e9a1d1c22c8de90dce1bbc34386990d5a1cbc0b582cb09a21d443a086728ea301c403584a3092e1d143a5875108263684213829b17651d06251872b0e891cbe035806d02891cae2b987508e3701ac037872f1d9a1de42bb872b0e360abc39ac5bd0fa91cbe3bf80950042070416782c90f8a1cac2e1806b00de08840cb87410dce1ad43c9872f0aee2e2c39a47c580d601bc76647938fe62dcc14f87ca8eff01ac037821e8e8317742a18d970fcd1c7e39387411d820a543f087570e561c7c2e1809500d601bc010806d0382153c3ba86ed0c761d9c0cb821f0486) (q (ReplayFast.packedGroup 6 0x54c61b8c730646141c0c24137837603f40688343013a022c00e800d026e089e20383c102a504de00380fd009e013421c8ac3026e06ec1a1809d0116128c113840d15e910e607e81bb01a20d0c63680eb02a50bd60e58ae88377137c1a180d101fa05f40a94185839a30c20a9c04f02a60d2c1a88c6481fb001c07b80d105ea06ec00381b701ea061407e8343093211da0c2c18501fb0d0c02685e501fa0fb454f87b906922c1a17ac00701ea06ec003860d0872001c07b8343036e178c0dd86fb153e1834028804d05ea2c9a396c413084d10e61a1809d0116013407b84391615178e30681bb036e0344003872d01ee0d0c218801d001a0c9419087cb16fe178c23b47cb80a201343dc87cb0a2a2c9c54f8b008f971f5c06e8c528f7301345af8a9f16211cb607a80068e2717cc6cd8de88c1b001c07a80d1037606dc218860c8c4b2cac59b81cb163918361a88343003a003419080990116126c251847b02f6179438946018c1a0b7c75b45319d46134228cce230c7e3aea21ec09d011610e626f840c87f710842d942ff826e04c45c641bb800e03dc0dd42f596320b3c21c41bb800e03e402680d1000e0d0c07a8b0d03762d441a283fb16b906ee026800701ea2c341a180990116007400681bb179a05ea0ddc34302f906de003804d036e06ec07b80f9168506ee0db80d1009e0134577835518ad06de00380e7009a03441a1804f036e2bbc1a88a9f17e106de00380f7036e013407380d106860bd41a28a9f168106de026800701ee0d0c0738a9f168209bc1a1800701ee1f2c21886d081d7007400683c90781034606880eb000e013c02980f718a103460db80eb0686014c16781bb01a234ac1b283fb1a5103460dd81b701d60d0c1fd81d101a106ee1a182ff01d606dc1678a9f087a1bec0dd443d859e014c028843d19fa0744696443d86ce2eea17fc0eb000e06dc21e80f700a6013c17f8c68887b0d0c1fdc09d0116138c20641b781d606dc5eb43c188620c82113c3f90e5906ee21e8053164a073466341b781d604040034183826e02a403b40eb800e0134029804f15e603ac07c8b5682fb00740068499044d03ae026805301d6001c0278af301ea138458440eb809a014c59e804d00a60d0c6478b57052a11e2003c343013a022c0be840d00ae001c07540fd81fa2d4c1a28b5e82fb1804003805709be03aa0a9c04f009a2bc41a28af481fb0d3c63040eb809a06dc56e400982a61782003c601000e0d0c04e808b009e002407580fd02fa0d441ab8bc9181a101c27280fb17d105f60268343003a0034190809d0116013c56387b915c610ec56e840708da146207ec6011036179429a834301d6001c0048441013a022c02780fd06a210245e1843b0f861fbc2f0857902a73b3c37640fd81d601340048007009e2b1c21d87c306860274045804d08120fd456e40eb893603ac004881b0686180407e835702a60d0c2188dbe82a70274045853081fb013404e808b081a2b72075c00700120f5c40d804d06a20d3c57180fd009a054c2838acd07f603aa0a9c06300d22b041e08ada81d701340288acf02fa060c0278ac702a6010c30e8625159606ec0e5827301d52b2e04e809b009a144c2c58ae481fb00241a8881b069e013457186010bca03f2004c81b0c02014c5658c0300a6013456c8367180e17940288bef068600242b246078c0e1782565c60109be31b254fc4e516e9206e0298a9f10362fd254fc04d15a5206e1a1801d001a18042188321092a2e3c1df83c3000e013c1a88c551aaa324c21d847f0fc518061a1801d001a180424d849906422a7c40d4ac98b8237a254fc053009a2a7c56c835f17fd2a7e1aa834715ad18063008343013a022c20383c3191e206e029804d15be30141a58c008e2b0d0c647460180a6180438a8c0506ca300a38ac35506a2302a300c053009a31ec56c45198a9a1fba1b4c5191ae60da46ba451986be0d846bf451786960d5c1aa8d78891b0d54246450388761f9226cccb101f631c2246c35106ae362221ec24303a22c9221cc1cb16650cce3058682844f126c1904185868611e20a3c5db1be61b9207ec3430ac90346029805119f6324467c40cf819e0d941b38d7e819f35ec1b48d7c800f001c029804d00ae2b62004c507039a2faa003c057009a2b841a1800701c6323c23c8ade800f01340288acf009e2b1c569809d008631fc565814701fa2b7c26c8add036e1ee41e7834f068a02c42f28009065a10e421e80cf03060344031806900ca2b0456d8ac9091a001a0c1c04d00a22b3c116822701d72b541648ad081a3051c310860101a1033e0268adf15a617940288acf153e05f40c280cf159a1acc37285070a06176c40d40d181d206ea067c18503061692004c04d00a22b3c0278ac7153e010c38a87ef193208b4139861d01d619b400480cf01a20ccc28c8517191932660268a9f1b3d32362ed8c878b4a1b9263fc4db09ba31ee56f834d15b931b61a18b7498c30d245a74c4189da15c42804c2589e6142a5efc5650ac613cc2874531881a3032296c5310b4e14b2368c01d001a1b425ebc053009e309407b8bde973f16f42f94b8f813200642518126902b06e461a47cb80a6013459e834f168d1ee6029804d15c60d3c56c473180a6013c0268afb069e2bca389c053009a2c441a78b08886f15fc3e542ff86ba) (ReplayFast.packedGroup 6 0x1b726d8c4ab1ae936a620b84a91bbd367e31e850884fb09f41524d9b8b8a27aa6c8c3170a19360612388e698e731cc6bec6d50da638146cc85f30bf2166c74c4c658daa1b4c7028d991cc63a5c6324d758b9217ca6b3c2f71ba917ee2fd86630605356e279850c97e307945f84d4f8766164a6a3c22f05a911462288dd10a1d34e620984829a5b104c6d04d2b802600a41904d2988a237442854d1f89e63a7a648cc910ae615d44724d1d88263b1a66dccdb0ae615d44734cdb944e160448b4c8789ee13d466d44078ade101a3f6c5b50b7e13bc64387ec903717242fa478d848e32320bec5c902f9181e303842a88a316bc27b8c1e88972a042098a50888b111440d878d0895098e13182a4888b114468e844488a328e4528845113b93476223845d13cd34560368021183d11164fd844514d9112e520844b13c5046e5cb82bf02363426076828299fb13bc2b44b6d8b6a2db267dc2a7055201bc1314cf9889e242266fc06d00de0aa266dc2630056332608e8c1e998f115423489e684c7098c132802a832b13dc0ca4cbb845e07d2658c5c10b86256a652c39d0d9130de2b78c36993f13bc74c8eb2993b15bc2bd890e98c315bc6304c99993215cc2ba88ee9933248c2c08a349923243c2c08a20991f0e746d38c650ace079415a859f055204446d04acb873a2b2c32d86df03ca1b1c6cc82a5056a3192646cea90d05321629d858e98ff14bc2958c7b87ce0cea639c5350b2131b63dc848098d312c42f94b37882e2cda632c5670b3617d2630c57b1245314e2568df88d271a6c3498dde986f15e42bd88ec98631a4c34d4c278a8615344ff491b8af615dc48d448994fe12245354b2789562c9a611c4b1095629b260fc2ab054e08e40fa4c1d8962299a609ce191bd130366d185da8f8f16d43e34c0b9bee044473d4c078ae23aac3cc4c058afe19ca601c7990e4f1c9c35d4c0185fa0bec4ea4bff85fa3a125fac19b1b492fc612882aa97072e0c35d4bef84ba3a2415f85d305262fae0db828497d312b42f94bd78a22142c18d8e74979b3a5c2fa4bc381d21a3c3158108977715243dd4085807a02125d9c44708b2299a474c57111d12e5e12e82bf054d2e3e5c7857f0afa23b25c7c91b0b0228b2474c5750ae623a2109c64304252e366d185e097071a34217471b9d0a1c6a3a0c4ad0e812dfe17483df074d2dd61c8803b07312d7e276857116a7370c280480989da15c44044b3f88a6281259bc4b109012cce2e384b11b592cc639984cc965712c45354b27895a297a592c5430a8a281258ec6cb0d5e1e6258cc0070f7d2c5e1fc85510b1d2c2e2168b098d1a1aea583cdaf090d2c0617782e30a112b5e56b870a8fdb14ec3f64af586221e42579c28701a7057c0698126818b03142064af18a861642575c111054d14c61fc853095d31b542c74ae78b8a17ca368c6d10b22072c28e4ae581d2317251bc4ab095a28da3c6c44d08c627621b1c4130f19033e067836295c712c45344ae1952a12ac5454add9a8e2d0a2efc0dd0bbd103e20785e095b7182c6f4432d865a146a56cc6ef0bc106a618d81a90a1d2b5e374868295ab19cc3738682959f3a2c2804acd88ae11645024acb9cc615bc7334ac38b7a3692560c6e70bb51c8600387208f57001c3d54a9f8a8a1eea501c3f90b2927f60c5823703f5206e22b8459088627ba403c5c5037205f23fbc6bf1cc51f5e2bb8a9a800308a400047cb8b92398203acbb300e9145e2e387f6827b0abc09e43698a2e0da23ddc5710f751ee62b78e948e0302b4380477988223072398c0311c99122620b848883db08ac0f641bb879a06ea38ac15901d918be069862e8df715bc3bc46d18a6e201a361c0a70d851b362da8db08cff08dc6d4460d8c1a2c5c0e88cc88c1b072c0e68b308c030fdc26645e3830e0702108c643042108c611881c68b0b061c0e245838aee13fa26fc5af0a5d12362ca8c130bc110f612b82a6887315bc2bc85771459101e2bd88fa85ff0bfc5cb8c84878f151429e854d15310f0e2ea84f30a510f062a7853f1405033e06786cc86c7033c5af836316c5033e24680ce877f15442a78a00864714dc2a2854314050c06500853b13f90bd605a8e4884eb20bc41c82fd1061051e2de8146844f0b8437f41bb85ba0ec41d041b7831637020c2c0bd167d060e2c180a30b0905f62fa870b0c961adc13a85a10a3905361ac83b9006602b41e782db029a0e1c335866d0cca1a04180845b07fd05361ac83b9006602b4224844f060219fc1ff40cd80ca03340a685fc826f1124227845514a103f605f8b3e81d7018402f8091002a0cea068c57d09fd00be2be8da4800f0274045804f0686034407e802f01d60d541a88c71081a00bc07e80d1000e013c0758355026e054e0808c28826f03ac1aa804f06a2138c63840eb809e01341a18af7068e2bc40be8714805f013c02680fd036e03441a18051037600bc0758aeb15ce2a7c0a98af5059e1cc457686fb05e903ae1a1809d01160074006822706860d2c1a880990116013c25180eb02f6309a075c04f153e0f0c611402f837603f40688007026e00bc1a88357030a03ac1a18495171e10f424f83af068601440278153186e31cc5c18c1f077e1b440318183019631bc3008c3081d706141a180eb078e054a0c2c34306ae0d44027809d0116014400e800d080e)))) (q (q (ReplayFast.packedGroup 6 0x2ba675485e0959f105c6ee47f385fa1fca533c6b515d125466e086de8d2b171c34a85f29227171c2e4896291b70a5416947f385f6275a244c413082e29020dbc45514cd04763f98da08237122408d811d1d262a3c5468913023f15d446d411b8942046c24b8383023a122408f8b171d26254423a8acf164e31d40db8df10e161ba436641b7856a09cc72e81b71a052c5e5d9844d147525464a88d1d12cd047e2448e93023a095c1368dd1023e2a1c088811b0d2725e43498a728913095c2444aeb856a2bac241448989421222565c5bd04da065c6014489959616f42448beb149e11846f48c6514fe104c5958b1698cb046c4b989171d26047c6e882a714d62b3c23a8269059203a41238c4497d72b2c2de848917d62c2423088f497d72b2c2de85710a9638845f54c0b896224025f7c4b1162d2b2e1368dd1023e3a4c244819715022a5458e8a6d0b8e308c56546958d2a10fa5c6c54315af2b5c5cf4b178dce1b9434c8d991816120a584c4ed0ae22c5a56dc5bd15b52bf65c685008f0b2bf43724489823a09ac13681971ba2047c3c2828f17de246c25585bd1ba20444244819718ca25842a586cd1b4a1b9c2cf8b0898cb16f40cb8c6c97df119c2de8c650afe119c2de8de90dca1a445f7896b14c6152c2568da50b3e377a5f7c5bd08ce2fba636c4ed18053196487857117dd300e2a58da489131134244478584da3744088826b1d260a3c3c28c0312fa1a4c53c4c039ba204447498b5f117e1a4c48447859d262c741368dd1023e065c4888a8b09da1e125fac1971cfd2c5e2a58bf48237095c58b811a96bf151c1004b1d8afe15c4491411b9d120a3c0db811a8c2f185c1ff480d8a860802102cec30bc108062bf85b7040219cc36f8b5f0daa1afc2c881ff13e9080610086d50d6a3814406820513e9146658e89f4844b089428c4bef8a962fae2ed8da310192e3e35a8e211019236620b88d909051a8e04386a3097115162b8854505f6117c6014b17804a3322584c69909052b663cd85f6959f3a6c0778025159b099460f4acb8a8e17cc705880c84131674241420189da16441008209159e27d23c2cacb0a8e1e12565c2470a8e164248dc56f123529762e386a7099d282e2e3873c9407171c2e4895c8cf312ac33c49f589da15a24edcdc30f31274e0748057021a1344358c62b0d6123a627785cd8b9a06e428e48d9986210fa3dfc7f30acd1ebe2168b090f311e364748b8e8ec325440748a3a8d27105c25486931c491b4e2db8b5e8d372c24282464d847e000a2ddc465089e27622a9c45f0892279a08ec497023912366ce8de88913170472c4457856a3972228c2b503ca39721ddcc311b290476251811c828f15ec1dd411d828e336c08e845111b6242a228c14719b6128408e82570b7a11445278917144e153c12384610bc2123472a86e70d361a1c136872d1ba20ec4088848888a3051c66d811d04ae12843df811d0b7a051c66d845108c23952228c69b0d961b5c3858c8f1b021d820a3c4a3028d0eee29d878c828f128408e8c37028e114447983bb1411114622c88db15962392225c0f5099d051e0a3811c8777119c22b41478956153c2338146823b04741dd8a9514fe095c5f7829512e609a41c18a6b1ba212c40748e9b18b10eee251811d1d26095c54584ab0942296c51a83f708b6114473c411d823a0eec2258a8104ae156c5f7829512ca17a41348a5d0ba2374407481831d363172225c4a3077632447498a231222095c1fb824713a6164a1ddc4a307750fce2c886d51bce1b4a1ddc3bb09423a4c514844b073a308c63643bb894612847498c871d2612ac12b86c9073a116c22887091aea17cc2fc894b0b760ad4744828f17d504762508e93023a0eec1f98a7f148e27d44878acd0b7a154c2ed86ed0c0a32743d743f38776047425083f313f2293c2a9845d0bc21b9c343872d05ee128c51343f38b7a12ac68e864d13c10eee08e8e930942296c5028a8b152a128c25583f2823b0eec50584a1023a27c44858a430aa615d422e8c6488c7091c2c8411d894204742a984628f5f091c5014463993a118c2f086ed0c0a2c5a08ec8d913b61ebc2ba845915b2047429a8c658bc2091c7544ad993b6116446c857513a22b2e1fb854f0011282e1dd8e9304ae24444fb8a810aea2c5c4e9cd7d139b12b4532445787ee153c123848c87770eec251845691b7091c3fbc54f1919115e12b84a108ae336c3fb87bf91ea1efc50547f799b616f43fb845d1caa1b5c22e88db05ee1cb4346855315b1236e2a98d810b211fde66d825713a6236c3dfc39d048e153c632859088af16f4255864d0942347465289cc87773a4c12b83bb18c2115c48c89fb048e15442c88c231af9115e63082570956115c1fc85511afa163a22bcc6104ae23843df811d048e31ca1ddce9304ae128464c8457145224644fd8a5105ee16e41ce83f5159631941dd85930cf608043fb44578942115c643cca51421115e12b8c871a2a115c22886a89a2b12ac6ea8c87994a275a08ec2571a5204746df8d15190e1424285830d1b65347625585bd08b2395434d870b1a3a37dc6f6c111056a10f21f9c3f31469114620986870d32109c68e82f3022211426f3ce051b32327a6eac4571bcd0a461488df49b831a5c2414dbf835609b21f9c2f707e6115c6f6872c9b6f15446ec46dd8d5a) (ReplayFast.packedGroup 6 0x1b471843c38a6a30643ab40218a72008429a8c29078514e629a84df012e0254049801701121d142c4852c89bf1bd402a41c98b56137a010c7f90e8e205c01085350a72306440e40218e8e2d6c37a809501260b1c04a80210392025c2c68b4b165a14543be82b70f391d1e72285351c92174404b80950e8e2f62724c535183139162a3881c8deb01bc03686f496b7025c04a858916b5205e2a388169853025c04a8588978f16ac134454998522f1c610445d8a921172110c221017201fa6d1c2b10ce52bc62bb8af09afb373c16b4bd18aee2f42693c6390cc50f161e28e5093b715c44ed4d238b920adc1578704960317d47058c40874f2c041d34ce382ae38ca35cc2430d71337611e8e01031b07040c68268850b0a1414481651b4603b2106c2ad041933467428ac08def004c37b4ccd84b209a2662c1a7184932fe05e817a8a7b0d74693420387d235f20b1c16304050cb629e832c8c4b189465f81d1039a333265fccbf03ae338a606c4ab173d2eee248849d024d11765dd845d18192e5620b8b949907170c3ba4be5847607ea1edc3db067d17ce2f98cd11a46072c67945f38be607640e78cdc8be733140e98cb8841312ac6cc8697041217ca5e9c5b90ce52dde5bb8bd302662f925f3c54f0a8e14fc54c47458e8a0292083cc83020e03ec62b436d8bb21592116c22d0c31089e1b6822686630b7c1e9833097b7094c151416782ce03c2568cbe717b62b42720ca1b01d2252a69bcce904e634da11bc0c11c89062e0c58237038138f62f18039011e36e21efc09f01e5017607880ef011a004402e42e987be0ba41a04279808e012413c4e3b8b1e06ec3984e39895e17ca11fc23f038d081620884470409388e2a185770b6e2f442cd8b5298cb33246324df38a761f6a3c5c2b50daa1e2a6eec9bb056e25ba0ccce35033232326c1c5f503330ad40cc4c8582aa0f447254c7d8d8a1c32615c28f1be9304e1578672980b16d41578ad48ee30a3c72043d58b7a16d427786831c6a2b5c25b86e70dda055470286c50c0a15a428d804b07aa0a6456a46b989da1ae436387710a012fae6f982d504863232103c041040d194e32984828a07111c2818e6a8c0717243018df0870f0f5c1c34be7820203ec5df46718d0e19c25e3c5e518592c3e0278b0f17d62f9c07d8bc697d703dc0808c2a979f171c3018e149793313421d8d3693eb0454712480f808612b425587e29017001c402c4ad0f59200e22c8c128b4b09442d247e5809e01345e481d5158d1ece76185da8ee30d4c0cb81e50439140e3738687192d010e021809d013616220ccc24305a1010e00387b30086203c0cc88050a7e038c00387b300a6013c3b888030ab631f42818d828ee3001c3d98199100a171402886d11d660ad43b88bcf052a33d23b8c051009e0a4c14146d189d615dc384870b0e1a1ad435b86050da113a60e585908333014c02885590a59010e0cc88050b7e1dd43728d990dda181436286e71c0a153c028804f15ce3acc0aa82b5096e010c15b8771051e0a0a021c04310160f562df856f0df613bc2b48c85191a0f5428e818113e912de2a782470af632320ccc0070f66014c02880430a5a155c40184e90a661f942ea87711016153c34186e51b321bb430286e71c0a1ad42de857709da17d45cf8b09188232342b4858f0fb6055425b819913eb02cc11244e98b7a001c3d9805100a614b42ab88030aee153c02684e91b4a32340eb81cb16591e6618987908e6315c45f543538ae227d2182c5710f3102a60548730806b00d41a982db09fa109418247338b6e3012266c4cd0e6617da319c24d0496029209ec41301ba10a4319813c9afb08d47584cf982f20b52661c56f0af228d2640cbf9168603dc62b460b8c161782601c2230442092c0fd4369895637c21a4c36916a20d245b140ab89ea0c3c2844001815600025edc10101ea2bb25d3c5bd18052a062ea852e89ef0c746be41a189ee068428549cd984627345404ba599a62d8c0e68d048327064c53c420d83ce08325ccccf91231082e5ed8b0519022b4a103c0711bb9080e0b482a683ff07fc6868ba7040e332a0ffc20303fe082c5d242039732080c6614e1b845e07da6fbc03b00bd37ce15a8e348e0300cc3804de7831207e26efc2cb0879375e0b08dd69bbb0b8c0154adf82a62f9456f80fb178937560dc8a4c82a72c340a98af6961b03d407b8b0c847308e40fd4dcb856e26026e1c2891c760a12601c5c718051c7e2da871e86930d245ab4dc1938212b44d74dbf85c23602663c467198d368e1448d9d81ae16ca1a7c34f06ce2cf26cacbdd0a15360612c825b005535f61878d2896b32bec21d8b58891b16f424647138b7a1c4a521c59d084d28de51b8a429a531e3c1368259005534565a38d2303a233ca521ca390962290a2ddc45b0b7526764cd84b1133932462e98c90922716f44894c9184c20a12597cc9119ba07545974cdb83722a4a648c1d303ba2c8a647c2c11b952cfe59f8a78990f11846484c73991e321a22fcc7308be11244f74cc988c211544784c9188aa28fa647c45f089227b2643ca3f08a62782639ca4108a6278a636ce5b1cb9319647e8449121130c62e78417073a12c45678c3109012dd61cc8b751b71300e2e28a76867b0b8419e4beb89da159a5d9cd051a6607445b14acf89622b3a58bc0e918ad)) (q (ReplayFast.packedGroup 6 0xede6158e3c85b316dc2dc8a5483e72a3c54d86c9150d060620f841d005505963bf8b5717020ee4637412d87923942079c0910989037e5ac8b6680ab015459c40cb8b6a387203cc3651c9e01e205ac3cd0162185436d40a9811a0284206403d876e0ec42b3400b838615746b1400385622312000cbf7016a207c01e8e471926032c0328df504de09ac760825b000234847048ead1bfe2eb46878ced030201240018e2b01e5000e018825b009e07f40d28d8105b2002c30880a9159d0006135825b007a37d400081651a750006135825b04de37d45fb80b5103e00f47238c9301be000c5d681350002343c1ef81f281bf09ac12d826f1bea00f45fb81a501e602340ac8db9163a329a01ec26f01be36ec3be4003816a00f4001807c81bf2fdc62a80f5194d02d65fb80b5194e037c07a8c5481bf037c05a881f00b204b40a24b1d82022d0258ac145092e375a05acb0d01bd000e04780b9016a34845a08df504d616c42d5800303a233b206fc0df0ef92c366dd826e81bf37d406f8b14825b125c0964acf81e6056465340c7818e103250eccc7089e27ea4fec2fd1706205a4f8ccc713de1194536491d93e228bc2c0891c93e315fc2be88ee93b72c7448e8575153504f60b6845b0279168e2db85771825120e2db89da8547194434c82a30b46120a422c8450afa21324f2c3f70b291bae2ab8c248ca7194c5ed458d931a11644c842618b5e09846cf454d8a1e0dc4285452b8a8615344c382af10dd06462d785ab0b6206444fe8be50a55147615b8e148a330adc6f8446987f20fd450e445f8afa2ffa21ac5c50a390f162e38be8874715bc2b4420d8aea0832000c14f00010e1e1d883a286cb0f3c2c6415f886a0e1a096c15f025902ee05d83c486bf171c567435981f22c321aac46908bd0d362b885188697279425689f0816f02dc728434786b20d2c1aa834d068e2d3a1acc6eb06ca0d7c1ac8b5486cb35c41b28b4c8dd71bac6b9423d847a071a640ce210a09318e17e845919a1103e233840f1bf1133625684cc987f03a46384bcf81d22f3a564ce191591200e06e810e887f10442e084591bd2200c37386e50d0e1a440f580f5087d1d162ac81de898b023426245e599661794653415d82ba1d125e7c2b704a62f3a177c57905dd1b463688ae695ff094c57f4c298b72397a3c2c7850bb5254608a89508f3f16e43cf4c1b81d211245e247b381ba1eca56ac5b515a913ae27585cc97e70ac42bd86568dd71bac6bd4a678aaa306251cc56f15d1182e6578c5d01f62d221eec3dd08191476277851c8293052c0a4860a8c870ac40398643042927762db85b913bd16ee2bb8a67060911a6234845508c227622a9c5bb0aa627742298a3897df14fc4744bd98466093c0468e5697470a545d14bc181d231325d1c2690b5617aa08ec39d023a159a5c9c2b711a52e2612986e08d6f1b5c35b85cc808f011c022810c96ef110c180423f8a4608fa188c3110a212da615882af11a52d6e0298dbe865316e41944b578efe318a016c0ad005a30fc7174b4b85d60cea596c0b701052c867058304875b12541d683ca8c5b079c31647af85fa1eba58fce69034e143a58ac26b18aa096c0774b13834e13de27b8e8d04d92c46511858112210f1e2558ebd0905070e1e381c29607009400881ac95a700e402f4a61855e2db2177c3f70b1d076e17783aa83b307646858cd7039a2da20ecc1d9165a076c660481d97ba143240bc2fd01a1202627985571b211fe62f081090c521bba3dfc1a51cfd1e7e06e8e5e8f3b24641fb88ee826f04dc3ce846108ce28e21f0c07107c23aba3cec13714da04dc22d8a408efb31545fb80f716811d5e53084ad14f91d1e0ab8cbe81ff320407f8bc1020a2bba07fc0ff01f22b4a3a2cdc909891bae1a5835d16ad10a61ce87b909090f961f282ec820f041c214463184b63a0a109c2b10b0201cc109462d8ade33f2312c41717dd0c8e15b825301d211545c942a183ce094c15b82ad05410c0620882fd084d04ce0d2826c82330f440aa861880ef306c0998b7c800b0f4405683b308fe0464318862d0cbe184c1d0800500ed070e1918300831f063c0e1403b807636e211dc23b0a5918761e783450dd51026204849b081918560a58eb48b1b0d14383416582ca03ca1d1c3cd05ba0e8a06ac0d51b3908ae033822b0c390d2e1a58b5106a235da1a5c34506962d7229cc46108ce292a294c9a508b62702240c1dd03ae334a214cca9160a03fc61043d3952a116c52d41618556058415243c3965e345203ac07516062c420ecc1cf03aa2c7a010c62503b200841e1862503b2008458a41d98c4a07640ed81cf16410f0e0e98b128683171c6cd42ff87ee13420f5c411088e10a20f4c41301ba10a20e4c1e7019b01c4035806f00da01cc5d18b89073a04543cf40a785fe2dda00bc54f0dea005c6158792802f005c30a4023873a15cc3df8480802f005c04b8023068214d414a81de812b16dc40440938b5616bc294405581ee2fca00bc0170a6a306437a871703be0152010c1d503ba076c65b4017812e02540498017011201bc036853500421e8c2c682ab0e8a07243ab4021804207544138c2b052e011404b80950126005c044807100d601bc03687451d821c5c6758b9d191233a466c8c35014e00b41e982df03d607a4066402180420f0c29c458d80de) (q (ReplayFast.packedGroup 6 0x170c6fd46078d061b9c3728d990c7a19a430386a108c2372a350c461126d181e30382b71302117c251897e8cd319a424e84448cd31a0c3728d990c7a181c2e185f48c0f128c303463d930e24ec2de82b70be918ce2bb871e8c0f24dc0b28934829711340a5458388aa260a280c93f08aa24e227bc6b30d7e0d4a015c1a5033e00aa269c5770ade27fa267c4cf09a60ecc1d88ba889a7350c1dc8baa899f2eb46aa83b51a8906062b283bf1ac5039e073898a8173049c5818e7e810702e40414007800e0602130c00704c1130e0038b12897f001c58f43e1800e0f8225cc00709ed12a60038668840f001c103448b800e39a2131c00704c510ae00386328407001c101441b800e323a20cc0071b0110560038d288787001c67d43a5800e2f5a197c0070c790cb60038e52841b001c6d940a5800e0292015c007005507a60038418835b3814360414b89522b22028c9d700a2052c4fd417d8d761a3438341658a860bf40a2859b0b3a1c9c2c140d185fa2b3c2cd859d0e4e03420a5c3f71aed051622f8ac081ab035462041098d5e167c28040e78a86261a071c6050aee1ae42c840df8a8624fa06ac20d0d7901464f187f31401013e50e89f0809b1b741774043887601e2006c0d501d9001e0068295000e013402187ac809b00345c38043001a1da43a287eb00a20134645804f01372e8459140438136037c021800d095a038a027c051009e205206fc00d08e21c9204dc09b0e4a1384073409d855e1e7a04dc00d01c6202c021409989de0cb2045c5eb00ff16ac135401b834e1f9a006c00d163200340038c2b0eb6006c3d5846108361b9c343807f0086022c24e8720811707ac3d6407f801a006c3d58461000e30ac3ad84c908f6001c03f87ac8037001c0068c2b0eb6126402186cd0dde1ab4233801b0f4e128c39088051bf1006e2a786cd0dda1814177400d8036003203fc04f01d2315c03f8144801b022c615800d0086027404c8051009e01343c080e901361fec25f84a915f2316461d81d1188e0b3c587409b8086113c24984970fba11d435087368117006c3f740538ae62ee200dcc2b001a010c02984671cfa2b6c37782b50d5a133c6fc816b0116125c00d8b0f091610f2045c16b013a02642618b0e80a7014c0068099011605ec24b880e80a700340218467101e037c2498474803b2c145a284cb1681006e39b87190f961c7200cc1b90a7e05f2006cc2b0032003424e8718801b0064006801b0f02014c3bb81a70039014e00d80190f02153c248849909361db43b1875f0826118406e82fd0c0d0076375849109321dec3b687630b7e177a00dc28f1bea09bc0cb800d00321e040d3877709321d8c40f84610eaa0abc711400d801a006400d87710f021cec3bb849b048e15ec2da819b0c861d7a00dc051009a026c045824f001a008429a80190dd61dc43c0873b0ef615ec15885bf0195003604d808b049e0064006801b035a124424c801d051e1e0439d876d0ec615ec158846108261e7a00ec05300a201341e182d70a0e1384271839280330064269801d0212126452a87ee8213006404580df02ee12f206fc04f009a2b7a03fc04f009a01fa00ec109009e013407480df08aa112424c87dc8033042400c801d09721fba0a2c04f009a105457b401d809e013400e845501d2037e57b841500ff0b3c56f401d99061b9c343849914aa01fa00cc109088211ac00c841b0dce1a1c00e807f8fa6127439481e909221f8a00ec44108361b9c343846b01d2153c06f8389070a127404e808b009e0074006849109360e94215807f02c9037e0298051009e013461e80df03a231241678c2d065e1f9200cc1090fde03a423587dd00a2013c0a28019093a1cdc06e8bbc828b11ac3ee804f009a127439b80dd158d006623587dd009e074400c8bbf093a037439b401988d60b3c3ee80990116013c00c800d093a1cdc5dd849b01ba01fc5b541098136022c028804f009a1c940a581090fde03a461a8aef03a207340ea8c43185e316c127821907120e1424d8b7d18aa313c1dc87cc821311ac220834300a2013c026841b021205140748c3503aa2bba0a5c4db01cd0516220841b0dce1a1c23583430136022c028804f009a04240748c3515de316c0e881cd07120e146218c2f093a3154627824f0432126c5be83b90855042637786290dce1a1c2648053009e1f4c3e088af0212051462882730f8504260728c5902960422457c04f009a037410581770e510516264814517f51f0e5cd88af059a2de23e0c05300a2013c0268c3519d22c8c67880e501ee05161eb81448e4b013c02680fe8e0f112464b46a1809e03a406e8bc48973127439b804f09321f7406e8c1a88571f043e181eb0e491056028804f18723112197c04f009a03d40808afa828b2dbc25c86a10cda1c1c1978415085502060408144959f15f46314a5588c211543e948af80a601440278d3718bd224e2b88b8e8eff075c594464d855a0abc41f452f8b5e16ac2d8852f0c9a024a3bec2ad055e20b2364c0a3058d191645782b11081179e2ad846f0bcd00f601e858e8c2b169c73b41eb81ba07aa263c3b30d8513167458730884332b462d80fb168d107e44984b1111110766138b2515351036248849908410836322820c877f151c1df43df877200cc1a282db0c3a349c18140b5899602d21e6c4c709cd) (ReplayFast.packedGroup 6 0x14c60b58dc9018a14c23f3ca8d114226fc53585b70e921a3e2498a7e8a630fe455a8530830b0a543cf862b0aaa207c2618185093e30da0c2c7bf0ff605ac0c2868f00ae2a823cfc62b08e51ac60d3826e8d1f1b7c6cc853112e62a443f389be821315dc2dc82b103362fcc084879e821f0fe40b6805701ba1344358810e8c570a543f9808a82171a3c315805702151fce14a87f300fd1fee16b8bd905a51fce14a8c2b0eaa138416b80fd041501fe03f85e88fdf03f40c282d68d6f0fd402b836a8ce31adc177436b85ee03741b58671085d1fae47688fb120e359c46f47e7856e3aca27fc6b50d0e13fc2cf842c8353069c13681a90b5e38a20d4c1a70f8a09b420a85af035110660d387c5171609a4185831708310c361368bdf061a10621d2c6b9041a0e923f2c7c5034e18c474185af04b21f8e197850e8fbb046c4cf47d3834e0c4c09947af9c02062c72e47ad8f5a22923c7c9c3028a265a368cc7701e201740ac8c1116c6040465a408181e23a6c0468159010112fe2ba8da282671e3c25f850f0b5e04ca090c01f024101ee2ec807a81a3116406841518b8a05421eac56f07a90e9635c83a48c2b156c30a46b989ea1ae216cc5b505b115ce2bb8e3a876715f43d7411d8ae604720a8c5470da100b61d9802c800b054400243d58a820f52261c7c5098512fe3e284be8133172c04c47cd8aee15bc4bb47c3856223ea001c7c3055e000a3e1c857055a20c23dfc7bf05620ab443147c1855e20a23dfc8d1055e20f22d2c4ed0822169444947b788c211544cd47b588aa21623d9ca3f0c4a291a3d6c54f10f2051444147ab909e223c1af889885f30bec17c894101d2281a3d3c40515b91e962d785ab0b620bc471685328f0303dc63b477b8922126c5104777856e2bfa3b6c6d50e12360c2c8476981d228fa3b1c71f0196119c658475f9b7635f23aec75d10be0ac4466475d855a0abc41c475b91ee0ac443f41b788ce06da3acc1a30e311d5e22a8a068eab03c4173815905a51d2620b84b112a11cee24f84388e6f06ac40443c38a5e0cdc20c4399855e1af2193c5c10b862572021ccab194e2e446508ca300863082144cb270511098e1cc839b066e0c9a090c0270022098c1e181ef02420292399c12107851ca63ab84ab15c51c9e393883b055e233a393c2b1055a2182392c97108b2254a18ac12315990c2618a830908311c4e20c826a8abb16f424687130e4a157415682b710511c962f78a610562267428188c68e43118443e471d88aa269a38cc25904d90d5e19d80a303810d3e1a78b4106ae352a375c56f0af6237a161c09f058631b236ec4330d87126423c46b9861a1422350c42b19f119de2798b7b0cdf0b8463f466983ce344a32cc56f0af6247a321c5351039143604780a308150e561ca850c87bb3a741ee4017802e14d4197848b0a1118ce4cd844d133d187617483ca8c2711542308a3a8c0f28ac54b421383ca084a003c007091d0a2660e8a7a84ff09fc14446038932124c1c14583965638da1cac3b7072909fe12a827f04d5157642c84b110b5134e12e82bf15e62e5a21fc4ad087d12062c0864288a310443cf428d84ba0a9c317828c837b06f45404087895a1134389407b877e1a0c03d80870b7a037c1d884b711bd0ec63728d990dce38141a984510be90e1e5b18ba50902376c699407b810e1a0c376807b070e038c438849b13f2103c25689ec870f037c04386830dda18142bb84d300f61bbc35686e51b321b9c70286b503fa0a5c1d8887113aa095c1c3849913f2119c295c16d05fd0ec62bb85bd171a301c62083530bea1cc4578858f07a205fc15d80b307621e9411243878dce1ad44f08c01190101ee03d86830dce021c2da86e280f7128436e8445010e1a0c37386dd0a56144c2b2812f03fa037c14b847b04ae1efc32c805f0cde184c33b8b63070e0ebc03d86c317690e1e18f84051af2362430e8d7f16fe361444983868a5715740c1847b1b1d134e14b87590eba2bc471a8ad70b1e08a40598c84810f0efc341893b010e1b9c269852b17a6277a043c6831276021c4ef852b8dca36646ba849313d212c44f940878bde037c04388dd056221bc366811a810f037c34186e51b321bb430286e71c0a24ec2de808710de27fc2fa82b51cba07941d1859f06d311843d9408783fa17bc3db87b50b7a0a5c097865908c217d46ba8ae90b1e0aec15c80b307a2021a151c2af056e0da4255811505461c22280c15b1c0605ea1a5c2ad0e65039e1a584ab0962279a06fc52b01be262c49f8253056e039c24989f681cf27bc07484b10c05037e1df80df01ce160c35c866881bf160c49d80df0a0218ca2c1c6a10c0e039c157886f0a861f6a073c5830d42039c29586830dde1ab44298499130a37e425689828d4312842954669864627a2303c52b094219a2295c9dd0a56280449f898b13c60adc2e489ef140a10442fa84ed17121c22295c3bf06aa181c29586330dd5181e29589871302039c23089250b922f42295c6070a56262c15788728a57181c29586070cd21a84157886908c218f2350c98710a61a8415885e111821bb407189888c0f181c4c583bf055a238449f82b7127e17245008a050bea038c3864607877e181a375c63d12751b762f786cd82ee2faa35ec1150e911ae62bb8ad48d4311844c04669924a0abc421463d856e))))) (q (q (q (ReplayFast.packedGroup 6 0xb446e480c7093e0312000c295021e236c1688dc902ba030c063817b0c36124c6b4849f000212c4234410f852a043c0ef87ef103e30ac14a87550a0205a46e6860a821f0a5408788db05a2372406180c7067e05ec030834f013e093c2618561168e35741a88d50821f0a5440f829502161d540b482ed067e140416b87fb049a130c030856106d5042e14a877104aa174c1628eb904fd031600083f507f2284a04cc5af05e1022e045844103c60d52045c08b013211dc06289ef10e6278c06e810b051e059c49f80e91789042e4f1887301ba11dc5fc40c58116026423b810f051e042c0b380c51122015c2a883290936286a062c0c501d211aa0b3c0f102ce023405081730812139a062c49b0189042e23b8a410216015c23580f100ba186c5b2446b98f2378c74e806085f7060c2b182f98aa2363a087c08b013211dc6b28e9d00c2015c5a1410b948203a44ab40c58aa2214435b894a813b2e146338c6b07be31c204cc295185602640ef85e9030616ac6b5826915a616145a481d519e9026604c829518561d5429a810b0ba215542f587ef018a02744f4886b09da03744fe849b139d027614a881f052a30ac3aa8099021615542e885eb0fde0314208856f021e210c04e8924821f0a5461587550132042c2aa85d10bd61fbc06285350ade173c3b6854908d5031629a856f126e277c4ec80c50b9e2bbc62e876d0a461ad461a81cd1881042e14a8c2b030635942b086b1021d031649b80e913b1026614a807f052a207c14a8c2b018a02642e885550bd616e429a856f0eaa0be4085876d0d6a2a7c4d4895d1a46222a085c5c91406042c42442f98fde15bc20882fb01d21514497809d109902660628535052a30ac3aa81830ac21d6435881c5103e1fec0fc817900c2126c04c85e50c4d026662e80e9013221043348828818b0a546158755018a17442aa85eb0fde126c17c410f84d6095c08742f9863e0bec3b082f90fc1043e27087fa818b14d42b080c50d62207c087894d133628f415b8806821f03a4087462790921adc4a145e580ae179459181b91119179602b8329164606e450b4099958a1a2c36280990d6e251a2a9c6a50d0915263438ac48217037408542fb80ae2bba087c953125222cc04c81ad0c59042e17d8b830f7503160c18c5c8117154c045828f052a152408780c51226042c1fc856f095a36da2a4c55313de21cc4f189fb127e05b456280dd1785042e4518549158a0374085410f910a29440b68a511482255c1fc89d2818b29b408788908117022c06289ef10e6278c4fd834581ba145a062c08b068a0b4c23985531b9205740628d611ab2364c24a89cc868b154c23983450c4e32a21a2c2b50aa611cc6b283dd1b9a0f9c6ac8d4d07f20d1452885e50b8e17d438486870e0d189e6e48dcd1ac9022e239808a8bcb29b40b688908a9303a44ba453183ce23f2235c84310d621a442989dd10de172420884ed17121db2176c0c7018a0b5a0b4c0a31c19055e0b486c905d90436086815714f211ac224844f083a296a235c5310932055c23586271856152453c453182ae29e44568a5b158a1a1c3548c53152a1794147853112f917960ab8a7908d630ac2a4c755162e25f2235c44102ae22b42a4828f12fa1794235862782ae22b454a8a79051e25f42e784ad0d4e37e22f2c5e514f11526615815714f222b44be875501d2189c2358a9502da12b42a4462794f222b42f2ca5b08ea14c63bc84b109222a2a0abc29502ae1346220808a82af0a543a281570843060c6b24157852a1d140c1846f18561d54238842102ae213c447888301d21044256869482af0a543a2847108de30ac3aa81830842055c2ad807e88f7354c67a85151ad510865358ae512e5055e2688c2b052a189c29888db05a2030c0bd8157087a11ec06e85e50842208415b89ac8a6313446158295056a14c474980dd0bc914c606e85308c4f15dc21c87cd092a29c459387788bcb10842f2882114e1179629b88068a6318d453a44d1949e28fc52b8a5302a312b40a8442192c224c4208842088f729d44e382af08a110861578c2886d70d3c210410d821a2cfc22081e3852a022a086c01d115a0bdc0f1828f12fa28141b58a5b021a107624c8a94821b015c1fc816d09a21aac313810d01d229e21b5c057065228d4087849b15290ca61fa836a83c70bdc29881e31ac50bde2a88a0483c70bdc24c81e285ef14c450288ad152a0fe40b68329003610746ae81851959078e2988a0514b611ec2dc85e50d620bdc630881f124625f43df8771032e196c02b8551048e18ec0f145e5915a296c06e841d17f914c629885e5093214c44568a5b01ba2fe22f2ca05115a2a541fc816d1ab20614654453188ee14c424c83288a63130c2b24329952a28141fc88ad02da13443548c6112460ac46d1853115590bde4568a5b01ba16e43588c61103e1efc4e583290d7a0bdc3bd45499842057462c401d852a007404541859b92031207ec507093e2b4c3d3401d852a00744f680fd03be30640c1875515ca24f207ec79f0a6a30ac438862b13f205b414a89ed0eaa24f407485491b92031462a83f7093e275200ecc2b052a01fc3cf81850e760a5440f81850c561e7c00e88a1137e0abc3f3401d8a6a0a543aa862b07f21fcc16b82d301fa395c0b480a9003a179407d8c548fe70fe46e480c50001) (ReplayFast.packedGroup 6 0x1cbc21940c7834e001c2b285d10bd610c47048007034e15942e885eb08da031c1e5849306da0e0c615881f03ea0b342678185001b003408641f58eaa082a0c2c93512fe06143a841c999ea14546a9418593a212c44e74125852a01fa075c29505ad02f66bc8d7706ce2d4205dc295178e17a205bcddb1d420b52053c0a7166a2c6c0e88cca814f33843bf8cbc813b14f4697407d80fa2ca2047c7bd0f521e1c3a1872303921ec203eccf706ba340200ecd3d18b209cc678400780fa001c639801d022e2b4c0758061051e0a5413687190a5e02fc23b80bb038a34cc66981cb1a0901f600e811715a637dc14a8bde803b001c00e8c7300fa2e8c3b8871901760e1c003801d00fa2e8c05d877118e6027417c810d011e02dc24d8c371cfe029a05bce7f0f7e1d8c2b28c37061a2f7a047c01d00fa2e8c2b2856309e6143c00387190ee231cc1368e7f0352096c60180ef016e2b7a03ec00718e6007405e807d000e14d40478565034e126c6158491021a30dc63985e10e3e1b9c37286870d221fac15887aa80fb001c639801d00fa02f6615808b015202ee2a782f681532d8c05d8c1081170a542f6407d800e007404785650ac61d640d581a70a0e30ac045809d04ce01f40c2831d068e009c175407d800e023c2b281a7003a31cc615810d0a6a141c0d5807d15be029c16180f0814f1efc38f407d986e2b7c07780f1004e023405080a900fa0eb204ec01d0651023e00e81e2811721c44f688df0dd624f450282b10b9e1f5200ec0070882007423b405d855e1d22003c007006e022c2ec835508ee045c569805f1bee03ac030828f04da39fc38c8011011e023405e80bf0182017412881fb024a029c10d81ff106620c4414882d0b82104422e80e90fda02720b3cd7916c60d241ae83db1b1103ce190840505c2033a05dc0f70da1001e0798007017636520a9c5af0a1502ee0798759011617641aa854f08ee001c5b181a702a630ac0b385bd0bb20d5423b854f0bb61b9c374868703ea02ec375848d08ae0fd20fac18b03ea08bc5d940bb8176033c1708c7b1b1d054e04585d906aa153c23b800716c630ac0b3808b01e630ac2de81a70bb20d542a78477000e2d8c2ed86e70dd21a1c0a986eb07ea1ebc68281d11471054e6bc8b6306920d746c484050d721bfa079c08b0bb211dc2a78355000e03cc5b1815302cf059c63b80f71821054e147834e81e7022c2ec83550a9e11dc0038b6301e61dc41368c1104b603bc3c0412d86ba1bfc6c440f381161764003835508ee153c0798c2b0082036c03d40f381161764003835508ee153c1a7828f00f6304406d8325004e0b8407780cf18ee06141ac40db96c635e41ae8d8901770f746c7403f8a9e358a003c0db1cfe022c2a785d906aa0d3c14785bd0bb61ba41b68477000e126c06d856309e61d642da803f186e02ec17984910aba195a05dc5d917bd00fe2878c03092202dc05d83cd0259001e1a7803f0596022c1b685d90ac6036c0038759068207d472e8dc908ee0d541fc858900ae2d9201fc0db1cfe022c2ec8355069e153c2f0828f007e0bcc1b6856301b6001c23b85b50636374c61b80ef02a603ca18dc36d0bb20be4186c31b061903ce37386870dd210bc0018656807f022c2ec80db17bd001e279850f05f21d6473f8c03007e0f240968e8f1ba6129404680f3024a001a06dc34f051e022c1b685d90ac613cc23b83550a9e16d41338507034e0d4424d8167186e12441b582cb09c605cc2de85db0dce1ba43438409087a036c2d98525068e195c210884310d6219c618886c88430ac446a81eb11ad10262a785d906aa176c37386870dd230dc23b83f5068e14845e58b6487eb16d432b877d0006214c0f5898286d70d4404585d908ee0d541a7828f02ce2b7a1a8c08b06da069c283834f04ce17642b1847706a237241a081851cb62dcc1b583f886a3022c1b681a70356141c1a78267051e17642b184f30eb211dc1aa835107ea102421e8e9b15bd10262ec83550ac611dc1fc83470a4a0bac2d980d715bd0fe62ec83550a9e178437385b50dd619cc3be84b711810fd604585d906aa0ad4246436b868e14945a54351851e022c2ec847706aa02a40788ade8683023c1a0434f8116176423b8329865203fa1a0c09f02f50cfe202874b07490ca66fa8754863b37240c2833b068d0bae29282eb1b8a2d2a17dc4c518810be614786f50e2d0036045800109320032178c24712210bb6187831d0a0e043a162ca7309622a1a006c00d04ff11942298a6c821f0a3c20a8e7f0e2d003623c810b001a09fc06782f9021e31ea13fc3dd05f1003623c82fb0aca13cc24f84051b2609fc5ae8e9d0c36147c0bd800d09b109fe2028d931b15045e569826e821f0b8408b410b95a637dc13685b1086503f606780c7893e1012000c29509a20a5424c8001018e17ac2e88420818f12640638295103e3a7430d817b11b60b5c6158e56818f126414a80c711b6057424980e71ad1031e14a80c703be1fbc40f8c2b0eaa140430540c7852a060c2b78ab9018e21ac4f5853f06821db4609881f1305031e14a80c711b60b446e4815d01860cfc6b4817b1aa6056421d8c5c818f0a54085881f052a1d5462e80fd11b637240ae80c681fb055c0b480c79ad20cfc062c43b1aa5000614a8001174617b407e8db480030a54000810f11b6)) (q (ReplayFast.packedGroup 6 0x194a151c2a30f6a0ac422a88c685470a8c15888c906be231a151c85906be216a14eca73150e2a6c5ca8a2e84ff17043c2416782ce2e62139ca2f150e0e7454d420f848e083a125c4f7188108fe12b82ab02c202e211cc2ef11d508be34c8e050ce608bc69640a99c0a19cc2dc859714b602a42b4422f853a369a067c0cf0e3d006e20c85630035033e06780ca844f119c39041fb9376119c0fd42218b86094c3784189873a062210fc645055a1f0210bc1b9136905962a785db0dca1b9c2da81650b4a265a105c99b02ca263a0ffc557198907ee4dd892f10be264c641816d0dde1ab417f41f588ce1c720efc9a7055e22220eec7370aae0f0a0e2c3790a65054e2e18a610696054c41a410f8696043a0e1c963158a21420a5c14b12e507062a7897712aa25cc0688948835b2b1453841938a9e1e3c4d141898df606b45f74187939224cc43289af134a2fbc2a98ac4830b07142c28ccc829725ac427814b12c106064dd89a910be26cc0a5c16d029505d623384551111037e42280df125d03f607e8a87138a0454453416788ce115448041539b5220ca053c391072e0f64053412d86820b5208bc45514d5013602682fe821f232c5308836821715bc3eb410781d2299207fc5b901522aca07eca8f0d262a1a079c2e507f5039e2cd807a81bf259c4fa895c81b718cc2238459134d033e2df85c30e49031e4d089b30bbe217a060c543028a0da442a40bf85fa2c2c40b40bd938a25e457f8a72816f0c2421940ab8a86184a054ca5b0a62269204cc5b10131029e060840a813b088410e40978afe15f441788c31162239c15188e481271d4c0f387a2811f26bc0c98908811715e42bb8a2e80fb2a4c2568a7680f716dc5a94075952a12b453c405f92460ac4456405788c21d5a028c909123222fc2e784cc809f220415888f8808309bc0d28712807f19345b48864806f229c54389c5073225e2013c0ab0419002e74181a702a5001e20d82388003001c0008ad300be018401b8e7f002205d405f8b1505a9001e000849d0002001c2508472800f078c00084a3185600fc00080270942013c003804106aa12740798dd301de002a01fc001004e1284027800700820d5424e80f3080a374c14780ef00f9002e01f84050015001e000849d0002009c2508771009e34ac1aa8405000e0cf406783c1070d001e0008027000e12843b88d2b009e09b42d5852f0cee0b841ab404f809e009c2b2850704dd013e01382f90aca141c1868027000212841aa8dd3009e000414780ef093a125c03d404f80020a3c25080271ba603bc1aa85650a0e2b7c1678057014e08fc5b2402798560004251800100a201d440e81ab034e12841aa8027009e1274040807d8152153c005404f893a1012013c001009e0d2437f8027093a0cfa03acc2b00ea1d5407f40758002128c03a400b93de24fc0058c3e80eb01d400084a1093a1114028849717be069c0d5808100f70e0c0738b6118ea03dc607407580a2000403a849d094211142b183470a4e01f4292852117be069c1338b4b014602441278b6503a2027203ac001093a0004251840480a300042518001093a00042508355080a1594027805100f6153c1478d6280a31014028404f817a013c1ad835d16c5013e5ae83611b11002e4eb83f713f5001e25084a3063d00060038001052a002c361810a801b02dc1a081c08017000414a828f0016009412c80ef001a013c04781a3033e061c0c480df00f6238472e8b73048e0b245688074809f000414a800b0aca068c045402985622b52006c0070016023c0d1800d093e1bda006c001052a002c04781a3077e159401480070126003424c804e811f0004005808b8052004c087400d9af20d240968b628017001c000800b001a022c14a828f011e1264249804f01520e0c0738b6103ba07546988ddb1a05003604b854f0019025e00580070002022c14a828f011e126402780a8811f10c4003408b852a0bb42b2401583361202005c00b16e2000414a86dd000d002e00082f9052a001c249808f0116004400a81ab077e024c219849f081a1014027800b01b5024e0038001052a1b0a047c00105f20a5400385650356022e24c81e908f210ca000c117000e126400040718dea1e4a000c00104dd002e05e8b6306ba3622000c08b000e000404980710ac607d4020833d0016127c18784050e26033c24986f5011d002e027800a8127001c04584d7009e01c4063804101fa141c187831901261c4c04b84930dea0cec067808e81fb135c0c0404f83f6013a063c007011607d2038c07104dd022e23c80018bb2001c000810c80e3001c24c8071034e001c2b080c70116041c0e1833d01fa013c0c18d8e820f022c0e1849301b607ec0b340db809e039c1c18d8c818f01fc23c4071800e12640638007034a01c438982e301b6001c249849f0752372416b40db8496067c5f08c2b092609ac24f8ddb0f4a0eaa063c0c7020e001c24c81a5033e069c06d84d70aca30ac40f826b032214bc10f806b16b5024e11383dd0125041e0038499018e067c00381f501b711e407582d1068237240ad832d043e207c11c40c7833e069c003821704960934063849901b630ac13581c10b5616bc337852e8127024c13540db800e077c23c83bf1c12124c24f840518561d5408384cf059a12f472e818501b607ee663827e83eb) (q (ReplayFast.packedGroup 6 0x163c1e885bd0dca36642fa8155191a08a405986e71c0a15b460385b70ae6197c609873f0c45059634186e70d6a051462084ed096e000407384fb12361b946cc86ed0c0a38142de85b702ca304c2598b8d191a0ec41d1858f096a02cc39f817f0449059601784c9068613ec48d83af0b7a301c34186ed0c0a1b9c7028b8d191a163c2b980b307a2198436d414581ce12dc27d802f12361a0c373868715aa051424f814a828b2b1448340e78d0616f407384b7076220f2073c5bd01ce051440687db109d05163ed882881cf218c584882a805f152c006819701ce17bc01781450b7a36942768a27010e2862073c00d032e15dc073402f8a9600340cb81450b7a1a0c01786ef09da1ab40b281c503ae02dc29541d78d061b943488973016e29ac1af868e838b1a0c376860505de22820c9c4ad110d059600681970afa1a0c37386b50a0a0bf437786ad028a16f401784ed149e28fc22681f8828b152c24c8145001a065c2bb85bd1b4a167c2768a0f06d221e20a2c54b028a170c2be800d032e00bc2ee84ed0dce1ad428282fd01ce126444182af1346095c24887b282971f0c4414145801a065c2be85bd0d0600bc37384ed0d6a141424c82fd12a904ce12b8dd082530bf42164015848e005208bc6150bcd03462bc828a817315bc5f5408981121a8205ac0b90251011e2248450807b097c1304037848e1202006c0470a9600043b88047006e03fc2ec86830dce1bb435a8e050c0a10e400684a11cfe07ac05a830518820bcc01e813708ea0d4c64681e50486075c2c7821b07da01645b2839b0a420e4a01ec6830dce1ad418284ed08721b946cc86ed0c0a1b1470285bd15aa0d4c2fa803d0532249c2e68994816b011c00681eb1cfe12843b885bd01fe17640e0813703260adc1108769028a015e513843f1431003607f80470d061bb40008343006e015c73f80b501c603fc21c80570d061b9434886ed0c0a1b9c01b85b502662b5400680d0818f168c4df40b788ce045a006c0010ee209b413785b10b5616bc12c82f9016e11042498c03001a0bd40a5824313ca031c15788a0829708740108be50389034602b87710d061bb4362849302962b5c2758728816f02dc13640b588721a0c37786290dca366437686050dce381435a85bd15aa03442768305188217d46468b8d06a600f40eb822905321cc42c7858d131a21543c480b51005034634186e70b6a04cc0b282270b4626fc06889a282cb16f40c98a610f5905263128a6a80af39fc24c80ff08721a0c3728d990dda18143738e050d6a16f424880cb029213b418285f5171a0d4c01e829900ae26740b2820a8293321c3d685a30325031e4d881df06be24b2023c54f0ee21a0c37786ad01fe011c0a48a25018e12840ee40c781fe28944a286830dca366450680c703f6264c28e8a1483f7125c68e8a1e8293011c0a484a103f5052602386830dde1ab43728d990dda181401b81fd01fe07ec0978e7f0a7210e456a814905de18f44b741498b7a26ec3cb87950bfe279471c82ff048a09240a4862083f739fc34186e51b3203fc2bc81fb180a213444e851d111507ee07f81fa808f011c06381eb81fe05dc21c8bea818f03fc34186e70b6a21dc73f89930872304a023c4990af21b342bc80ff1cfe011c42687db10bd011e60289a1018e037434186e70d0e081426486ef0c521b946cc86ed0c0a381423e861317d632345cf8dfd02d6163c7328245049205543fc804707de1a8c0f58760840b294c0d688a4818f16f406340e781ce032a0c0c2fd1486051201bc7710a9e060403884a1006d07e6256860083bb21dc06f8a148387091c4f2418788ae0cca0c0c4b70302070c0c388b111c60c8c73f88c2838722cc47883231cfe23120c3c5bd199205120c0c0ff1172240c1918e7f1199054e17e8504806f176473f8036826721e4609899681a73a245cb8ebf01a5043e2b78c8c81a7034c141410d87aa1c9a084c5571ab5041e3f2800081ff041c09981070f8a03fa083cbdd0a1e1dc403880ff80020c5c07ec30b082902f675f827c815730dc3e3409799760b24152408f8956103a01bc097015603f4136803f05b2247437c868d01fe094401f82d9123a1be434685f10c12244c01b810703860adc13b80bd1c82124409b8301011d03fe43289a5158a26ba07ec0ab012e126448e803f01fe16dc24980fc81ff1be435680ff092600da07fc865135e270406fc44f18a502ae04b84b9122600fc13682590002077464c810d03f2060c07f81870cb61b1c05580c1856e1c12055c8bf0c5a25ea04bc109012e1e3406f854b0d061bb430286e70c821ad43c680ab018231943db819b086e091c15684250b2a08541dc8756818302ac3c685bd0f8e000c38d842301820abc156827481bf1d7430987c6812f09b408480010b62126418485bd0866124c220809701be087c3ae8de90dca1a441518de90dca1a443738153021d037e0658b6d0a9606da04bc493012e06dc2de80971bd2060414486e715b61f2c34c80df1bb9042613685af04b609643f18000820f29043bb8956815716f43c680ab00061d742a18775040a1b9c27f82fd00ae21d408488e281572b5405587c6806f00dc453889b10a222442db82b7166500de48980370b6e1b7c323810712c61d244b6410784a60adc35e810704ed00de01b8979150e0b142cc82b7022a) (ReplayFast.packedGroup 6 0x1ba4080885d0942020423a854f18ed04061588100828705044e0892d01fe065c08388cb0a8206e41238e16828301f44de8295052224b40c2809a826b14ec6464131877636a2097c18b1c020872082c8ad11360e7443d4103854a0aa41328bba8203160432b4025804a0c5207ccae718fa10d2076c2af0cb502c622784ad14b900262b78008813706e4002405b96920744692403980720a444a7805b1baa00e414a8061830a001202dc07d007300e4525812314a100e601c810711e9016614985d300021dc412a807d03f6060201cc05914a200e42bd873480b300e402c8c190a6a0a4c52782011496299c0c18ab9038900e60fe803880b3253c03e8295149a060c6ea81850a7e2ac40e2403985620ab43ee887c806b0dc419e403389360032016c56f0af6245a00fc14f0455004652d80dd1159003e2898182800b00cc0028ced046e001467680b11936003c26e8cf119de016c673823d071a0ddc6798ce902be19ac3328dbb17da00d465c400f97da33bc0028ced00b6339c0588c9b041603e42128c3502b236f425084a3092e0504644800f19d61434254400f801e2e741da8a0908fe0e0c678400f8162326c0a1800519da02c464d820b00b22c8c007817b09ca07aa007c05900222c8a002c005001e0164591400f801e02c464d820b002205ec27081ea802302c464d8159174230d2007c0050162050c64d4005800a30d40078cef01f22fb2007c00f19ce026c002c039173a02c464d820b02b203b43178bed003e0324644813500222c8c082802d19de040423c84db19e20014675806119e904060ac812f01e100460588c9b02b203b40088100805b040c67480b119362fb45ce862f191204d401c815901da007c078800f19ce082c0828cef070a33cc2a7802d19d601840e4852d002a04be1668148805b14fc01641038162326c5f68b9d0c5e322409a815901da03240078ce7025e0dbc1b9810319dd04be3818be119e200146754103820a2c8a030c23507c636aa01cc20b001e339c01d8b23007233cc000838503d500e6105800f19ce00ec597400f8416003c1a1835d00c22c8a007c00f00672c8c5f680b1193603dc61a81591bea03c2007cb9d0202003c008803919722fb40988cf309fa08f42f983b9006602c464d8103029a04bc674866706f60c1c2128cee825f0ee405680b119361844340870107fe04bc09a84c90e8e32220a6c3b9006602c464d832b05b60f7c18181c90cc6080c31c8cf106ca10ec38a8c348263082c030838f06fa33bc0a68ce882070f4467a820319e102c605882248203082c6dc40b18c5e0404591820b17da040c6778e3f053e339c6448bed0262389c678823d06860e2c1bd8ced042a02c4265821f00b22e7211ec20b00c1089661a80f517d9087e1dc86170e01082e74e8cf4813730d414f809a83d733bc0828bec820304045f6417f95ea000206ac2470336151c06a41239856015a060c2b7041501f614a874500010086121821c802b030454c807d139200545fa8122802b30ac11e80c1153201f44e480150a8e157c40f82c902fe088c02c802082ff30ac15a80c1153225ec2e4819716022a72091c54700fa272472e8a9d03ca092a060c07d1392095c7418014810705b40f5407d802a041c6158a99153a15c44bd8be70abe060c2e482b70bea35bc580870d047a18142748d0a802b05fc549812314660fdc490807d115601cc0608001048e05b400a8a990626087c1128e2b010638cc551421f848e15ec15880371d22065c32140158b6e0052091c49f018301f4455817f152624841588c2b12f6208c52c85b90b9215ec32d8da30c0a1c241438a33051603046ba85f5043e272425582b50a6a2a2421e812307490a2e54c8b5f15390a1e123857b07ee164a060c5c9018105fe53b8921153a15d403e88ab0562011c24c8a5880fb12744908c2b12f62a7408d89c9056e0a8432a871100fa05fa06fc44f01bd0a162e38c68818b35a40628c5c85072bd41d3427f895a2cc41e2427d95ce28ca069c2bf051e034a13bc57b08c507ae22d81ea84eb097405e828c84db153c56142618ade1fda12fcb3919ca075469f4259856e036e06d852884a32e4c45f41f7823607da114c1ff0001089e276811c844b2aac5968aa484430bf42a385ba843f0ac40e2421b888612b420883c50d2a1c2438786870d5a112c40941458b52051210acce907ae33c2105c54f1c69024e0498826840b383c1ca41f384e607ca0c9c4ab032507ee2ad8c1883d73a1c6f58b6e83bf304c36a41dd89de3b220ebcde116dd07062bd853f038107162bd81c19cda118a069c0d30baa134a0c0cb031b861b6475c8287013e03b20bfcba70bed05266488d08828b16b42d8828481cf2c842fa40df882e0f1a02bc54b005e127401784a10bb204dc06f800d032e178437386b518821a1c27d843903822bf42cf80570ed228fc52784ad04fd015e0c0805681bf128c01740c7938e0ab448f408f8aca157c19c8392805f152c34186ed01ce038c34186ef0d5a00bc0a2849b018e095c24a8149011e037a0a4c14914fd037e06f8a6282cb07bc05240c7805e051424d86830dce031c34186e70b461a0c37786ad01be26b20a2c02f093e126c4508883087e223a073c6830dca366437385bd0b6e13ec48d80e7096e05140b283b102fe304c60688ca82ff2e3434186ed0c0a)))) (q (q (ReplayFast.packedGroup 6 0x86010802f001615dc5434021805e00841788059005e002c54385b70a8e196c0718a8a804300bc0058a8700b2151c0af87c88017030426180c1034e00bc02c800b000207fc18885350ab6292400a8a8b0b72018c2b781dd0daa0794010859080170004069800b0175034e2b78579144102ee06081a7005e29242ad80ba8017030401780590016156c44d804714c903060178059000203043ff89111136005c1238a490b72070400a8af50e6e288c240819701fa0422060c0010ab60492017c0d31856041c07b802f136603044b340f78202016407b8159150903de08380d380b2327439a40b392d6047c45a405980b2041407b8a870a9e1a0c3728d990dda18143738e050d0e17bc0598a8501a6259c2de87f5021e17d42c78b9f048a092415a82bb07a201ac72e865f03ca0e8c731859f037600a4144842709322912082c0b31cfe041407b8a8b0166034c4b685c904ae065c08ec5470233310435780de820b02cc080c0d3005d03de74980b381660abc07b89b90522012403e8217125503de05982af00b206f44d940b380b2225405981bd113502ce148804900fa212c0dc889680b3016408380b3106a0abc46440b3855a0ac442d405980b202cc44c40f583720122059c10700b20ac4487405980b208a402c80f504ae17bc0598015185603cc4b640b384ae02ca079c53f00c9016607a82570bde03dc0798059106a019e123806680b30ac44888059009206e445a40f781ee0ac403e891081ef01f444d40f584ae17bc00085bd020e153c2ee86e70dca1a1c7028d99193e03cc3cc80f5023e20d207ac2b111e62b1447f40f3921a0ac444b40ef921e0f5448640e5802e0002070c5c7056e379206fc6cb0e162f341a940d7854a02240b240cd857e04ba053cb7f014d0326255808081670a540bd406d8166078c3f48001052a11c4148875514d2257c02481b5036203340648197039a02ec2ad838906f20e3c1c28a6f16822cf45778b3b033a0fc41fe82db01ca038403640cd81660a5429a807e819302cc14a80c9103e26aa064c0b300020a444af85c903c611bc51e8295056e29d4395890508322c0453740b394ea00540598a6f020e047c48240b38246005201ec0b307a200f2057c4ef0239015e02b8166815b015c08c407380ae1a8a036c0570bf901ae02b86228097015c30c403d80ae188200fc0c9019a13cc07f8557029a2a046a881bf0052358c1028557076e2d1c1bf8d5d003e355c1f18282803f02bc1e7855700960d0c289833105be19ac33686750c1e01ac12e803d03220a040368d111a7e007c64a406b8626155c27985d51a3e035c19780f300d611f45d783a1098e01cc05640d781ae316c07b8bfc819b155c27980291ac60dbc28440c98aae35aa05ec4ad0b8e037c6f68ad8812716140ba40698bc60632030c4ab0962256a024c29500fa0182018c50b0fc6158a013c03907ee282200bc7d30942005c24986f5093e1d4c39c87ff0fa2024c0664017862612e40d581a30f3200542e287d3094207a424f80850932124c4e6838309f60d0c64c801704ce009c14780c90bae16142d981db0306361c0188c15176e1cf409d8104802f12843e9881f007e12642498383139a2adc0d181ab1bea127c64c879904d6196c36f801500c2096c3028d99036e050c00b80bd04f9009e1898499092630ac30184330972273407781ab041a009c080848b0c6e175c37e8be28063015c5538aa9155e2aec55e8031009206cc16e83b50bf5019e29f83f280cb23a436086c51c0a1c3464f40638ade19ca02bc06500ae1dd42de806480af30ac373806700ca015c40c810700c5019e7028e6480c71b9c702806900ce398c03280570dce190440c874f0af603fc0cb806300ce083a032c0f50c5601a4033882502621f7c03286cf1cc504c624c80f480cb03d403280690d3e121c24887fc81eb07140e180f50fe2070c0e280f50ffa01a40988c2b0f0503d60f1844100020a5403e8291030a11bc09f81c90b9603d404d876e81eb12b40328069082e04c41e388d90eca03d473741c590220a5403e8291030a074409f41c3838a070a0e8c09b0ee5072604d876a838b078c000829500fa0a442378185027e026c3b9876504361daa0e1c811092a01a403180670f9e0ef433d86bf1cc620920decc2b005d04b6160812c836f17141288dac8327106c153418b86ea18720bac18b046208720b3c049045904a615b8018816f1c14339878a80670bf434d81288053153c2ec8033032602dc0de81b70942041c0ba81670aea00a2099c1330019064e0c980b7816e06f624c8032832713b42b8805704aa2b2a019cc870326184c27685710bb204dc13681970065064e643811f020e33220c0c54f0b6a17843738181083e064c158871f0aea160a0c9cc0b121506060c984ad095619e425f8a6282f7069c13440b182da02c20afc5b70dc505662b78734829f0adc40d408381ba020a056c0ad1d4d053627c81bc80e31f1403841498a7e19c205ec5790385023613d80bc81130234044414587ee3a420a1ccdb12e9014e277805282831ee45ca4135892600e2080c30b0f2102060a089c10102048c4dd4081810205044e0854f04aa0a3c08388cb0af603fc0cb82471c2e04d40d789bd028a347a040c141138203fc0008143137a269c57a89910aae24b40d58107119616d40fa8d9701d2) (q (ReplayFast.packedGroup 6 0x3600188ad152a00260588a78800730ac0048107001a1284006849f003e16f4001854f186e009c0654003801a124c004800d000203fc18980030a9e02f40d1807104ae07a4219826b0882025c09681811cb6061a00fc009001a1e64000400d8012041c004800d1856000c2a7801f0b7a17743738687000203fc01481a300e200b401e811b02960114179832f0e5a0094005404581fe046c57a8085034600a42ab854f0bb2095c08d881f08ea025c0538d79176a30446998d85076a04ec123882e807b00b4004800d0006007c2ec85bd000200a42ab854f0bba1b9c34387bf0f220bcc24b847500160e0c6c6872d146d00b6004800d000200a457a80aa803f00042a786830dca36642de8003003e00240068c2b01fe047c2fa8b9f056a02cc66f80250aae1ebc72e820d1cb60cdc11d401f801a000c004854f0d06047c3768605003e0204177817f1185007e2a786830dca36643768605023e000c0068c2b00121f6c45b8001078a0bbc57a88e2801b30ac001854f003e00b400686590d06033c37280c71b32047c467814f117500b600f8c2b0012041c0a383d5117a37cc468401f8012041c00f80030012153c2da811b0d061b9c01e802d0bde013c02b8147008a245a02bc8a91b46247a027c3d5008a047c48a402d8b6a19cc01680459a3a008201ec11b01fe065c2a786830dda18142da803d008a051c47682ef122d01164548a31006e247a01ec6830dda18141ea811f0472245200fcc2b0006153c2da86830dce1bb4362800d0236007c2038673009e23a40a54027821a1efa001c4990922002c2de849d001a153c24d8c3701961a0c00182b1023e1efc12b80ba8007002c2de8009093a00342a7849b186e032c07f81a30006098403540038b7a153c065819700020d0c34186e51b321bb4302863b0dce381434c84c90492091403585f5173e163c259819902aa099c00181e1008a02b401e867d0c7e0ffc1ce80271b4e159c27881ec8007153c34186e51b3216f4065806b173e17d40aa84b30dda18142c786e71c0a1a6402b867d07fe000c0138111183d01ae41e85df0295009e1ce8da10b3e159a001c5bd0a9e032c34186e51b321b9c2da87bf000617d45cf84b30bbe08bc0aa80570565003608380098012009c24f878d0e6a009c00480c102461d7424f800d02660b0c24980b4804f30ac06080090246009c3ad815914a5009e2a7812300520c9c2ed86e70d0e009c452811f1071009e2a78123004e0ac456a85750359009e5628902801303042a786830dce00240138123114a294c34381230359009e00484990246153c34186ef0d5a2a3424f802914e207e4516400980d600242a786830dca366437686050dce38142de80c1024617642b783d50b1e17d41f682b50dea000405c849b033212640b98179001a377c1338027034a397406b81e51cc612442708607024e098c2c3808e80d70304004854f0d061b946cc86e7092201ac142800a80d7048c2da888b135215bc609400980d6153c34186e51b320024606800a80131254004406b8a9e1a0c3728d990dda18143738e050b7a030409188010ade22745cf82610b1e17d40aa8249048a0f4405682b500d619f432f80d3000237741a183ff1cba07947318da70376002c03985030269034e34186e51b322e7c1308245024620042de85f502aa1bb4302858f007a19741388c050579030624e854f0d061b946cc8123173e125c14440098246002205ec1ab01fd02ee312888e816f124c00540b3801612ac60540a98afa054a043c97d194a252a017c02f185625e2017c087016602a424b802e815302cc05488a7094607ca054c0a90167124424d82c515360a7413987b88153002c547816d14e6026e22780bc810f2714129814f0e16192c0708a728013153c0438029142a0fdc004408d833e1c62031c97d056e272a017ca8f14e602c445340278de60032010c4950015007e4aa8847097e22ca005c001005e007c0fd81170016128c0f184710042256414a807d030a018a010c01f03c61104010821b004e09fa010c01f12ca01f400f8295004100be00f802f00b311c40f1402f805e007c148829500fa061402c895900c7026c0364059804225940a88968804306141c180e90042026c394402f803e078c23883830512297c00f8291052a259c3aa874c803f00bc091805900c600bc2a786830dca36642de85f5056e00bc2a786830dda18140838277016603bc000828f003d018e02c8107005e002c031811b136e047c4644063805e153c34186ed0c0a041c0058177017209dc4874059805e002c02c81770a9e02e4542405994f600bc2de87750a9e1bb4302800b05de128c50f402f805e023473f402f8016018c4dc80a912da0adc2e4802f1446016454382fd0a8e039c54540a98ee202360178a2300b22a1c2be8197011a292417e854714ca05f4282408d8942002a02cc7ff00b2069c04689b904521dc400a812912d902360d38bdd0c62095c6e3800103fe1f8c0f88195011a024a02cc0b7122201644dc8a8b03ce0ab40178b111446091c07280a90ad6084436a8d4e816f002c2dc80638942292202cc00b02361274005402f8946002a010c75518b1002e010807d001600840008059052a078c220847102be1aa4017889714fa1ca46fc402f8aee16dc2e28537016d002e010800b0522259c03e80f51505) (ReplayFast.packedGroup 6 0x22018ce43090a0454006402781060202011c08106c6013a001c49d02361274001401b8bea381c398400380de128c00180090036023c07280b280370024740802f09da16dc652809b082e171c1e287091c0a1b845f883a2800704440018e81005e128c04784a10072104c11380088007008c08884a30012000c6d887090d32389400d809a804712ac088802308520022011c4a102223a0401784a304ba12ac0568d390d3a1a7c363870f00120d4c74b85f880370e747398b370165004e40f828f04ae065c0d3802f0a8e0024620824b0d661abc0f280df05561724088820900c5001e08681a70002004c201810d01c2006c0d4849d0ece126427184d50012009c00385110a1e14d42d785a70182036400a841b03260b4c08880fd015e019405540078ece0c5c1c0830b1ca202740d0822318060cbc00387330855004e00d81010932004c018821d03ca043407081a9093a01640138015001213bc0c180230ad20214056805f0d8e16e407640318026043424c80e1003612740d4801500b2090c01384c100460214056805f0a7e16442dc81de80470024083839d1811004e0868101003606a424e801501c200240838183002609340448223056a0afc06682f500460e743068cfe8027006c08681010ece00ec0d4849d083603cc0908053013a058400985af0061014e08681010ece006c01d80f30836048424c8015001213bc07081a9004e01640f281f10ad200c436585af0d12058c273844116de042c056403b82f205cc20d80a503de040a011c0190155006e086801b034e00ea00dc015001213bc08684990352129c07f80c1004614fc07c81b901560a3c00d403b802a0024277800108020244051810d0352060c08785ad0b4e13d40c780e1020a0fac19585c50076144429a851b0d821b14702870d00a6032c258809a80770dc401d81d8821f1004287854d06160fac08280e08203069c08640d9893a04340d480590306043c08080d91d05043e0838bd5182a11fc604410d8abe2f9c02c8183182d042e615810b00e5025e000881f012e39fa06ec0b700520a8405a40598932000402c80dd093602b407080b901ca0022079c0a50582351c08140dd821a16e40008059093a30ac06e801100ea03cc01f802d0af6195c3258777003d03ce000805901ba1274079849b010903ce24e800100b2043461580dd1cfe207c03a8581012f01d412387af04ae00440048dd116be03cc74d802f002a068c2ab8097003e03a46248c331896075474e86f315d904360008059093a126c61580dd010a00440868579002a04a4016825701e60022086c00100b212740ff802f1856126c04280110a8e0bf408682b5056e00b472e81e5069a0022086c49d0002016461580110b9207fc017849b010a0bf42a380e70011042e00a81890011042623e84a4820f11f41d4410588fa0eaa080c47d0255002e247800a81ff12ec005406f892e002a003c06f000d00ce2be8032806b00d40c540898122022200bc117002d03f615f827481ef12ac6cc8209053617e2077c44304fd03961ce84b102810386248800a81af08a400a40a78136029c158804681a708a4017408780e60adc02740038006021a017c003005d005e001801681a3000c6e040cf8006094200ac0030029032e001827c8117000c04540518006014201fc003007d031e001879c8183000c24440bd8006318205dc003184502e60018a40816f000c4b140b5800626ba059c00314d902b60018a108157000c4a540a7800623ba04dc0031435023e0018a28810b000c43d407b8006228a03ac003107d01ce001895680e3000c47e406b80062462031c00312e9017e001899880bb000c4694057800624ca027c0031349011600187a0807b000c45f402d80062192014c0031211007e00188908023000c428400d80062212004c0030012003452d40098006002420e400d8006007c0138011139600340058029115a16e402e8a788013000c0148009115900a66158003093a2a5400889cb12fa2f3c53c40278006009c0d4810a804f000c661401180060044615897c8023000c006800b0052296c209801115c2095c01680268053000c0088029094222b2013c0031cfe004454a801f034e00bc01e8027146900f6001868516ee29e2008c003003e39fc0d3802f032e0034005849d0936330c24c8a3514b6104c2a38011006500b634b8d9915d637c2014c003152a0034005816d013629e2013c003001a002c24d849f152a296c25180831159003624b84910019007e6158003003e272c4be8253004e22b449182ad14f2038432486510d0e38445628115016e296a013c0270052000c000801714b616e4491801f13960ab457a81c1002900a60018001004e005c52d85b9093a2a54491801f13960ab41e98a3500ea0342013c49d0006248c017819b0b6e276c54a801f13960ab41238547028a28d424f8a5b00f6166c03a80030b72248c00f89cb055a36b46158062803f000c00f8a95093a000c4568923004e00bc0cd85b7003e2a540148491093e08fc1098a348053000c013805f13b6296c456804714f1009e0018001003e2a5449180170936296c51a85b9004e22b45fa8036804f000c00f849d152900960dc8ab0803f000c264811b00be22b453c801f14b6000c0008017005e276c0b6844f0b6e1d0200fc00314f2132408d83451159))) (q (ReplayFast.packedGroup 6 0xde41bd80051ad607545a44011802a144c0e38005000e003423d8d69002200241c783890032132c6af4019800e350465782cd00b500560018015046603ac5868cdd000a090402d40179a7e06bc0e781d304be333c6e78d1a802b001c04f80f1189a0b4c5868054802301b400c895a8017000c03e81b900c9001e00682b505a60b440618c2b0016001c008801500c2005c11a8d68802f000c006807d056a0b4c615800b05a2030c0038011002a01846b483e30b150056001800d056a0b4c16880c30016001c0088c2b0eaa01f40c2801d01ea0192008c06f056a0b4416980c3001a0d04127826f056a0b44046800b1c120084135825b040e000c00682b505a63724168807d0982030c20581fd00160ba461587551a9200446af401380da12b44b84011818a354c03c8bb080170ad416882d3001a00440ae8ce300261cbc00540138006004400081e308de003408480030002078c15a82d3001a00441a0807d1856137c16880c304d609bc2d5825b1c1217a401a824f070a0264015401180de000c0068011002a30ac15a82d1046a01f40248d6900ca06e4030401180060ad4169817100fa30ac26f800105a2030c0528011066a01041274011856a0b4c16880c3049e000c03e8c2b09be00040f1804104d616ac04c83850bd1003631580028013078c0014007802a0f82001cc2b0006000424f80170116001c01785b700121284006808100f6348c031400d810602c405a8d23016d00260018017001200bc12b8e7f032e244c08e40078932000e615800300220adc00382971226003401f8067029e1c1438585b90c961ddc05c4011800e000c14b800d007e019c0088073008e02da006c0090026003200ac09f1bdd004e24e80030002019c23a813700260ab40f380d5005e2bd40c18abf0075004e003806b00e2086c014400d893a000c14b8007002611d409b8015003600346f3867f1c36335468381cb1a69006e09b847500060a5c003861f048208d4615801b018e079c1238d0c80370a5c68b8d6d03ce033a00ac49d000e04dc23a800300260a5c00081f7001a060c74e858906722dd429a8557005e30ac10080cf018e0142006c13708ea001c0068d1903ce031a009c00707da14340fb8e0f001b0a5c0038475026e359468c828f03ce033c02840038006004c040849d0006001c02e80090026020424d805f001a16e4033802d007e00dc36f81970c9e1dc402380dc8027000c006821b0169000e00380030026005403a80b10051005600980010006001c00685b900ce014c00a802f15ea091c00d8da3010a007c1fb80ee8037019c36a87090b260f141fb809a802b2d7c00440138012003400a801316be00ba00ac00700d601640708c2b0029004e0018007001a16e40338023003601640708c2b012e39fc00a8013014d006e001801b0019008e000800709362bd4029806a803702cc03d800700ce011c1a282b100d50056014808900790036027800d0011004e0cb8036801b001c05c8001000601c40298b5f005e2bd405680e5001a03840588038800f30ac0038197034e00bc2a3801300e61724004824b1602079415a8e5d010d004e00d8013000e069c0178547032e172415b8b010011004e00d8007034e00bc2a381970026005402f85c904ae04640044015800e065c0d3802f0a8e005405486bb0d1a1abc00d85c9004602045bb80b4802b02a43578059002a00cc20880b50047002412b80de8037001c0d3802f0a8e065c00980ab01521ad436a82ef00c601640198411016d001e0098007045200bc00d80ab1cfe015c004807305fa151c110848307ee0abc031849d0021006e00380231cfe009424e8059045200bc2a3801b0026019c013800905fa17241d980e708220adc05a4027810a348c02f4025893a006c033800d1a4639fc0274023804600e473f80b9179e013a011c0130046023c0098e7f00be2f3c04d4023800e08a401785470046004c73f87090daa019c2c7814f0121008e114802f026e117a00ac59b0b3a02fa003c007002a1714011806300e6086c05b40238036004c0fe80670252006473f805f0102096400c82b9057604a429f82ef07ee052402686d71da237642d0816d02de192c257827900960aca009c013003716e416c81a704521dc400a80930306009403940138042126c0048023032e069c017854700360e7c00984a300ce038c62086d304961c3435986b500621b542c88249004e12ac07b82090bf200b402281131c3e197475d402781020abc03d402380121dc400984a30046009c01780310e1a151c0714031829e03246ba4027800208a418880150a6a02ec0dc80f88047004402b8063027a01ca009c49b0026008200dc01b1cfe069c0178197004e002200dc0670036002401182af0cb60254363802f0df6035a011c01b0046038403380b501a2282c040804f016a036c0688517078a04e43cd401b894600b4004801b00221dc40cb81a7005e009e2a382fa80370adc09485c9002a006c06940238946009c011802d0936003403d84ab06c61a7c387851918560042013c49b0027004c73f40238946126c03380230072013c25582af1b5e00c2011c023055e009a011c0670dbe2c1c34b81150045024604083f700bd022622481d706bd020e008801f179e00b2033c56f00110196258806c80a702f4004801504ae019a01dc01503ba) (q (ReplayFast.packedGroup 3 0x1b4173875f103e384c0ab82c702b603ac3fd81fd00fe08641c2838906f2010c0088013001603a40378c5500ee132c44f401198b203ec5a240078006005c008800f00da001c0f182d3088205ac3ec40178022003c0368007001a25c43aa8bc08023000c0008015000e156403480170009003e000800303c6003c00a8513038e003400887550032006c062881f02ad00660038d408023003c00a8513000e00442c580a107d20f9c0788bc91a79004600a85130031003e00780108033162c40f816880231d5400a8513038e0014003800d002200246a08c5d07ca11ec1c78b4901f60062008c0150a26071c00880090037) (ReplayFast.packedGroup 0 0x18295185609bc001807d000600542f18005000e0004007800d0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21080 : (runProg 6 (evenMask 217) (s21080,get4 s21080 0) p21080).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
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
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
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
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h55 h56 h63 h64 h74 h76 h84 h90 h94 h96 h107 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s21080 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4649,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1078,Z5696,Z1078,Z1078⟩,⟨Z2061,(R Z7148 u74 74),Z2061,Z2061⟩,Z3326⟩,⟨⟨Z296,Z5016,Z296,Z296⟩,⟨Z1378,Z5821,Z1378,Z1378⟩,⟨(R (R Z2316 u46 46) u61 61),Z7295,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3691⟩,⟨⟨(R u12 Z557 12),(R Z5278 u107 107),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1734,Z6780,Z1734,Z1734⟩,⟨Z2582,Z7623,Z2582,Z2582⟩,Z3878⟩,⟨⟨(R u1 Z823 1),Z5522,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1856,Z6911,Z1856,Z1856⟩,⟨(R u62 Z2792 62),(R Z7831 u55 55),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4703,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5728 u117 117),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2131 u107 107),(R Z7192 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3388⟩,⟨⟨(R u71 Z331 71),(R Z5038 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1469 u61 61),(R Z5989 u28 28),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z7445 u28 28),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3753⟩,⟨⟨Z637,Z5305,Z637,Z637⟩,⟨Z1760,Z6807,Z1760,Z1760⟩,⟨Z2645,(R Z7692 u28 28),Z2645,Z2645⟩,Z4074⟩,⟨⟨Z897,Z5545,Z897,Z897⟩,⟨Z1893,Z6971,Z1893,Z1893⟩,(R u57 Z2946 57),Z4413⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4952,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1175 71),(R Z5759 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2242,Z7232,Z2242,Z2242⟩,Z3528⟩,⟨⟨(R u71 Z367 71),Z5223,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u96 Z1581 96),(R Z6713 u74 74),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7500 u55 55),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3786⟩,⟨⟨(R u110 Z682 110),Z5454,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R Z1817 u107 107),(R Z6843 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u20 Z2675 20),(R (R Z7740 u28 28) u55 55),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z4200⟩,⟨⟨(R Z964 u84 84),Z5570,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1957,(R (R Z7043 u28 28) u74 74),Z1957,Z1957⟩,(R u57 Z3021 57),Z4514⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4974,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u121 Z1277 121),(R Z5791 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2258 12),Z7265,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3620⟩,⟨⟨(R u12 Z496 12),Z5256,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u65 Z1689 65),(R Z6745 u74 74),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u110 Z2493 110),Z7584,(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z3835⟩,⟨⟨(R u71 Z745 71),(R (R Z5477 u107 107) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1834,Z6878,Z1834,Z1834⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7763 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z4328⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R Z5668 u117 117),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u71 Z2018 71),(R Z7076 u74 74),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3097 u28 28) u64 64),Z4584⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4656,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1087,Z5709,Z1087,Z1087⟩,⟨(R Z2079 u120 120),(R (R Z7162 u55 55) u74 74),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3339⟩,⟨⟨(R u71 Z318 71),(R Z5022 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1391,Z5830,Z1391,Z1391⟩,⟨(R Z2321 u61 61),(R Z7322 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3710⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5283 u107 107),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1740,Z6786,Z1740,Z1740⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7631 u55 55),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3882⟩,⟨⟨(R u65 Z843 65),(R Z5528 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1861,Z6920,Z1861,Z1861⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7844,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z4377⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4922,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1137 7),Z5736,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2159 u46 46),Z7198,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3437⟩,⟨⟨(R u7 Z336 7),(R Z5047 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6157 u74 74),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2402,(R Z7449 u28 28),Z2402,Z2402⟩,Z3759⟩,⟨⟨Z649,Z5421,Z649,Z649⟩,⟨Z1764,Z6814,Z1764,Z1764⟩,⟨Z2660,Z7713,Z2660,Z2660⟩,(R Z4086 u107 107)⟩,⟨⟨Z909,(R Z5553 u107 107),Z909,Z909⟩,⟨(R Z1921 u117 117),(R Z6993 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u121 Z2956 121),Z4472⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4957 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z5766,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u12 Z2246 12),Z7246,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3574⟩,⟨⟨Z387,Z5227,Z387,Z387⟩,⟨(R u96 Z1637 96),(R Z6732 u74 74),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2454,Z7516,Z2454,Z2454⟩,Z3803⟩,⟨⟨(R u7 Z713 7),(R Z5460 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1821,(R (R Z6847 u28 28) u55 55),Z1821,Z1821⟩,⟨Z2680,(R (R Z7747 u28 28) u55 55),Z2680,Z2680⟩,(R Z4220 u107 107)⟩,⟨⟨Z969,Z5579,Z969,Z969⟩,⟨(R u110 Z1968 110),(R Z7051 u74 74),(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R u63 (R u57 Z3031 57) 63),Z4534⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4992,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5797 u107 107),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u12 Z2262 12),Z7273,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3642⟩,⟨⟨(R u12 Z503 12),Z5262,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u65 Z1698 65),Z6750,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,(R Z7590 u28 28),Z2507,Z2507⟩,Z3860⟩,⟨⟨(R u71 Z751 71),Z5483,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1838,(R Z6883 u55 55),Z1838,Z1838⟩,⟨(R (R Z2741 u55 55) u61 61),(R (R Z7767 u28 28) u55 55),(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩,(R Z4334 u107 107)⟩,⟨⟨Z1038,(R Z5674 u107 107),Z1038,Z1038⟩,⟨(R u71 Z2023 71),(R Z7080 u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3119 u122 122) u128 128),(R Z4601 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4667,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1100,Z5715,Z1100,Z1100⟩,⟨(R u57 Z2086 57),(R Z7168 u74 74),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3375⟩,⟨⟨(R u71 Z322 71),(R Z5027 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u90 Z1424 90),(R Z5843 u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z7337,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3716⟩,⟨⟨Z599,Z5290,Z599,Z599⟩,⟨Z1750,Z6791,Z1750,Z1750⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7650 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3886⟩,⟨⟨(R u65 Z854 65),Z5535,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1865,(R Z6936 u28 28),Z1865,Z1865⟩,⟨(R (R u56 (R Z2900 u55 55) 56) u64 64),(R Z7852 u55 55),(R (R u56 (R Z2900 u55 55) 56) u64 64),(R (R u56 (R Z2900 u55 55) 56) u64 64)⟩,Z4392⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4927,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1161 71),(R Z5743 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u110 Z2173 110),Z7210,(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3449⟩,⟨⟨(R u7 Z343 7),Z5211,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 Z1520 62),(R Z6445 u55 55),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2413 63),Z7479,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3764⟩,⟨⟨Z653,(R Z5427 u117 117),Z653,Z653⟩,⟨Z1788,Z6833,Z1788,Z1788⟩,⟨Z2664,Z7727,Z2664,Z2664⟩,Z4102⟩,⟨⟨(R u20 Z919 20),Z5559,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1925,(R (R Z7000 u28 28) u55 55),Z1925,Z1925⟩,(R u121 Z2963 121),Z4484⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4964,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1235,Z5772,Z1235,Z1235⟩,⟨Z2250,(R Z7250 u28 28),Z2250,Z2250⟩,Z3591⟩,⟨⟨(R u1 Z402 1),(R Z5231 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z6737 u74 74),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7529 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3823⟩,⟨⟨(R u7 Z720 7),Z5467,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1825,Z6859,Z1825,Z1825⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z7752 u28 28),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u20 Z976 20),Z5655,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1986 7),(R Z7059 u74 74),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3046 121),Z4548⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4998 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1341,(R (R Z5803 u107 107) u117 117),Z1341,Z1341⟩,⟨Z2285,Z7283,Z2285,Z2285⟩,Z3653⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5268 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1706,Z6756,Z1706,Z1706⟩,⟨(R u57 Z2525 57),(R Z7594 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3864⟩,⟨⟨(R u96 Z787 96),Z5489,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1847,(R Z6889 u74 74),Z1847,Z1847⟩,⟨(R u62 Z2777 62),Z7798,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4342⟩,⟨⟨Z1054,Z5680,Z1054,Z1054⟩,⟨(R u56 Z2038 56),(R Z7107 u74 74),(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R Z4615 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4679 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,(R (R Z5721 u107 107) u117 117),Z1114,Z1114⟩,⟨(R u121 Z2117 121),Z7173,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3382⟩,⟨⟨(R u71 Z327 71),(R Z5032 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1449,Z5855,Z1449,Z1449⟩,⟨(R u126 (R u110 Z2386 110) 126),Z7412,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3735⟩,⟨⟨Z621,Z5296,Z621,Z621⟩,⟨Z1755,Z6801,Z1755,Z1755⟩,⟨Z2633,(R Z7684 u55 55),Z2633,Z2633⟩,Z4062⟩,⟨⟨(R u20 Z868 20),Z5540,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1869,Z6955,Z1869,Z1869⟩,(R u57 Z2936 57),Z4400⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4931,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1169 71),(R Z5754 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2204,Z7223,Z2204,Z2204⟩,Z3505⟩,⟨⟨(R u71 Z363 71),Z5216,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u63 Z1571 63),(R (R Z6565 u28 28) u55 55),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2423,(R Z7491 u28 28),Z2423,Z2423⟩,Z3780⟩,⟨⟨Z664,(R Z5445 u107 107),Z664,Z664⟩,⟨Z1797,(R Z6839 u28 28),Z1797,Z1797⟩,⟨(R u20 Z2670 20),(R Z7735 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z4116⟩,⟨⟨(R u20 Z926 20),Z5564,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1937,(R Z7037 u74 74),Z1937,Z1937⟩,(R u62 (R u57 Z2971 57) 62),Z4494⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4970 u107 107),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5781,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2254,(R Z7254 u28 28),Z2254,Z2254⟩,Z3602⟩,⟨⟨(R u65 Z430 65),Z5250,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1659,(R Z6741 u74 74),Z1659,Z1659⟩,⟨Z2485,(R Z7568 u28 28),Z2485,Z2485⟩,Z3829⟩,⟨⟨(R u71 Z736 71),(R Z5473 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1829,Z6867,Z1829,Z1829⟩,⟨Z2700,(R Z7759 u28 28),Z2700,Z2700⟩,Z4321⟩,⟨⟨(R u20 Z983 20),(R Z5663 u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u71 Z2007 71),(R Z7070 u74 74),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3071,Z4571⟩⟩,⟨⟨⟨Z270,(R Z5008 u117 117),Z270,Z270⟩,⟨(R Z1365 u28 28),(R (R Z5812 u107 107) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7289 u55 55),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3670⟩,⟨⟨(R u12 Z550 12),Z5272,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1724,Z6761,Z1724,Z1724⟩,⟨(R u121 Z2548 121),Z7613,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3874⟩,⟨⟨(R u96 Z804 96),Z5497,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1852,Z6901,Z1852,Z1852⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7813,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z4348⟩,⟨⟨(R Z1074 u117 117),(R Z5689 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u56 Z2047 56),(R (R Z7133 u28 28) u74 74),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R Z4636 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4650,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1079,Z5700,Z1079,Z1079⟩,⟨Z2074,(R Z7153 u74 74),Z2074,Z2074⟩,Z3333⟩,⟨⟨Z297,(R Z5017 u117 117),Z297,Z297⟩,⟨Z1388,Z5823,Z1388,Z1388⟩,⟨(R (R Z2318 u46 46) u61 61),Z7298,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3696⟩,⟨⟨(R u12 Z559 12),(R Z5279 u107 107),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1735,Z6782,Z1735,Z1735⟩,⟨Z2584,Z7627,Z2584,Z2584⟩,Z3879⟩,⟨⟨(R u1 Z825 1),(R Z5523 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1857,Z6912,Z1857,Z1857⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7832 u55 55),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z4363⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4704,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5730,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2145,Z7194,Z2145,Z2145⟩,Z3390⟩,⟨⟨(R u71 Z332 71),Z5040,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1470 u61 61),Z6041,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z7446 u28 28),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3754⟩,⟨⟨Z644,(R Z5308 u117 117),Z644,Z644⟩,⟨Z1761,(R Z6808 u28 28),Z1761,Z1761⟩,⟨Z2646,(R Z7695 u28 28),Z2646,Z2646⟩,Z4076⟩,⟨⟨(R u90 Z899 90),(R Z5547 u117 117),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1894,Z6976,Z1894,Z1894⟩,(R u57 Z2947 57),Z4416⟩⟩,⟨⟨⟨Z88,Z4954,Z88,Z88⟩,⟨Z1182,Z5761,Z1182,Z1182⟩,⟨Z2243,(R Z7238 u28 28),Z2243,Z2243⟩,Z3531⟩,⟨⟨(R u71 Z368 71),Z5224,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u96 Z1582 96),Z6714,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2451 u127 127),Z7508,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3787⟩,⟨⟨(R u110 Z693 110),(R Z5455 u107 107),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1818,(R Z6844 u28 28),Z1818,Z1818⟩,⟨(R u56 Z2677 56),(R Z7742 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z4208⟩,⟨⟨(R Z966 u84 84),(R Z5573 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u110 Z1961 110),(R Z7048 u74 74),(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R u57 Z3022 57),(R Z4518 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4975 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1279 121),(R (R Z5792 u107 107) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2259,Z7266,Z2259,Z2259⟩,Z3632⟩,⟨⟨(R u12 Z497 12),(R Z5259 u107 107),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u65 Z1692 65),(R Z6746 u74 74),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u110 Z2495 110),Z7586,(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3854⟩,⟨⟨(R u71 Z746 71),(R Z5479 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1835,Z6879,Z1835,Z1835⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7764 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4330⟩,⟨⟨(R (R u20 Z996 20) u28 28),Z5670,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u71 Z2019 71),(R Z7077 u74 74),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3107,(R Z4590 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4658 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1088,Z5710,Z1088,Z1088⟩,⟨(R Z2080 u120 120),(R Z7163 u74 74),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3341⟩,⟨⟨(R u71 Z319 71),(R Z5023 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1392,(R Z5833 u117 117),Z1392,Z1392⟩,⟨(R u110 Z2325 110),Z7327,(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3712⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z5285,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1741,Z6788,Z1741,Z1741⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7632 u55 55),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3883⟩,⟨⟨(R u65 Z849 65),Z5530,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1862,Z6923,Z1862,Z1862⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7845 u55 55),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4380⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4923,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1143 7),Z5738,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2160,Z7199,Z2160,Z2160⟩,Z3439⟩,⟨⟨(R u7 Z337 7),Z5049,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6305,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u63 Z2404 63),(R Z7450 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3760⟩,⟨⟨Z650,Z5423,Z650,Z650⟩,⟨Z1765,Z6816,Z1765,Z1765⟩,⟨Z2661,Z7714,Z2661,Z2661⟩,Z4092⟩,⟨⟨(R u90 Z910 90),(R Z5554 u107 107),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1922 u117 117),(R Z6995 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u121 Z2957 121),Z4474⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4958,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u96 Z1210 96),Z5768,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2247,(R Z7247 u55 55),Z2247,Z2247⟩,Z3575⟩,⟨⟨(R u1 Z392 1),Z5228,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1638 96),(R Z6733 u74 74),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2463,Z7518,Z2463,Z2463⟩,Z3805⟩,⟨⟨(R u7 Z714 7),Z5462,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1822,(R Z6855 u55 55),Z1822,Z1822⟩,⟨(R u20 Z2681 20),(R Z7749 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z4224⟩,⟨⟨(R u20 Z971 20),(R Z5582 u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1973 u118 118),(R (R Z7052 u55 55) u74 74),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z3032 57),(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4993 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R Z5798 u107 107) u117 117),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2279,Z7274,Z2279,Z2279⟩,Z3644⟩,⟨⟨Z519,Z5263,Z519,Z519⟩,⟨(R u65 Z1700 65),Z6751,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),(R Z7591 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3861⟩,⟨⟨Z758,(R Z5484 u117 117),Z758,Z758⟩,⟨Z1844,(R Z6884 u74 74),Z1844,Z1844⟩,⟨(R (R Z2743 u55 55) u61 61),(R (R Z7768 u28 28) u55 55),(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩,(R Z4335 u107 107)⟩,⟨⟨Z1041,(R Z5675 u107 107),Z1041,Z1041⟩,⟨Z2024,(R Z7088 u74 74),Z2024,Z2024⟩,(R (R Z3120 u122 122) u128 128),(R Z4602 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4668,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1101,(R Z5718 u107 107),Z1101,Z1101⟩,⟨(R u57 Z2089 57),(R (R Z7169 u55 55) u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3376⟩,⟨⟨(R u71 Z324 71),Z5029,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u96 Z1427 96),Z5845,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z7357 u28 28),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3719⟩,⟨⟨Z603,Z5292,Z603,Z603⟩,⟨Z1752,Z6793,Z1752,Z1752⟩,⟨Z2613,(R (R Z7651 u28 28) u55 55),Z2613,Z2613⟩,Z3915⟩,⟨⟨(R u65 Z856 65),Z5536,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1866,Z6937,Z1866,Z1866⟩,(R (R u56 (R Z2902 u55 55) 56) u64 64),Z4396⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4928 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1163 71),Z5745,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2186 u74 74) u122 122),Z7216,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,Z3454⟩,⟨⟨(R u7 Z344 7),Z5212,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1521 u26 26) u32 32),(R Z6489 u55 55),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R u63 Z2415 63),Z7481,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3775⟩,⟨⟨Z654,Z5429,Z654,Z654⟩,⟨Z1791,Z6834,Z1791,Z1791⟩,⟨Z2665,Z7728,Z2665,Z2665⟩,Z4103⟩,⟨⟨(R u20 Z921 20),Z5560,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1928,Z7003,Z1928,Z1928⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4486⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4967,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5775 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u12 Z2251 12),(R Z7251 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3595⟩,⟨⟨(R u65 Z424 65),Z5233,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R Z6738 u28 28) u74 74),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u110 Z2481 110),Z7562,(R u110 Z2481 110),(R u110 Z2481 110)⟩,Z3826⟩,⟨⟨(R u7 Z723 7),Z5468,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1826,Z6861,Z1826,Z1826⟩,⟨(R u20 Z2686 20),(R (R Z7753 u28 28) u55 55),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z4248⟩,⟨⟨(R u20 Z977 20),Z5656,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u7 Z1990 7),(R Z7064 u74 74),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3048 121),(R Z4554 u107 107)⟩⟩,⟨⟨⟨Z267,Z5000,Z267,Z267⟩,⟨Z1358,(R Z5805 u107 107),Z1358,Z1358⟩,⟨(R (R Z2290 u76 76) u107 107),Z7285,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3661⟩,⟨⟨(R Z545 u107 107),Z5269,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1712,Z6757,Z1712,Z1712⟩,⟨(R u121 Z2535 121),(R Z7595 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3866⟩,⟨⟨(R u96 Z794 96),(R Z5490 u117 117),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1848,(R Z6892 u74 74),Z1848,Z1848⟩,⟨(R u62 Z2780 62),Z7799,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4343⟩,⟨⟨Z1070,Z5681,Z1070,Z1070⟩,⟨Z2041,(R (R Z7128 u28 28) u74 74),Z2041,Z2041⟩,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4686,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1123 u94 94),(R Z5723 u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2119 121),(R Z7178 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3384⟩,⟨⟨(R u71 Z328 71),Z5034,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1450,(R Z5858 u117 117),Z1450,Z1450⟩,⟨(R u126 (R u110 Z2388 110) 126),(R Z7413 u28 28),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3737⟩,⟨⟨Z628,(R Z5299 u117 117),Z628,Z628⟩,⟨Z1757,Z6802,Z1757,Z1757⟩,⟨(R Z2634 u55 55),(R Z7688 u28 28),(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z4064⟩,⟨⟨(R u20 Z877 20),(R Z5542 u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1870,Z6959,Z1870,Z1870⟩,(R u57 Z2939 57),Z4403⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4932,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1171 71),(R Z5755 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,Z7224,Z2207,Z2207⟩,Z3512⟩,⟨⟨(R u71 Z364 71),Z5217,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u63 Z1572 63),Z6617,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2429,Z7494,Z2429,Z2429⟩,Z3782⟩,⟨⟨Z669,Z5448,Z669,Z669⟩,⟨(R Z1813 u107 107),(R Z6840 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u56 Z2671 56),(R Z7736 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z4194⟩,⟨⟨Z943,Z5566,Z943,Z943⟩,⟨(R Z1945 u46 46),(R Z7038 u74 74),(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z3018,Z4496⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4971,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5784 u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u12 Z2255 12),(R Z7255 u28 28),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3603⟩,⟨⟨(R u65 Z431 65),Z5251,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1663 1),(R Z6742 u74 74),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2487,Z7572,Z2487,Z2487⟩,Z3830⟩,⟨⟨(R u71 Z739 71),(R Z5474 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1830,(R Z6868 u55 55),Z1830,Z1830⟩,⟨Z2706,(R Z7760 u28 28),Z2706,Z2706⟩,Z4322⟩,⟨⟨(R u20 Z986 20),Z5664,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u71 Z2010 71),(R (R Z7072 u28 28) u74 74),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z3092 u64 64),(R Z4576 u117 117)⟩⟩,⟨⟨⟨Z293,Z5010,Z293,Z293⟩,⟨Z1369,Z5817,Z1369,Z1369⟩,⟨(R Z2294 u76 76),Z7290,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3671⟩,⟨⟨(R u12 Z551 12),(R Z5273 u117 117),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1726,Z6762,Z1726,Z1726⟩,⟨Z2560,Z7614,Z2560,Z2560⟩,Z3875⟩,⟨⟨(R Z806 u76 76),Z5501,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1853,Z6902,Z1853,Z1853⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7823,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z4350⟩,⟨⟨(R Z1075 u117 117),Z5691,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u56 Z2049 56),(R (R Z7134 u28 28) u74 74),(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3317,Z4642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4654,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1081,(R Z5703 u117 117),Z1081,Z1081⟩,⟨(R Z2077 u120 120),(R Z7154 u74 74),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3335⟩,⟨⟨Z298,Z5019,Z298,Z298⟩,⟨Z1389,(R Z5824 u117 117),Z1389,Z1389⟩,⟨(R (R Z2319 u46 46) u61 61),Z7303,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3707⟩,⟨⟨(R u12 Z561 12),(R Z5280 u107 107),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1736,(R Z6783 u28 28),Z1736,Z1736⟩,⟨Z2586,Z7628,Z2586,Z2586⟩,Z3880⟩,⟨⟨(R u1 Z827 1),Z5525,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1858,Z6913,Z1858,Z1858⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7838,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4715 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1132 7),Z5732,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,Z7195,Z2151,Z2151⟩,Z3425⟩,⟨⟨(R u71 Z333 71),(R Z5043 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6057,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u110 Z2396 110),(R Z7447 u28 28),(R u110 Z2396 110),(R u110 Z2396 110)⟩,Z3756⟩,⟨⟨Z646,Z5419,Z646,Z646⟩,⟨Z1762,Z6811,Z1762,Z1762⟩,⟨Z2647,(R (R Z7696 u28 28) u55 55),Z2647,Z2647⟩,Z4078⟩,⟨⟨(R u90 Z907 90),Z5549,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1919,Z6978,Z1919,Z1919⟩,(R (R u57 Z2948 57) u61 61),Z4469⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4955,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5762,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2244,Z7244,Z2244,Z2244⟩,Z3534⟩,⟨⟨(R u71 Z369 71),Z5225,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u96 Z1584 96),Z6719,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7512 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3789⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z5458,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1819,(R Z6845 u28 28),Z1819,Z1819⟩,⟨(R u56 Z2678 56),(R Z7743 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z4212⟩,⟨⟨(R Z967 u84 84),Z5575,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1963,(R Z7049 u74 74),Z1963,Z1963⟩,(R u63 (R u57 Z3029 57) 63),Z4524⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4977,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1280 121),(R Z5794 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u12 Z2260 12),Z7267,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3633⟩,⟨⟨(R u12 Z499 12),Z5260,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u65 Z1694 65),(R (R Z6747 u55 55) u74 74),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2498,(R Z7588 u28 28),Z2498,Z2498⟩,Z3858⟩,⟨⟨(R u71 Z748 71),Z5481,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1836,(R Z6880 u55 55),Z1836,Z1836⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z7765 u28 28) u55 55),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z4331⟩,⟨⟨Z1023,(R Z5672 u107 107),Z1023,Z1023⟩,⟨(R u71 Z2021 71),(R Z7078 u74 74),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3117,(R Z4594 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4660 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1098,Z5711,Z1098,Z1098⟩,⟨(R Z2081 u120 120),(R Z7165 u74 74),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3372⟩,⟨⟨(R u71 Z320 71),(R Z5024 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1393,(R Z5839 u117 117),Z1393,Z1393⟩,⟨Z2336,Z7332,Z2336,Z2336⟩,Z3713⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z5287,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1744,Z6789,Z1744,Z1744⟩,⟨(R Z2610 u122 122),Z7639,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3884⟩,⟨⟨(R u65 Z851 65),Z5532,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1863,Z6928,Z1863,Z1863⟩,⟨(R (R Z2877 u117 117) u127 127),Z7849,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4384⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4925,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1146 7),(R Z5739 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2161 u46 46),Z7200,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3446⟩,⟨⟨(R u7 Z338 7),(R Z5052 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 Z1509 62),(R Z6309 u28 28),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u63 Z2407 63),(R Z7451 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3762⟩,⟨⟨Z651,Z5424,Z651,Z651⟩,⟨Z1773,(R Z6817 u55 55),Z1773,Z1773⟩,⟨Z2662,Z7716,Z2662,Z2662⟩,Z4094⟩,⟨⟨(R Z913 u84 84),(R (R Z5555 u107 107) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1923 u117 117),(R Z6996 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u121 Z2961 121),(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4960,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u96 Z1222 96),Z5769,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2248,(R Z7248 u28 28),Z2248,Z2248⟩,Z3579⟩,⟨⟨(R u1 Z398 1),Z5229,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1640 96),(R Z6734 u74 74),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7520,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3806⟩,⟨⟨(R u7 Z716 7),(R Z5464 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1823,Z6856,Z1823,Z1823⟩,⟨(R u56 Z2683 56),(R Z7750 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z4228⟩,⟨⟨(R u20 Z973 20),Z5653,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1981 7),(R Z7055 u74 74),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3033 57),Z4546⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4994,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z5800 u107 107),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2280,Z7275,Z2280,Z2280⟩,Z3645⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5264 u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1701 65),Z6753,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2512 57),(R Z7592 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3862⟩,⟨⟨(R u12 Z771 12),Z5486,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1845,(R Z6885 u74 74),Z1845,Z1845⟩,⟨(R Z2744 u61 61),Z7787,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z4338⟩,⟨⟨Z1044,(R (R Z5676 u107 107) u117 117),Z1044,Z1044⟩,⟨Z2030,(R (R Z7097 u28 28) u74 74),Z2030,Z2030⟩,(R (R Z3123 u122 122) u128 128),(R Z4604 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4674,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1102,(R Z5719 u107 107),Z1102,Z1102⟩,⟨(R u57 Z2091 57),(R (R Z7171 u55 55) u74 74),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3378⟩,⟨⟨(R u71 Z325 71),Z5030,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z5848 u117 117),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z7360 u28 28),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3722⟩,⟨⟨Z609,Z5293,Z609,Z609⟩,⟨Z1753,Z6795,Z1753,Z1753⟩,⟨Z2623,Z7654,Z2623,Z2623⟩,(R Z3939 u107 107)⟩,⟨⟨Z859,Z5537,Z859,Z859⟩,⟨Z1867,Z6940,Z1867,Z1867⟩,(R (R u56 Z2904 56) u64 64),Z4397⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4929,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1165 71),(R Z5748 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2194,(R Z7217 u28 28),Z2194,Z2194⟩,Z3456⟩,⟨⟨(R u71 Z361 71),Z5214,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1553,(R Z6549 u28 28),Z1553,Z1553⟩,⟨(R u63 Z2417 63),Z7484,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3776⟩,⟨⟨Z657,Z5443,Z657,Z657⟩,⟨Z1792,Z6835,Z1792,Z1792⟩,⟨Z2666,(R Z7729 u55 55),Z2666,Z2666⟩,(R Z4108 u117 117)⟩,⟨⟨(R u20 Z922 20),Z5561,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1931,Z7032,Z1931,Z1931⟩,(R u62 (R u57 Z2966 57) 62),Z4489⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4968,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5777,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u12 Z2252 12),(R Z7252 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3596⟩,⟨⟨(R u65 Z427 65),Z5248,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z6739 u74 74),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u110 Z2482 110),(R Z7563 u55 55),(R u110 Z2482 110),(R u110 Z2482 110)⟩,Z3827⟩,⟨⟨(R u7 Z725 7),(R Z5469 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1827,Z6864,Z1827,Z1827⟩,⟨Z2694,(R Z7754 u28 28),Z2694,Z2694⟩,Z4314⟩,⟨⟨(R u20 Z980 20),(R Z5659 u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1992 7),(R (R Z7067 u55 55) u74 74),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3059 121),Z4564⟩⟩,⟨⟨⟨Z268,(R Z5003 u107 107),Z268,Z268⟩,⟨(R Z1363 u28 28),(R (R Z5807 u107 107) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2291 u76 76) u107 107),Z7287,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3663⟩,⟨⟨(R u12 Z547 12),Z5270,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1720,Z6759,Z1720,Z1720⟩,⟨(R u121 Z2541 121),(R (R Z7596 u28 28) u55 55),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3868⟩,⟨⟨(R u96 Z798 96),Z5492,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1850,(R Z6895 u74 74),Z1850,Z1850⟩,⟨(R u62 Z2781 62),Z7801,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4344⟩,⟨⟨(R Z1072 u117 117),(R Z5683 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u56 Z2042 56),(R (R Z7130 u28 28) u74 74),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z4625⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4688,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5725,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2126 121),Z7179,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3385⟩,⟨⟨(R u71 Z329 71),Z5036,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1455,(R Z5864 u117 117),Z1455,Z1455⟩,⟨(R u126 (R u110 Z2390 110) 126),Z7421,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3738⟩,⟨⟨Z631,Z5301,Z631,Z631⟩,⟨Z1758,Z6804,Z1758,Z1758⟩,⟨(R Z2635 u55 55),(R Z7690 u28 28),(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z4066⟩,⟨⟨(R u20 Z880 20),Z5543,(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1879,(R Z6961 u28 28),Z1879,Z1879⟩,(R u57 Z2940 57),Z4404⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4933 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1172 71),(R Z5756 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2209,Z7225,Z2209,Z2209⟩,Z3515⟩,⟨⟨(R u71 Z365 71),(R Z5218 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1574 u32 32),Z6661,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2448 u107 107) u127 127),Z7497,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3783⟩,⟨⟨(R Z675 u46 46),(R Z5450 u117 117),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1815 u107 107),(R Z6841 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 Z2672 56),(R Z7738 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z4196⟩,⟨⟨Z958,Z5567,Z958,Z958⟩,⟨(R Z1948 u46 46),(R Z7040 u74 74),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u63 (R u57 Z3019 57) 63),(R Z4500 u117 117)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4972,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u121 Z1274 121),(R Z5789 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2256,(R (R Z7256 u28 28) u55 55),Z2256,Z2256⟩,Z3611⟩,⟨⟨(R u12 Z453 12),Z5252,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u1 Z1666 1),(R Z6743 u74 74),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2489,(R Z7578 u28 28),Z2489,Z2489⟩,Z3831⟩,⟨⟨(R u71 Z740 71),(R Z5475 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1831,Z6874,Z1831,Z1831⟩,⟨(R Z2713 u120 120),(R Z7761 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z4323⟩,⟨⟨(R u20 Z989 20),Z5665,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u71 Z2013 71),(R Z7073 u74 74),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3093 u28 28) u64 64),Z4582⟩⟩,⟨⟨⟨Z294,Z5014,Z294,Z294⟩,⟨Z1372,Z5818,Z1372,Z1372⟩,⟨Z2295,(R Z7292 u55 55),Z2295,Z2295⟩,Z3689⟩,⟨⟨(R u12 Z553 12),Z5275,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1729,Z6767,Z1729,Z1729⟩,⟨Z2576,Z7616,Z2576,Z2576⟩,Z3876⟩,⟨⟨(R u1 Z814 1),(R Z5504 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1854,(R Z6907 u28 28),Z1854,Z1854⟩,⟨(R u62 Z2789 62),Z7825,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4352⟩,⟨⟨Z1076,Z5693,Z1076,Z1076⟩,⟨(R u56 Z2050 56),(R (R Z7135 u28 28) u74 74),(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z3319,Z4643⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4655,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1082,(R Z5708 u107 107),Z1082,Z1082⟩,⟨Z2078,(R Z7156 u74 74),Z2078,Z2078⟩,Z3337⟩,⟨⟨(R u7 Z317 7),(R Z5021 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1390,Z5826,Z1390,Z1390⟩,⟨(R (R Z2320 u46 46) u61 61),Z7320,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3708⟩,⟨⟨(R u12 Z564 12),(R (R Z5281 u107 107) u117 117),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1738,Z6785,Z1738,Z1738⟩,⟨Z2602,(R Z7629 u55 55),Z2602,Z2602⟩,Z3881⟩,⟨⟨(R u65 Z840 65),Z5526,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1859,Z6919,Z1859,Z1859⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7841 u55 55),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z4376⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4716 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1135 7),(R Z5734 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2157 u46 46),Z7197,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3434⟩,⟨⟨(R u7 Z335 7),Z5045,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6089,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2401,(R Z7448 u28 28),Z2401,Z2401⟩,Z3758⟩,⟨⟨Z647,Z5420,Z647,Z647⟩,⟨Z1763,Z6813,Z1763,Z1763⟩,⟨Z2649,Z7708,Z2649,Z2649⟩,Z4080⟩,⟨⟨(R u90 Z908 90),(R Z5552 u107 107),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1920 u117 117),Z6988,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z2955 121),Z4470⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4956,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5764 u117 117),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2245,Z7245,Z2245,Z2245⟩,Z3572⟩,⟨⟨(R u71 Z370 71),(R Z5226 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1605 u127 127),(R Z6731 u74 74),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7515,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3801⟩,⟨⟨(R u7 Z710 7),Z5459,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1820,(R Z6846 u28 28),Z1820,Z1820⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z7744 u28 28),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z4216⟩,⟨⟨(R Z968 u84 84),(R Z5577 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u110 Z1965 110),(R Z7050 u74 74),(R u110 Z1965 110),(R u110 Z1965 110)⟩,(R u63 (R u57 Z3030 57) 63),Z4528⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4991,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u90 Z1316 90),(R Z5796 u107 107),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u12 Z2261 12),Z7268,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3635⟩,⟨⟨(R u12 Z500 12),Z5261,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u65 Z1695 65),Z6749,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2505 u128 128),(R Z7589 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3859⟩,⟨⟨(R u71 Z749 71),Z5482,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1837,Z6881,Z1837,Z1837⟩,⟨(R (R Z2740 u55 55) u61 61),(R Z7766 u28 28),(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩,Z4332⟩,⟨⟨Z1032,(R Z5673 u107 107),Z1032,Z1032⟩,⟨(R u71 Z2022 71),(R Z7079 u74 74),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3118 u122 122) u128 128),(R Z4600 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4666,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1099,(R Z5713 u117 117),Z1099,Z1099⟩,⟨(R Z2082 u120 120),(R Z7167 u74 74),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3373⟩,⟨⟨(R u71 Z321 71),(R (R Z5025 u107 107) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z5841,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R Z2347 u125 125),Z7334,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3715⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5288 u117 117),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1746,Z6790,Z1746,Z1746⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7647 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3885⟩,⟨⟨(R u65 Z853 65),(R Z5533 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1864,Z6934,Z1864,Z1864⟩,⟨(R (R u56 (R Z2899 u55 55) 56) u64 64),(R Z7851 u55 55),(R (R u56 (R Z2899 u55 55) 56) u64 64),(R (R u56 (R Z2899 u55 55) 56) u64 64)⟩,(R Z4388 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4926,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1158 71),Z5741,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2162 u46 46),(R Z7205 u28 28),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3447⟩,⟨⟨(R u7 Z341 7),Z5208,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 Z1510 62),Z6437,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u63 Z2409 63),(R (R Z7452 u28 28) u55 55),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3763⟩,⟨⟨Z652,Z5425,Z652,Z652⟩,⟨Z1787,(R Z6829 u28 28),Z1787,Z1787⟩,⟨Z2663,Z7723,Z2663,Z2663⟩,Z4100⟩,⟨⟨Z917,(R Z5557 u107 107),Z917,Z917⟩,⟨Z1924,(R Z6999 u28 28),Z1924,Z1924⟩,(R u121 Z2962 121),Z4482⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4962 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5770 u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u12 Z2249 12),(R Z7249 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3589⟩,⟨⟨(R u1 Z401 1),Z5230,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u96 Z1649 96),(R Z6735 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7522 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3808⟩,⟨⟨(R u7 Z719 7),Z5466,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1824,Z6858,Z1824,Z1824⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z7751 u28 28),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,(R Z4239 u117 117)⟩,⟨⟨(R u20 Z974 20),(R Z5654 u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u7 Z1984 7),(R Z7056 u74 74),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3034 57),Z4547⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4996,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z5802 u107 107),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2282,Z7278,Z2282,Z2282⟩,Z3647⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5266,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u65 Z1704 65),(R Z6754 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),(R Z7593 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3863⟩,⟨⟨(R u12 Z776 12),Z5488,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1846,(R Z6886 u74 74),Z1846,Z1846⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z7796 u55 55),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z4339⟩,⟨⟨Z1051,(R Z5678 u107 107),Z1051,Z1051⟩,⟨(R u56 Z2033 56),(R Z7100 u74 74),(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u62 Z3192 62),(R Z4614 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4676,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1103,(R Z5720 u107 107),Z1103,Z1103⟩,⟨(R u57 Z2095 57),(R (R Z7172 u55 55) u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3380⟩,⟨⟨(R u71 Z326 71),Z5031,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1447,(R Z5853 u117 117),Z1447,Z1447⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7365,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3733⟩,⟨⟨Z620,(R Z5294 u117 117),Z620,Z620⟩,⟨Z1754,Z6800,Z1754,Z1754⟩,⟨Z2629,Z7678,Z2629,Z2629⟩,Z4056⟩,⟨⟨Z864,(R Z5538 u117 117),Z864,Z864⟩,⟨Z1868,Z6942,Z1868,Z1868⟩,(R u57 Z2935 57),Z4399⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4930,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1167 71),(R Z5753 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,Z7222,Z2198,Z2198⟩,Z3501⟩,⟨⟨(R u71 Z362 71),Z5215,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u63 Z1566 63),(R Z6557 u28 28),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 Z2418 63),Z7490,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3778⟩,⟨⟨Z663,Z5444,Z663,Z663⟩,⟨Z1794,Z6837,Z1794,Z1794⟩,⟨(R u56 Z2667 56),(R Z7734 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z4114⟩,⟨⟨(R u20 Z924 20),(R Z5562 u117 117),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1936,(R Z7035 u55 55),Z1936,Z1936⟩,(R u62 (R u57 Z2970 57) 62),Z4491⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4969,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5779 u117 117),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2253,(R Z7253 u28 28),Z2253,Z2253⟩,Z3598⟩,⟨⟨(R u65 Z428 65),(R Z5249 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z6740 u74 74),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u110 Z2484 110),(R Z7566 u55 55),(R u110 Z2484 110),(R u110 Z2484 110)⟩,Z3828⟩,⟨⟨(R u71 Z733 71),Z5471,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1828,Z6865,Z1828,Z1828⟩,⟨Z2695,(R Z7757 u28 28),Z2695,Z2695⟩,Z4316⟩,⟨⟨(R u20 Z982 20),Z5661,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1995 7),(R Z7069 u74 74),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3069 u107 107) u127 127),Z4570⟩⟩,⟨⟨⟨Z269,Z5006,Z269,Z269⟩,⟨(R Z1364 u28 28),(R Z5809 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2292 u76 76) u107 107),Z7288,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3666⟩,⟨⟨(R u12 Z548 12),Z5271,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1723,Z6760,Z1723,Z1723⟩,⟨(R u121 Z2542 121),Z7608,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3873⟩,⟨⟨(R u96 Z800 96),(R Z5495 u117 117),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1851,(R Z6897 u74 74),Z1851,Z1851⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7808,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z4346⟩,⟨⟨(R Z1073 u117 117),Z5685,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u56 Z2044 56),(R (R Z7132 u28 28) u74 74),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4631⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4695 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5726,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2128 121),Z7183,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3386⟩,⟨⟨(R u71 Z330 71),Z5037,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1461,(R Z5957 u74 74),Z1461,Z1461⟩,⟨(R u126 (R u110 Z2391 110) 126),Z7442,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3739⟩,⟨⟨Z635,(R Z5303 u117 117),Z635,Z635⟩,⟨Z1759,(R Z6805 u55 55),Z1759,Z1759⟩,⟨Z2644,(R Z7691 u28 28),Z2644,Z2644⟩,Z4068⟩,⟨⟨(R u90 Z895 90),Z5544,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1885,Z6965,Z1885,Z1885⟩,(R u57 Z2945 57),(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4935,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1174 71),(R (R Z5757 u107 107) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2212,(R Z7228 u28 28),Z2212,Z2212⟩,Z3524⟩,⟨⟨(R u71 Z366 71),Z5220,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 Z1580 96),(R Z6697 u55 55),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2449 u107 107),Z7499,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3784⟩,⟨⟨(R Z676 u46 46),Z5452,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1816 u107 107),(R Z6842 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z7739 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z4197⟩,⟨⟨Z961,(R Z5568 u117 117),Z961,Z961⟩,⟨(R u110 Z1955 110),(R Z7042 u74 74),(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R u57 Z3020 57),Z4506⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4973,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u121 Z1276 121),(R Z5790 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2257 12),Z7258,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3613⟩,⟨⟨Z493,(R Z5254 u117 117),Z493,Z493⟩,⟨(R u1 Z1672 1),(R Z6744 u74 74),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u110 Z2491 110),Z7581,(R u110 Z2491 110),(R u110 Z2491 110)⟩,Z3833⟩,⟨⟨(R u71 Z742 71),(R Z5476 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1833,Z6876,Z1833,Z1833⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z7762 u28 28) u55 55),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z4326⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z5666,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u71 Z2016 71),(R Z7075 u74 74),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3094 u28 28) u64 64),Z4583⟩⟩,⟨⟨⟨Z295,Z5015,Z295,Z295⟩,⟨Z1373,(R Z5819 u117 117),Z1373,Z1373⟩,⟨Z2310,Z7294,Z2310,Z2310⟩,Z3690⟩,⟨⟨(R u12 Z555 12),(R Z5277 u107 107),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1732,Z6770,Z1732,Z1732⟩,⟨Z2581,(R Z7622 u55 55),Z2581,Z2581⟩,Z3877⟩,⟨⟨(R u1 Z817 1),Z5521,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1855,Z6909,Z1855,Z1855⟩,⟨(R u62 Z2790 62),Z7828,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4356 u117 117)⟩,⟨⟨Z1077,(R Z5694 u117 117),Z1077,Z1077⟩,⟨Z2052,(R Z7145 u74 74),Z2052,Z2052⟩,Z3321,Z4644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21080 ok21080)
