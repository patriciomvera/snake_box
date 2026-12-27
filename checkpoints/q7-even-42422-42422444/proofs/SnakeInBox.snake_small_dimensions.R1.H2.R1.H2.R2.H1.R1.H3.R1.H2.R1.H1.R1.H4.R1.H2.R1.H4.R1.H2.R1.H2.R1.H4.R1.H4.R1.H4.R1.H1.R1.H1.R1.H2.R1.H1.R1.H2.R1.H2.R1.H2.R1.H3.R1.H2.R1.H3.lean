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
private def s33243 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 8560181059691454447664) (lf 90117)) (node (lf 12013838499) (lf 9150566939844758159404) (lf 12013838499) (lf 12013838499)) (node (lf 44535120437257) (lf 101165808132128) (lf 44535120437257) (lf 44535120437257)) (node (lf 9445746397716005126304) (lf 693636807732150292) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 109960827576452) (lf 918834388870463542) (lf 109960827576452) (lf 109960827576452)) (node (lf 90673421238059478307602444) (lf 8265096210403906191418) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886871693) (lf 1130517868967493702) (lf 130305886871693) (lf 130305886871693)) (node (lf 892973) (lf 1044946171204288532) (lf 892973) (lf 892973))) (node (node (lf 14027202705) (lf 1026940571136852058) (lf 14027202705) (lf 14027202705)) (node (lf 135801968320663) (lf 123158993305676) (lf 135801968320663) (lf 135801968320663)) (node (lf 990910679573217476) (lf 828750301493461000) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 892989) (lf 828750302701420570) (lf 892989) (lf 892989))) (node (node (lf 18143888236565) (lf 9150503880653881835548) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 1130496974085505032) (lf 13624729795) (lf 13624729795)) (node (lf 9224371956382669815962) (lf 8560226073697495678984) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195179) (lf 8560081973902582349860) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1138823) (lf 3424633) (lf 1044942878038360132) (lf 1138823)) (node (lf 1026915284114751620) (lf 9150422830154240180278) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125705) (lf 1130512369127571492) (lf 119310502125705) (lf 119310502125705)) (node (lf 107598678058756990325784612) (lf 909811792090447892) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 112710479126669) (lf 102263641784378) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702699) (lf 125356808634426) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 6493884492663606050824) (lf 14966989007) (lf 14966989007)) (node (lf 974931) (lf 7969714098252183502870) (lf 974931) (lf 974931))) (node (node (lf 10182981046450943836164) (lf 136354877988984) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11584834534455804051482) (lf 123159530176596) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332287348821) (lf 6272640657369000624136) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105569) (lf 909828290133966874) (lf 2105569) (lf 2105569))) (node (node (lf 87971467575436) (lf 9150566931048665137180) (lf 87971467575436) (lf 87971467575436)) (node (lf 112713432342723) (lf 1130493675819008012) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101305045) (lf 936825693675880460) (lf 15101305045) (lf 15101305045)) (node (lf 3309885) (lf 7969786164642314584102) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1409392645) (lf 3408255) (lf 7969930296323065118788) (lf 1409392645)) (node (lf 7046750217) (lf 8412670160794827784246) (lf 7046750217) (lf 7046750217)) (node (lf 8560262142083443753096) (lf 1130507971483648042) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 135805324288167) (lf 792723697592205332) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1433745) (lf 13422878792) (lf 1433745) (lf 1433745)) (node (lf 1532083) (lf 1008916274136924232) (lf 1532083) (lf 1532083)) (node (lf 114912724066449) (lf 891787497707831304) (lf 114912724066449) (lf 114912724066449)) (node (lf 1126035161941164210) (lf 8191120063133374562326) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 5972959255) (lf 6863008536317934354460) (lf 5972959255) (lf 5972959255)) (node (lf 1432179320012849182) (lf 1884246) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 66526963769417) (lf 7453277314084833198088) (lf 66526963769417) (lf 66526963769417)) (node (lf 3383707) (lf 8560081971703559094304) (lf 3383707) (lf 3383707))) (node (node (lf 10805829787) (lf 7527109346167288709164) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172896167502018) (lf 138001997414420) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123160269373646) (lf 7010456379322219577356) (lf 123160269373646) (lf 123160269373646)) (node (lf 3408201) (lf 8560181054193896308774) (lf 3408201) (lf 3408201)))) (node (node (node (lf 581639) (lf 1008892087766876188) (lf 581639) (lf 581639)) (node (lf 6862972516324592599178) (lf 9150611981338590085174) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921925) (lf 138001998348358) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121032777) (lf 104465953177620) (lf 8121032777) (lf 8121032777))) (node (node (lf 5435957261) (lf 1026937272601968724) (lf 5435957261) (lf 5435957261)) (node (lf 65424633159703) (lf 954875276960628812) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916739) (lf 7674521149379438624776) (lf 14295916739) (lf 14295916739)) (node (lf 13872496543863466164312) (lf 7453340372176197894166) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 85232590831888008332066826) (lf 1035930179346055196) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140750240546992) (lf 136354743648356) (lf 140750240546992) (lf 140750240546992)) (node (lf 52233044189211) (lf 8560145008904202862600) (lf 52233044189211) (lf 52233044189211)) (node (lf 3277079) (lf 6494001601647080685604) (lf 3277079) (lf 3277079))) (node (node (lf 15100813471) (lf 8043699245025388494892) (lf 15100813471) (lf 15100813471)) (node (lf 1035937878814244998) (lf 972859990736568342) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 123710025212121) (lf 7453250294686092181516) (lf 123710025212121) (lf 123710025212121)) (node (lf 3490133) (lf 7674755355251759988778) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548871) (lf 3424613) (lf 8191327243009885143088) (lf 548871)) (node (lf 15235080355) (lf 125355869110316) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852041) (lf 1130512368859136032) (lf 48933703852041) (lf 48933703852041)) (node (lf 6778806307) (lf 792716001010696212) (lf 6778806307) (lf 6778806307))) (node (node (lf 352267) (lf 981884783653765174) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 1026922976333447226) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 999910175803162698) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906676941) (lf 1044953867785797652) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812111379) (lf 1117012563684425818) (lf 1812111379) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 136353133035596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120960776315076) (lf 7674566185375712411656) (lf 120960776315076) (lf 120960776315076)) (node (lf 2056429) (lf 8560009910810986151962) (lf 2056429) (lf 2056429))) (node (node (lf 15944730714125) (lf 8412670146501176623132) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 1130507969201946632) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241869901) (lf 675616911396077580) (lf 6241869901) (lf 6241869901)) (node (lf 3326251) (lf 999900283352629284) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1204363) (lf 3539321) (lf 936859785516154954) (lf 1204363)) (node (lf 127005875298467) (lf 8043681236124437119030) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912455598217) (lf 1130496976098770982) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307497681061) (lf 1044919782924828692) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 112711552835717) (lf 126456320548922) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226795) (lf 8043699260418551283784) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 7453115184498247565320) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 7453223278585886048278) (lf 679987) (lf 679987))) (node (node (lf 5838725143) (lf 16644137080) (lf 5838725143) (lf 5838725143)) (node (lf 105015911211163) (lf 136353669906516) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287348809) (lf 7453232278088559411208) (lf 53332287348809) (lf 53332287348809)) (node (lf 3219847) (lf 7453340374375221149722) (lf 3219847) (lf 3219847))) (node (node (lf 120957017759884) (lf 9150593952646429409308) (lf 120957017759884) (lf 120957017759884)) (node (lf 125907840311491) (lf 1130507969470382092) (lf 125907840311491) (lf 125907840311491)) (node (lf 14832803997) (lf 5682272791614206427148) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 882806693175001126) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 819740903148535836) (lf 7969930297422576746566) (lf 4630683653)) (node (lf 7046832137) (lf 1008906378532274230) (lf 7046832137) (lf 7046832137)) (node (lf 1486229663507824650) (lf 1130517867088445482) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 1108013067185963206) (lf 101166210138132) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 1695883) (lf 112159246434380) (lf 1695883) (lf 1695883)) (node (lf 12282388643) (lf 8265123239698251857992) (lf 12282388643) (lf 12282388643)) (node (lf 8265082710607389065360) (lf 999873890375335944) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023543) (lf 7969786155846221561878) (lf 2023543) (lf 2023543))) (node (node (lf 5972860937) (lf 8043600157037493141532) (lf 5972860937) (lf 5972860937)) (node (lf 12819292335) (lf 123159932829786) (lf 12819292335) (lf 12819292335)) (node (lf 123709622493385) (lf 8560081958509419560968) (lf 123709622493385) (lf 123709622493385)) (node (lf 3260685) (lf 936849888300892192) (lf 3260685) (lf 3260685))) (node (node (lf 10671579287) (lf 8264979109117012951084) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 1130491477466808342) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123160269275294) (lf 828750301761896460) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260747) (lf 8560262118987189125158) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1630343) (lf 10470121500) (lf 1630343) (lf 1630343)) (node (lf 837765199679471754) (lf 8043681238323460374586) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 42336231399437) (lf 138003206307928) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835916005) (lf 118759604551700) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3288604689) (lf 14228217940) (lf 3288604689) (lf 3288604689)) (node (lf 11437512780695877238806) (lf 1035944476218654796) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 981901281160872082) (lf 5903651732698609958920) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 136905775456473) (lf 7969876227838769135638) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 102815008792731) (lf 900805693153017884) (lf 102815008792731) (lf 102815008792731)) (node (lf 1597507) (lf 137999716098084) (lf 1597507) (lf 1597507)) (node (lf 50033349713947) (lf 7969876220142187741192) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195163) (lf 7674593222366639472676) (lf 3195163) (lf 3195163))) (node (node (lf 15100813457) (lf 8043735273822407524396) (lf 15100813457) (lf 15100813457)) (node (lf 44535120453701) (lf 1130493676758532122) (lf 44535120453701) (lf 44535120453701)) (node (lf 141302345490641) (lf 7969786150348663422988) (lf 141302345490641) (lf 141302345490641)) (node (lf 3490135) (lf 891813893100847152) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548883) (lf 3441009) (lf 936853188446388286) (lf 548883)) (node (lf 6778363941) (lf 7527109351664846848054) (lf 6778363941) (lf 6778363941)) (node (lf 114912455614661) (lf 999887086058979360) (lf 114912455614661) (lf 114912455614661)) (node (lf 15504007363) (lf 972859988789870612) (lf 15504007363) (lf 15504007363))) (node (node (lf 1400971) (lf 12214919222) (lf 1400971) (lf 1400971)) (node (lf 130304007577765) (lf 8412697184591615311930) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 1130525566220091472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893033) (lf 7453178242589612261398) (lf 893033) (lf 893033))) (node (node (lf 10403111059) (lf 1117015861950873696) (lf 10403111059) (lf 10403111059)) (node (lf 16711622839) (lf 14227783764) (lf 16711622839) (lf 16711622839)) (node (lf 47834326425623) (lf 6125057697579801018376) (lf 47834326425623) (lf 47834326425623)) (node (lf 1941725) (lf 6272640667264605274138) (lf 1941725) (lf 1941725))) (node (node (lf 51129505521685) (lf 1008892084881113116) (lf 51129505521685) (lf 51129505521685)) (node (lf 55531042054213) (lf 1130517864806744072) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510321693) (lf 747674506507747340) (lf 6510321693) (lf 6510321693)) (node (lf 3359031) (lf 8560262117887677497380) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 3391869) (lf 999913478834339920) (lf 1597587)) (node (lf 1035927981061849222) (lf 7822338321638029361206) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668971721) (lf 1130511269750145062) (lf 128107668971721) (lf 128107668971721)) (node (lf 130307497435301) (lf 101165807435796) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7527046280383705464964) (lf 1116994970222804999) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 401453) (lf 9150503904843137646664) (lf 401453) (lf 401453)) (node (lf 6510223433) (lf 693629111150739464) (lf 6510223433) (lf 6510223433)) (node (lf 2023635) (lf 6494001593950499291158) (lf 2023635) (lf 2023635))) (node (node (lf 86871553228934) (lf 7822194192156302082076) (lf 86871553228934) (lf 86871553228934)) (node (lf 1126002723126591642) (lf 14630469718) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 5973401673) (lf 8560036922513145774088) (lf 5973401673) (lf 5973401673)) (node (lf 3293443) (lf 8560027928508030550048) (lf 3293443) (lf 3293443))) (node (node (lf 4228128799) (lf 6863008545114027376684) (lf 4228128799) (lf 4228128799)) (node (lf 112713432342661) (lf 1130525561656688652) (lf 112713432342661) (lf 112713432342661)) (node (lf 53332690034775) (lf 7674521151578461880332) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227973) (lf 972878685722574886) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221568645) (lf 900805696441352220) (lf 8560262138778398425162) (lf 13221568645)) (node (lf 1400875) (lf 8412697182392592056374) (lf 1400875) (lf 1400875)) (node (lf 120410416455883) (lf 1130511270421233712) (lf 120410416455883) (lf 120410416455883)) (node (lf 1108013067185733798) (lf 972868784883023892) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1433759) (lf 13690830859) (lf 1433759) (lf 1433759)) (node (lf 12416606373) (lf 123158724870216) (lf 12416606373) (lf 12416606373)) (node (lf 1008921229187940496) (lf 6051207670890045292552) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974935) (lf 882806692101259286) (lf 974935) (lf 974935))) (node (node (lf 1261056276323024904) (lf 9150404801462079504412) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 12819308705) (lf 9150612001129799385178) (lf 12819308705) (lf 12819308705)) (node (lf 1117015867454554312) (lf 909828288926007304) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211535) (lf 7453340377673756033056) (lf 3211535) (lf 3211535))) (node (node (lf 14966579351) (lf 9150422824656682041388) (lf 14966579351) (lf 14966579351)) (node (lf 1468213065706651654) (lf 1130500273559961622) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 53332690018385) (lf 8560009903114404757516) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178833) (lf 8560081977201117233194) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4899086345) (lf 954857684640038923) (lf 4899086345) (lf 4899086345)) (node (lf 59926672416811) (lf 7822338323837052616762) (lf 59926672416811) (lf 59926672416811)) (node (lf 51132458639373) (lf 1130512370872401982) (lf 51132458639373) (lf 51132458639373)) (node (lf 1117020816129425608) (lf 891820483057057812) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10805715085) (lf 123154362794070) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091751) (lf 1026932871938097228) (lf 105015777091751) (lf 105015777091751)) (node (lf 51132995510293) (lf 7231817306008113594376) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153058410315186392) (lf 7674755344256643710998) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 120409073901723) (lf 9150485866255372320796) (lf 120409073901723) (lf 120409073901723)) (node (lf 5570617411) (lf 74774642589704) (lf 5570617411) (lf 5570617411)) (node (lf 12765570287405265141786) (lf 7674737322161552801800) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178785) (lf 6494019616045590200356) (lf 3178785) (lf 3178785))) (node (node (lf 2885984291) (lf 9150539918246993887276) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852103) (lf 1130500273828397082) (lf 48933703852103) (lf 48933703852103)) (node (lf 123709890896033) (lf 999900281742016524) (lf 123709890896033) (lf 123709890896033)) (node (lf 3490139) (lf 1044936280431722544) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 891820490707484740) (lf 1138821)) (node (lf 11611185285) (lf 8264979114614571089974) (lf 11611185285) (lf 11611185285)) (node (lf 119311039013063) (lf 1130500274499485732) (lf 119311039013063) (lf 119311039013063)) (node (lf 55531981545509) (lf 747682203089190932) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 80999653353768227677749252) (lf 918836587625283642) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693907620) (lf 8412724206189379584058) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854107422429315212) (lf 5534653800828964536328) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 663601) (lf 7231844335302459260950) (lf 663601) (lf 663601))) (node (node (lf 14161240211) (lf 1117018060974129252) (lf 14161240211) (lf 14161240211)) (node (lf 33539064422427) (lf 119860995244116) (lf 33539064422427) (lf 33539064422427)) (node (lf 103367511432038939215151126) (lf 7674584199774221926408) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 778303) (lf 828755800259641370) (lf 778303) (lf 778303))) (node (node (lf 51129237020685) (lf 8265123215508996046876) (lf 51129237020685) (lf 51129237020685)) (node (lf 97926090784102505085681668) (lf 137998104690700) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101305051) (lf 855760899175251980) (lf 15101305051) (lf 15101305051)) (node (lf 3359035) (lf 7453250308979743342630) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3506557) (lf 7969930293024530235454) (lf 872488965)) (node (lf 2617548809) (lf 1035940076695683126) (lf 2617548809) (lf 2617548809)) (node (lf 8560262142083443769540) (lf 1130525563401519142) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1062975421309026468) (lf 972865486348091412) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1215988393138274310) (lf 109960223178824) (lf 1215988393138274310) (lf 1215988393138274310)) (node (lf 97318457409680) (lf 8412670170690432434248) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912858317001) (lf 792708304429285384) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056371) (lf 7969741119849947774998) (lf 2056371) (lf 2056371))) (node (node (lf 2214780949) (lf 8412490002516081475612) (lf 2214780949) (lf 2214780949)) (node (lf 1423171021246398492) (lf 15033172054) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 6510288981) (lf 7969759126551875895304) (lf 6510288981) (lf 6510288981)) (node (lf 3449251) (lf 8560036935707285307424) (lf 3449251) (lf 3449251))) (node (node (lf 6375596059) (lf 8264961094718503436332) (lf 6375596059) (lf 6375596059)) (node (lf 125908377247941) (lf 137999849668628) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376087639) (lf 6125012663782550487052) (lf 6376087639) (lf 6376087639)) (node (lf 3227975) (lf 8560145025396877279270) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 918820095219302428) (lf 1105927) (lf 1105927)) (node (lf 1342104577679573002) (lf 1035951071812124726) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 981897982156300426) (lf 1130522265537675312) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7047258185) (lf 909823886718533652) (lf 7047258185) (lf 7047258185))) (node (node (lf 1187857) (lf 116557561380948) (lf 1187857) (lf 1187857)) (node (lf 1507492) (lf 9150611991234194735176) (lf 1507492) (lf 1507492)) (node (lf 5704933443) (lf 7010438362724686807048) (lf 5704933443) (lf 5704933443)) (node (lf 16712130743) (lf 972878684648833046) (lf 16712130743) (lf 16712130743))) (node (node (lf 50031738724379) (lf 837755298369716252) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416589985) (lf 15436873824) (lf 12416589985) (lf 12416589985)) (node (lf 136354476007624) (lf 1044936277747367944) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326223) (lf 7969930276531855818784) (lf 3326223) (lf 3326223))) (node (node (lf 6509830173) (lf 109962706092076) (lf 6509830173) (lf 6509830173)) (node (lf 127007083520195) (lf 1130511268676403222) (lf 127007083520195) (lf 127007083520195)) (node (lf 12986944728738600517712) (lf 6494001588452941152268) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375445) (lf 999900283755282474) (lf 3375445) (lf 3375445)))) (node (node (node (lf 900799099506311300) (lf 11543863340) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055082509) (lf 8412634134196832010298) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 1130525565012131902) (lf 114912724082829) (lf 114912724082829)) (node (lf 136355080077512) (lf 936857579513495572) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 11879456905) (lf 1106006) (lf 11879456905) (lf 11879456905)) (node (lf 105015642841255) (lf 119860458373196) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726246480931749908) (lf 8191047997842755108872) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153058409375531192) (lf 8560262110191096102934) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 8043618172539944263818) (lf 8265060165114212745244) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13356277955) (lf 1130488177992351752) (lf 13356277955) (lf 13356277955)) (node (lf 9224371956933029675210) (lf 7674755336560062316552) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227943) (lf 7010555471708161441828) (lf 3227943) (lf 3227943))) (node (node (lf 3422904355) (lf 11543429164) (lf 3422904355) (lf 3422904355)) (node (lf 48933166964745) (lf 1130493677161185312) (lf 48933166964745) (lf 48933166964745)) (node (lf 141302345375905) (lf 7969903243938975268876) (lf 141302345375905) (lf 141302345375905)) (node (lf 3375457) (lf 7453367408067613327408) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 155653) (lf 3539297) (lf 7674755358550294872112) (lf 155653)) (node (lf 15235063971) (lf 8412724198492798189612) (lf 15235063971) (lf 15235063971)) (node (lf 48933166948361) (lf 138001058627616) (lf 48933166948361) (lf 48933166948361)) (node (lf 9445746397715736690848) (lf 720658405899026452) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 1138699) (lf 954863185621057590) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 8412670162993851039802) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301381) (lf 999907976779907142) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693645) (lf 972891874627551252) (lf 7315693645) (lf 7315693645))) (node (node (lf 7674638256168252833928) (lf 14630469639) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7010591510958326464662) (lf 1035953272311808076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120960776315090) (lf 7231844327605877866504) (lf 120960776315090) (lf 120960776315090)) (node (lf 761917) (lf 7010483408616565243930) (lf 761917) (lf 761917))) (node (node (lf 18143888236557) (lf 954848888681562140) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 1130500272620437512) (lf 14161600707) (lf 14161600707)) (node (lf 1810525) (lf 8191327221019652587528) (lf 1810525) (lf 1810525)) (node (lf 3244331) (lf 855785095276511268) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204359) (lf 3449251) (lf 936857586492899398) (lf 1204359)) (node (lf 1368103) (lf 7527172402059630149686) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 1130514568150859812) (lf 128106595147913) (lf 128106595147913)) (node (lf 107598678076773038304034852) (lf 936833390257324052) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 112711552868493) (lf 981886982677020730) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702695) (lf 15436562490) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 828739306377019400) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 8191075027137100775446) (lf 974899) (lf 974899))) (node (node (lf 1237015) (lf 136354878021752) (lf 1237015) (lf 1237015)) (node (lf 11584825526706189451290) (lf 9150593983432754987092) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 48934106603593) (lf 6494001586253917896712) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162371) (lf 936849887898239002) (lf 3162371) (lf 3162371))) (node (node (lf 120957017759898) (lf 8412724189696705167388) (lf 120957017759898) (lf 120957017759898)) (node (lf 117111478853827) (lf 1130494775330652172) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101305037) (lf 972854491231715340) (lf 15101305037) (lf 15101305037)) (node (lf 3211583) (lf 8191147093527231856678) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2483134469) (lf 3441023) (lf 8560226106682844512324) (lf 2483134469)) (node (lf 3288637449) (lf 1035944474742259766) (lf 3288637449) (lf 3288637449)) (node (lf 1663051) (lf 1130511270018580522) (lf 1663051) (lf 1663051)) (node (lf 128108608413863) (lf 891802890870751252) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1695889) (lf 13422911560) (lf 1695889) (lf 1695889)) (node (lf 1466531) (lf 1026930672914841672) (lf 1466531) (lf 1466531)) (node (lf 123709085556881) (lf 909801896485748744) (lf 123709085556881) (lf 123709085556881)) (node (lf 991349) (lf 828759098526138390) (lf 991349) (lf 991349))) (node (node (lf 5972877321) (lf 7379517370382741323804) (lf 5972877321) (lf 5972877321)) (node (lf 12819325111) (lf 16643981398) (lf 12819325111) (lf 12819325111)) (node (lf 6510288969) (lf 7674638242969750470664) (lf 6510288969) (lf 6510288969)) (node (lf 3178765) (lf 882806692772347936) (lf 3178765) (lf 3178765))) (node (node (lf 10805829783) (lf 7822257251347178405932) (lf 10805829783) (lf 10805829783)) (node (lf 7822338331541218279556) (lf 114357061681172) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1008928926708908190) (lf 7453178237092054122508) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457353) (lf 7969930279830390702118) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122439) (lf 126454307282972) (lf 1122439) (lf 1122439)) (node (lf 783720904639398026) (lf 15436529718) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 51132727140427) (lf 138002266783818) (lf 51132727140427) (lf 51132727140427)) (node (lf 991337) (lf 108863999754260) (lf 991337) (lf 991337))) (node (node (lf 2214731785) (lf 126458065379412) (lf 2214731785) (lf 2214731785)) (node (lf 11437260579116744491030) (lf 8043735291414593568844) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14295916691) (lf 7969669054559328321544) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583272) (lf 7305793441184017317910) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 85232590957989897477251082) (lf 102265050841116) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 140750240546976) (lf 16644882552) (lf 140750240546976) (lf 140750240546976)) (node (lf 51133398212635) (lf 7305793433487435923464) (lf 51133398212635) (lf 51133398212635)) (node (lf 3424537) (lf 828753601907441700) (lf 3424537) (lf 3424537))) (node (node (lf 10805813393) (lf 8265060173910305767468) (lf 10805813393) (lf 10805813393)) (node (lf 1035941177416278150) (lf 1130525562327777302) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 123710025212113) (lf 7969759128750899150860) (lf 123710025212113) (lf 123710025212113)) (node (lf 3539285) (lf 7969903260431649685546) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 155659) (lf 3457381) (lf 8560262124484747264048) (lf 155659)) (node (lf 12013887651) (lf 15436447788) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874249) (lf 1130514567882424352) (lf 57729796874249) (lf 57729796874249)) (node (lf 15504023779) (lf 101165136265236) (lf 15504023779) (lf 15504023779))) (node (node (lf 614411) (lf 1008906381149601846) (lf 614411) (lf 614411)) (node (lf 130303739125925) (lf 12482953274) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323533) (lf 1130525565817438282) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676909) (lf 5903651740395191353366) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 126458870685792) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 981901273039814740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232775721031) (lf 7969714090555602108424) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056413) (lf 6272631660065350516762) (lf 2056413) (lf 2056413))) (node (node (lf 51129237069837) (lf 1035944472997429276) (lf 51129237069837) (lf 51129237069837)) (node (lf 1613893) (lf 1130511267736879112) (lf 1613893) (lf 1613893)) (node (lf 6241869853) (lf 693631310173995020) (lf 6241869853) (lf 6241869853)) (node (lf 3391789) (lf 1044936279626416164) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335435) (lf 3187075) (lf 972888582535184458) (lf 1335435)) (node (lf 127005875364007) (lf 8412616117599299239990) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906181) (lf 1130500274633703462) (lf 128107668906181) (lf 128107668906181)) (node (lf 130307766132933) (lf 738678302235164692) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 112711552966797) (lf 12482723847) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226791) (lf 8265060189303468556360) (lf 12819226791) (lf 12819226791)) (node (lf 53331750395977) (lf 7674476113383164837896) (lf 53331750395977) (lf 53331750395977)) (node (lf 13651122103079349665842) (lf 7674584207470803320854) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5838921751) (lf 6715389547731715719196) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998078634) (lf 1008926169741606998) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66526963769431) (lf 7674593206973476683784) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227907) (lf 6125057710773940551712) (lf 3227907) (lf 3227907))) (node (node (lf 1302559) (lf 125354795368476) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 1130511268005314572) (lf 125908377182403) (lf 125908377182403)) (node (lf 14832738461) (lf 828744804203675660) (lf 14832738461) (lf 14832738461)) (node (lf 3547567) (lf 891813892429758502) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 819740903416971292) (lf 8560226107782356140102) (lf 4630814725)) (node (lf 1333122667527847972) (lf 1026920777310191670) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1486237360156401674) (lf 1130525563669954602) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1108013067185963174) (lf 891803990382395412) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1302663) (lf 981896878281670732) (lf 1302663) (lf 1302663)) (node (lf 12282388627) (lf 8412697192288196706376) (lf 12282388627) (lf 12282388627)) (node (lf 941365585509941392) (lf 1044909887320129544) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 991351) (lf 8191147084731138834454) (lf 991351) (lf 991351))) (node (node (lf 5972959241) (lf 8412535038512355262492) (lf 5972959241) (lf 5972959241)) (node (lf 12819292319) (lf 9150593986731289870426) (lf 12819292319) (lf 12819292319)) (node (lf 136904298930389) (lf 855785093397463048) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293453) (lf 972878685319921696) (lf 3293453) (lf 3293453))) (node (node (lf 12819095707) (lf 8412553061706957799468) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167501956) (lf 1130493676490096662) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 122610177917086) (lf 7010483400919983849484) (lf 122610177917086) (lf 122610177917086)) (node (lf 3293515) (lf 8560289140584953397286) (lf 3293515) (lf 3293515)))) (node (node (node (lf 73733) (lf 1116978478555529244) (lf 73733) (lf 73733)) (node (lf 1417261) (lf 8412616119798322495546) (lf 1417261) (lf 1417261)) (node (lf 51132458688525) (lf 138003608961118) (lf 51132458688525) (lf 51132458688525)) (node (lf 128108608659657) (lf 122058139484180) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5436088337) (lf 1117009264881107028) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503480342) (lf 116561923440716) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1744981) (lf 6272586614173472079880) (lf 1744981) (lf 1744981)) (node (lf 136905775325369) (lf 8560172038198548529174) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 102814874558611) (lf 8043681221830785957916) (lf 102814874558611) (lf 102814874558611)) (node (lf 4765294659) (lf 138001460928574) (lf 4765294659) (lf 4765294659)) (node (lf 12765570287955625001034) (lf 8191237149027105013768) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3277083) (lf 7969741127546529169444) (lf 3277083) (lf 3277083))) (node (node (lf 1008894837821505680) (lf 8265096202707324796972) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 48933166964805) (lf 1130494776270176282) (lf 48933166964805) (lf 48933166964805)) (node (lf 123710025113761) (lf 8560081960708442816524) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359067) (lf 909828291610361904) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548899) (lf 3457393) (lf 972881985465417790) (lf 548899)) (node (lf 11611185315) (lf 7822257256844736544822) (lf 11611185315) (lf 11611185315)) (node (lf 119310502125765) (lf 1130525562998865952) (lf 119310502125765) (lf 119310502125765)) (node (lf 15504007331) (lf 999881586956746772) (lf 15504007331) (lf 15504007331))) (node (node (lf 1663115) (lf 12214951990) (lf 1663115) (lf 1663115)) (node (lf 130304007577741) (lf 1035947773545627706) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 1130525566756962392) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 893009) (lf 7674539171474529533974) (lf 893009) (lf 893009))) (node (node (lf 12013723795) (lf 126459139154020) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 1117009263874195540) (lf 16711622839) (lf 16711622839)) (node (lf 52232641372183) (lf 6272631650169745866760) (lf 52232641372183) (lf 52232641372183)) (node (lf 140754267504860) (lf 828753601236353050) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 33537319477261) (lf 1026906483659030556) (lf 33537319477261) (lf 33537319477261)) (node (lf 55531042086981) (lf 1130522262853320712) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241820749) (lf 765688905285664780) (lf 6241820749) (lf 6241820749)) (node (lf 3408183) (lf 8560289139485441769508) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597603) (lf 3416479) (lf 1044949475108126800) (lf 1597603)) (node (lf 1035927981531652230) (lf 8043699250522946633782) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119311039013001) (lf 1130512369261789222) (lf 119311039013001) (lf 119311039013001)) (node (lf 1062977070778040516) (lf 855771894291628052) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 7527046286980976582794) (lf 1116994971229945914) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 401425) (lf 954873077937373256) (lf 401425) (lf 401425)) (node (lf 5436416017) (lf 720650709317615624) (lf 5436416017) (lf 5436416017)) (node (lf 2023603) (lf 828753600967917590) (lf 2023603) (lf 2023603))) (node (node (lf 100065692762246) (lf 774704903586414620) (lf 100065692762246) (lf 100065692762246)) (node (lf 4094124077) (lf 1117012562409111638) (lf 4094124077) (lf 4094124077)) (node (lf 8120901719) (lf 6494019600652427411464) (lf 8120901719) (lf 8120901719)) (node (lf 3318163) (lf 6494001599448057430048) (lf 3318163) (lf 3318163))) (node (node (lf 6375612447) (lf 7379517379178834346028) (lf 6375612447) (lf 6375612447)) (node (lf 125908377215173) (lf 137998775795732) (lf 125908377215173) (lf 125908377215173)) (node (lf 6510338139) (lf 7969669056758351577100) (lf 6510338139) (lf 6510338139)) (node (lf 3342661) (lf 999900283486847014) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074117765) (lf 918820090991050759) (lf 8560289160376162697290) (lf 11074117765)) (node (lf 10994520700901422022666) (lf 1035947773277192246) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 120410282221763) (lf 1130512369932877872) (lf 120410282221763) (lf 120410282221763)) (node (lf 1108012517094375590) (lf 1044926379994693652) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695903) (lf 13691347020) (lf 1695903) (lf 1695903)) (node (lf 12349489316) (lf 9150593976835685220424) (lf 12349489316) (lf 12349489316)) (node (lf 1728595) (lf 6124994647185017716744) (lf 1728595) (lf 1728595)) (node (lf 974903) (lf 891813891356016662) (lf 974903) (lf 974903))) (node (node (lf 1261056276323008520) (lf 7379535384781250838556) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 17248542905) (lf 15436824666) (lf 17248542905) (lf 17248542905)) (node (lf 123159866671304) (lf 936849886690279432) (lf 123159866671304) (lf 123159866671304)) (node (lf 3244303) (lf 8560172043696106668064) (lf 3244303) (lf 3244303))) (node (node (lf 14966841503) (lf 7822320301741961707564) (lf 14966841503) (lf 14966841503)) (node (lf 1468220762355195910) (lf 101165137043478) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 53332690018337) (lf 7010501415318493364236) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211601) (lf 909828291207708714) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4899086345) (lf 94567060389932) (lf 4899086345) (lf 4899086345)) (node (lf 33538124898341) (lf 918836584336949306) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344827939109294114897932) (lf 1130514569895690302) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136355080093924) (lf 909834881834975252) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 11879456909) (lf 123151745466379) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091735) (lf 13690912844) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632900) (lf 7305604282303086018568) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153058410315186360) (lf 7969930271034297679894) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 120409073868947) (lf 7822338307344378200092) (lf 120409073868947) (lf 120409073868947)) (node (lf 6644359235) (lf 137997836255240) (lf 6644359235) (lf 6644359235)) (node (lf 122610379350171) (lf 7969885227341442498568) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211553) (lf 7453250307880231714852) (lf 3211553) (lf 3211553))) (node (node (lf 2886000675) (lf 981879282807259180) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874311) (lf 138001058578458) (lf 57729796874311) (lf 57729796874311)) (node (lf 141302345441489) (lf 1044936278015803404) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211615) (lf 7453340386469849055280) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 936856486981271620) (lf 1204357)) (node (lf 15369347237) (lf 8412553067204515938358) (lf 15369347237) (lf 15369347237)) (node (lf 128107132035271) (lf 138001058660388) (lf 128107132035271) (lf 128107132035271)) (node (lf 57731139018789) (lf 765696601867108372) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81000833945388945089052676) (lf 918836587893719098) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907596) (lf 1035951072080560186) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898083468) (lf 5903588682303826657288) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315529777) (lf 7305631311597431685142) (lf 7315529777) (lf 7315529777))) (node (node (lf 945853788618670227) (lf 1117018061242564708) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 34638576050203) (lf 9150566961834990714964) (lf 34638576050203) (lf 34638576050203)) (node (lf 103367511405016791359471638) (lf 7969732104954111623176) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 210014640521278) (lf 7453250302382673575962) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 88521223397517) (lf 8412697168098940895260) (lf 88521223397517) (lf 88521223397517)) (node (lf 97926681079912863791333380) (lf 1130485979237498892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832853205) (lf 882782497342128140) (lf 14832853205) (lf 14832853205)) (node (lf 3391803) (lf 828759099599880230) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3539325) (lf 7674737355146901635140) (lf 1409359877)) (node (lf 7046750245) (lf 112162400469046) (lf 7046750245) (lf 7046750245)) (node (lf 8560226109437932765320) (lf 1130531060959739942) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1062977070777794724) (lf 999887084514967572) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1187979) (lf 981894679258415176) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 116561655005256) (lf 1466419) (lf 1466419)) (node (lf 123709085573325) (lf 101164196724744) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859795) (lf 8191102048734865047574) (lf 1859795) (lf 1859795))) (node (node (lf 1543675913) (lf 1035922482764546076) (lf 1543675913) (lf 1543675913)) (node (lf 1564735) (lf 1117015860944044118) (lf 1564735) (lf 1564735)) (node (lf 66526426865737) (lf 8560054936911655288840) (lf 66526426865737) (lf 66526426865737)) (node (lf 3482023) (lf 7453250305681208459296) (lf 3482023) (lf 3482023))) (node (node (lf 4228112407) (lf 8412535047308448284716) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289221) (lf 138000520839188) (lf 117111747289221) (lf 117111747289221)) (node (lf 12913153249393756520478) (lf 6272586616372495335436) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3260743) (lf 7969876236634862157862) (lf 3260743) (lf 3260743)))) (node (node (node (lf 73735) (lf 954848888546885643) (lf 73735) (lf 73735)) (node (lf 102816082665643) (lf 123157516910646) (lf 102816082665643) (lf 102816082665643)) (node (lf 981896882577490058) (lf 1130525564072607792) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 860261) (lf 936845484885409812) (lf 860261) (lf 860261))) (node (node (lf 1140957193) (lf 981901276059746388) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 15436677192) (lf 1499191) (lf 1499191)) (node (lf 6107619411) (lf 7231799291609604079624) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 999900282413105174) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738740763) (lf 8043618171436002656284) (lf 50031738740763) (lf 50031738740763)) (node (lf 17248493745) (lf 136354475212896) (lf 17248493745) (lf 17248493745)) (node (lf 1117015867454554312) (lf 7305766411889671651336) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3358995) (lf 8560226086891635212320) (lf 3358995) (lf 3358995))) (node (node (lf 6509830161) (lf 9150485875051465343020) (lf 6509830161) (lf 6509830161)) (node (lf 127007486189767) (lf 1130512368188047382) (lf 127007486189767) (lf 127007486189767)) (node (lf 12986944728738600517664) (lf 828753600296828940) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3391829) (lf 1044936280029069354) (lf 3391829) (lf 3391829)))) (node (node (node (lf 900799099506311300) (lf 1116987274648551468) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90673421238059478307651620) (lf 112162668904506) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793849541) (lf 1130531062570352702) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941613) (lf 972886377069330452) (lf 1941613) (lf 1941613))) (node (node (lf 14026940553) (lf 1138774) (lf 14026940553) (lf 14026940553)) (node (lf 105015642841239) (lf 9150566957436944203852) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400518164) (lf 6051252706886319079432) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056411) (lf 8560289131788860375062) (lf 2056411) (lf 2056411))) (node (node (lf 8043618171440365453450) (lf 8412634117704157593628) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13624713411) (lf 1130491476527284232) (lf 13624713411) (lf 13624713411)) (node (lf 9224371956933029675162) (lf 8560199052099731406856) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260711) (lf 7305703376888051138596) (lf 3260711) (lf 3260711))) (node (node (lf 6644129827) (lf 1116987273641639980) (lf 6644129827) (lf 6644129827)) (node (lf 57729259986953) (lf 1130494776672829472) (lf 57729259986953) (lf 57729259986953)) (node (lf 9445746397716005191888) (lf 8560199054298754662412) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3408225) (lf 7969876242132420296752) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 286725) (lf 3375461) (lf 7969903263730184568880) (lf 286725)) (node (lf 11476983971) (lf 123156845821996) (lf 11476983971) (lf 11476983971)) (node (lf 57729259970569) (lf 1130507970812559392) (lf 57729259970569) (lf 57729259970569)) (node (lf 9445746396616225063072) (lf 738672804676943892) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 106507) (lf 954863185889493046) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 116560715481146) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 1130525565549002822) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693613) (lf 1044949469739221012) (lf 7315693613) (lf 7315693613))) (node (node (lf 1204243) (lf 14630871130) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 125358016593996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118761551708356) (lf 7305631303900850290696) (lf 118761551708356) (lf 118761551708356)) (node (lf 1711431637323710524) (lf 7453205266386399789082) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 33537319477275) (lf 8043735265026314502172) (lf 33537319477275) (lf 33537319477275)) (node (lf 15235342531) (lf 101164197519368) (lf 15235342531) (lf 15235342531)) (node (lf 6510321755) (lf 8560262102494514708488) (lf 6510321755) (lf 6510321755)) (node (lf 3260715) (lf 909828290805055524) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335431) (lf 3473785) (lf 972886383511928902) (lf 1335431)) (node (lf 1324087979878400006) (lf 7822320307239519846454) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 119311039013061) (lf 1130517866685792292) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108474425541) (lf 972862187813158932) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 95118293049477) (lf 1008908580172857402) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819243183) (lf 136351925076026) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 7231754255613330292744) (lf 14966972619) (lf 14966972619)) (node (lf 811091) (lf 8560009908611962896406) (lf 811091) (lf 811091))) (node (node (lf 3691175955) (lf 16644104312) (lf 3691175955) (lf 3691175955)) (node (lf 11584834533905444192282) (lf 125358553464916) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526426882133) (lf 828753600028393480) (lf 66526426882133) (lf 66526426882133)) (node (lf 3187075) (lf 972878684917268506) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489084556) (lf 1035951070067294236) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907571876035) (lf 1130496974353940492) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101304989) (lf 999876089398591500) (lf 15101304989) (lf 15101304989)) (node (lf 3277119) (lf 8560081975002093977638) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630618117) (lf 3506559) (lf 8560262135479863541828) (lf 4630618117)) (node (lf 7046832165) (lf 116560447045686) (lf 7046832165) (lf 7046832165)) (node (lf 50032947060803) (lf 1130512369530224682) (lf 50032947060803) (lf 50032947060803)) (node (lf 127008828350631) (lf 909817289648668692) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302667) (lf 954875280248963148) (lf 1302667) (lf 1302667)) (node (lf 1466515) (lf 13422477384) (lf 1466515) (lf 1466515)) (node (lf 123709085524113) (lf 936823494652624904) (lf 123709085524113) (lf 123709085524113)) (node (lf 958565) (lf 7453277321781414592534) (lf 958565) (lf 958565))) (node (node (lf 2214764553) (lf 7527091322972686172188) (lf 2214764553) (lf 2214764553)) (node (lf 12819325103) (lf 8412724223781565628506) (lf 12819325103) (lf 12819325103)) (node (lf 8120967257) (lf 7969786148149640167432) (lf 8120967257) (lf 8120967257)) (node (lf 3195149) (lf 891813892027105312) (lf 3195149) (lf 3195149))) (node (node (lf 12819112095) (lf 837764094462738476) (lf 12819112095) (lf 12819112095)) (node (lf 8412634141899923931268) (lf 138003608223764) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123160269373598) (lf 7969687071156861091852) (lf 123160269373598) (lf 123160269373598)) (node (lf 3195211) (lf 8560226090190170095654) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1237127) (lf 10469212167) (lf 1237127) (lf 1237127)) (node (lf 837765199746654346) (lf 136351656640566) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 59928820162635) (lf 114361558278224) (lf 59928820162635) (lf 59928820162635)) (node (lf 860233) (lf 111063023042580) (lf 860233) (lf 860233))) (node (node (lf 3288473609) (lf 14227767303) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 8265096220299510841420) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698569923) (lf 8191029983444245594120) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264583256) (lf 7453367393773962166294) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 85232590957989897410068490) (lf 9150422815860589019164) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140750240481440) (lf 137998105485324) (lf 140750240481440) (lf 140750240481440)) (node (lf 52232909905947) (lf 7453367386077380771848) (lf 52232909905947) (lf 52232909905947)) (node (lf 3490073) (lf 7305658340891777351716) (lf 3490073) (lf 3490073))) (node (node (lf 123705863938193) (lf 112161729380396) (lf 123705863938193) (lf 123705863938193)) (node (lf 1035941177349128326) (lf 1130531059885998102) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 123710025179345) (lf 7010555458514021908492) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359063) (lf 8560199070791429079082) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 286731) (lf 3506533) (lf 891817192172601406) (lf 286731)) (node (lf 15235113123) (lf 136350985551916) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745161) (lf 936836691275677728) (lf 57730333745161) (lf 57730333745161)) (node (lf 15369789635) (lf 891795194289242132) (lf 15369789635) (lf 15369789635))) (node (node (lf 1155211) (lf 1026920779927552054) (lf 1155211) (lf 1155211)) (node (lf 130303739125901) (lf 1116994970223034426) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793800333) (lf 1130531063375659082) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906480301) (lf 828747003898052630) (lf 15906480301) (lf 15906480301))) (node (node (lf 5570224147) (lf 15033491552) (lf 5570224147) (lf 5570224147)) (node (lf 9076653868811560468630) (lf 1008922871206690900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232775720983) (lf 8191075019440519381000) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105581) (lf 6493992588950267789338) (lf 2105581) (lf 2105581))) (node (node (lf 18143888187405) (lf 116558702215196) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042021443) (lf 1130512367248523272) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510321749) (lf 720652908340871180) (lf 6510321749) (lf 6510321749)) (node (lf 3440941) (lf 7453340379872779288612) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597579) (lf 3219847) (lf 1044946176573243466) (lf 1597579)) (node (lf 819750800901554310) (lf 109963377180726) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502109321) (lf 138001058676774) (lf 119310502109321) (lf 119310502109321)) (node (lf 130307766132901) (lf 765699900402040852) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 6346382602072256233604) (lf 12483354682) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 855780697969082534) (lf 8412634141893413404744) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 5436448841) (lf 8559919828922833928200) (lf 5436448841) (lf 5436448841)) (node (lf 2056439) (lf 7969732112650693017622) (lf 2056439) (lf 2056439))) (node (node (lf 84023517546408279781031942) (lf 7379472334386467536924) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1126004372998078618) (lf 1026940568519524438) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510288983) (lf 7969741112153366380552) (lf 6510288983) (lf 6510288983)) (node (lf 3252619) (lf 6493992592248802672672) (lf 3252619) (lf 3252619))) (node (node (lf 2214846491) (lf 15436316700) (lf 2214846491) (lf 2214846491)) (node (lf 117111747322053) (lf 1130512367516958732) (lf 117111747322053) (lf 117111747322053)) (node (lf 8265136760400524181660) (lf 7231799293808627335180) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3178821) (lf 909828290939273254) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 837755301658050588) (lf 8560262136579375169606) (lf 9463472261)) (node (lf 1333122666856742920) (lf 12214517814) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1486237360089219082) (lf 138001058758704) (lf 1486237360089219082) (lf 1486237360089219082)) (node (lf 1044962122311188646) (lf 909818389160312852) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1433735) (lf 1008918475777507404) (lf 1433735) (lf 1433735)) (node (lf 12550824099) (lf 119860189937736) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229322190992) (lf 5682272789415183171592) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147479) (lf 8560081966206000955414) (lf 8121147479) (lf 8121147479))) (node (node (lf 1261056276323024916) (lf 1035927980322766876) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 860289795624386718) (lf 1035953273251332186) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 136903762026697) (lf 882806691161735176) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326221) (lf 999900283084193824) (lf 3326221) (lf 3326221))) (node (node (lf 14966579355) (lf 1035930180419797036) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 1130494776001740822) (lf 1630279) (lf 1630279)) (node (lf 1843297) (lf 7453205258689818394636) (lf 1843297) (lf 1843297)) (node (lf 3342667) (lf 7453277332776530870314) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4899020805) (lf 918828891043889196) (lf 4899020805) (lf 4899020805)) (node (lf 26941055131685) (lf 109963645616186) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132727140421) (lf 138004280049768) (lf 51132727140421) (lf 51132727140421)) (node (lf 136904835915977) (lf 127555697704980) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5436219409) (lf 119855827861590) (lf 5436219409) (lf 5436219409)) (node (lf 93696104730988573316399126) (lf 9150539935839179931724) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 46734814781461) (lf 828747002958528520) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956054201) (lf 7674737329858134196246) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 120407060603027) (lf 8412616103305648078876) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033730115) (lf 138003608412254) (lf 5033730115) (lf 5033730115)) (node (lf 12765570287955625000986) (lf 8560172030501967134728) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3293467) (lf 8191102056431446442020) (lf 3293467) (lf 3293467))) (node (node (lf 1335331) (lf 8412670155297269645356) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 765696606900404250) (lf 57729259987013) (lf 57729259987013)) (node (lf 123709890961617) (lf 909828289194442764) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391835) (lf 936849889374634032) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 999903583229689918) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 837769592020877366) (lf 125905692565667) (lf 125905692565667)) (node (lf 128106595147973) (lf 1130494776941264932) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876069) (lf 1044917583901540372) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 1116992772206690358) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 119859250413626) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 1130531064315183192) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 860241) (lf 6493974572352735019030) (lf 860241) (lf 860241))) (node (node (lf 14161207443) (lf 15301640203) (lf 14161207443) (lf 14161207443)) (node (lf 2039993) (lf 8265123246295321624660) (lf 2039993) (lf 2039993)) (node (lf 65426780905495) (lf 6493992579054663139336) (lf 65426780905495) (lf 65426780905495)) (node (lf 974943) (lf 7453232287984164061210) (lf 974943) (lf 974943))) (node (node (lf 51129505521677) (lf 10469687324) (lf 51129505521677) (lf 51129505521677)) (node (lf 55530505150469) (lf 1130525561388253192) (lf 55530505150469) (lf 55530505150469)) (node (lf 6241820701) (lf 792710503452540940) (lf 6241820701) (lf 6241820701)) (node (lf 3424567) (lf 6494019617145101828134) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 999917876880851032) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 8265060179407863906358) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035209) (lf 1130514568285077542) (lf 128107132035209) (lf 128107132035209)) (node (lf 1062977070778040484) (lf 891800691847462932) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 7527046286980775231620) (lf 918844280247222283) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702701) (lf 8043735289215570313288) (lf 11879702701) (lf 11879702701)) (node (lf 6510223377) (lf 738665108095533064) (lf 6510223377) (lf 6510223377)) (node (lf 2056419) (lf 7453232285785140805654) (lf 2056419) (lf 2056419))) (node (node (lf 100066162565254) (lf 8043555121041219354652) (lf 100066162565254) (lf 100066162565254)) (node (lf 4094124061) (lf 1026943867054456918) (lf 4094124061) (lf 4094124061)) (node (lf 53332287332425) (lf 7305676339897124077576) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326211) (lf 828753601639006240) (lf 3326211) (lf 3326211))) (node (node (lf 2080595991) (lf 7527091331768779194412) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853765) (lf 137999044263956) (lf 117111478853765) (lf 117111478853765)) (node (lf 6510338135) (lf 8559964867118130970636) (lf 6510338135) (lf 6510338135)) (node (lf 3162439) (lf 1044936279760633894) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 918820094950866972) (lf 8560262142076933308496) (lf 13221601413)) (node (lf 1342096881098178570) (lf 119858981978166) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 8043708269824413548682) (lf 1130514568956166192) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1908841) (lf 909820588183601172) (lf 1908841) (lf 1908841))) (node (node (lf 1695919) (lf 1117004866834595916) (lf 1695919) (lf 1695919)) (node (lf 1507506) (lf 1035953272043372616) (lf 1507506) (lf 1507506)) (node (lf 5839167571) (lf 6493929528659879837704) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 909828289865531414) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 7527109337371195686940) (lf 1269787) (lf 1269787)) (node (lf 12819243169) (lf 136354072559706) (lf 12819243169) (lf 12819243169)) (node (lf 136354476007636) (lf 972878683709308936) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260687) (lf 7969885240535582031904) (lf 3260687) (lf 3260687))) (node (node (lf 8191210140627843104918) (lf 900814489246040108) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1468220762288046086) (lf 138001058545686) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 53332689952801) (lf 7453223273088327909388) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244369) (lf 936849888971980842) (lf 3244369) (lf 3244369)))) (node (node (node (lf 598025) (lf 1008900883591462956) (lf 598025) (lf 598025)) (node (lf 24741897609229) (lf 8043699252721969889338) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 1130517868430622782) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108541542600) (lf 972885277557686292) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14026940557) (lf 125353386082390) (lf 14026940557) (lf 14026940557)) (node (lf 101717107859607) (lf 8265123241897275113548) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632852) (lf 7453178234893030866952) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153058410315055288) (lf 8560226081394077073430) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 6862900449933387776138) (lf 918820091662532636) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5570650179) (lf 675614718748180488) (lf 5570650179) (lf 5570650179)) (node (lf 122610245066907) (lf 8191246156226359771144) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244321) (lf 7969759141945038684196) (lf 3244321) (lf 3244321))) (node (node (lf 3422871587) (lf 1008900880974135340) (lf 3422871587) (lf 3422871587)) (node (lf 44535120453641) (lf 1130507970409906202) (lf 44535120453641) (lf 44535120453641)) (node (lf 123709622460577) (lf 7453340366678639755276) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244383) (lf 7969849220534656024624) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 972885284000301124) (lf 1335429)) (node (lf 125905692565637) (lf 1035930181090885686) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455614601) (lf 1130507971080994852) (lf 114912455614601) (lf 114912455614601)) (node (lf 107598678076773038304280644) (lf 855768595756695572) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 81000834017446539126980612) (lf 954865384644313146) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062944631225090188) (lf 123157785346106) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448523) (lf 6051162634893771505672) (lf 14027448523) (lf 14027448523)) (node (lf 1657384043480219696) (lf 7453205264187376533526) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 5704425491) (lf 1884171) (lf 5704425491) (lf 5704425491)) (node (lf 32439015923739) (lf 8412724220483030745172) (lf 32439015923739) (lf 32439015923739)) (node (lf 103367511432038939215052822) (lf 8191093033839028895752) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17249018081) (lf 828759098794573850) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506840682651) (lf 1035947771532361756) (lf 121506840682651) (lf 121506840682651)) (node (lf 97926681115941660810297348) (lf 1130488178260787212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832853197) (lf 891789696731086860) (lf 14832853197) (lf 14832853197)) (node (lf 3522875) (lf 7305703377987562766374) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483101701) (lf 3359103) (lf 7969885260326791331908) (lf 2483101701)) (node (lf 3288653833) (lf 954863182332723254) (lf 3288653833) (lf 3288653833)) (node (lf 8560262138234951729288) (lf 1130500274902138922) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108608643239) (lf 1044923081459761172) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1187975) (lf 1008916276754251848) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 9150539933640156676168) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573321) (lf 855758700151996424) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859763) (lf 8560036930209727168534) (lf 1859763) (lf 1859763))) (node (node (lf 5972877333) (lf 94568469331996) (lf 5972877333) (lf 5972877333)) (node (lf 4228341815) (lf 15301640278) (lf 4228341815) (lf 4228341815)) (node (lf 5973385289) (lf 828759097586614280) (lf 5973385289) (lf 5973385289)) (node (lf 3514795) (lf 828759099197227040) (lf 3514795) (lf 3514795))) (node (node (lf 6375596055) (lf 100067101294636) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 16845832212) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025195727) (lf 6493947545257412608012) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293511) (lf 7674737338654227218470) (lf 3293511) (lf 3293511)))) (node (node (node (lf 188423) (lf 85770967367708) (lf 188423) (lf 188423)) (node (lf 102815948431523) (lf 9150593966940080570422) (lf 102815948431523) (lf 102815948431523)) (node (lf 981897982089117834) (lf 1130531061630828592) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121032805) (lf 972874282441244692) (lf 8121032805) (lf 8121032805))) (node (node (lf 2214731789) (lf 981901276328181844) (lf 2214731789) (lf 2214731789)) (node (lf 30239992635415) (lf 1117019164847833160) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839151171) (lf 7305586267904576503816) (lf 5839151171) (lf 5839151171)) (node (lf 136356019617974) (lf 1044936278686892054) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 50031738707987) (lf 8264979100320919928860) (lf 50031738707987) (lf 50031738707987)) (node (lf 17248493729) (lf 15436906596) (lf 17248493729) (lf 17248493729)) (node (lf 1794139) (lf 7453340364479616499720) (lf 1794139) (lf 1794139)) (node (lf 3227925) (lf 8560262115688654241824) (lf 3227925) (lf 3227925))) (node (node (lf 10625756950164884652048) (lf 7822338316140471222316) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 927851487757353094) (lf 1130514567211335702) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 12986944728738600452128) (lf 7453232280287582666764) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3424597) (lf 7453340383171314171946) (lf 3424597) (lf 3424597)))) (node (node (node (lf 109960357789828) (lf 900819985864507399) (lf 109960357789828) (lf 109960357789828)) (node (lf 90673421184014633310388236) (lf 954865381355978810) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130305886871749) (lf 1130512371275055172) (lf 130305886871749) (lf 130305886871749)) (node (lf 893029) (lf 999907975236206612) (lf 893029) (lf 893029))) (node (node (lf 11879587985) (lf 136348502523990) (lf 11879587985) (lf 11879587985)) (node (lf 105015642742935) (lf 8412724216084984234060) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307530437) (lf 6125039683181291503624) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056379) (lf 6125039693076896153626) (lf 2056379) (lf 2056379))) (node (node (lf 8043618172539877081226) (lf 1035940074950852636) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161584323) (lf 1130493675550572552) (lf 14161584323) (lf 14161584323)) (node (lf 9224371956933029609626) (lf 7969930263337716285448) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309863) (lf 7453277329477995986980) (lf 3309863) (lf 3309863))) (node (node (lf 11208532131) (lf 8265123224305089069100) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852101) (lf 1130496975696117792) (lf 48933703852101) (lf 48933703852101)) (node (lf 8302034753247350751392) (lf 8560262104693537964044) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3440993) (lf 7674737344151785357360) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 548869) (lf 3391845) (lf 7969930285327948841008) (lf 548869)) (node (lf 12013854883) (lf 9150593961442522431532) (lf 12013854883) (lf 12013854883)) (node (lf 57730333810761) (lf 1130511269347491872) (lf 57730333810761) (lf 57730333810761)) (node (lf 6778806339) (lf 747680004065902612) (lf 6778806339) (lf 6778806339))) (node (node (lf 221195) (lf 100064618528822) (lf 221195) (lf 221195)) (node (lf 130304007577771) (lf 1008908577555529786) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724033677) (lf 1130517869235929162) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315497005) (lf 999917870841004052) (lf 7315497005) (lf 7315497005))) (node (node (lf 1543675923) (lf 1117012563415990362) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 15436709964) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120960574963908) (lf 7453205256490795139080) (lf 120960574963908) (lf 120960574963908)) (node (lf 2105595) (lf 7969714100451206758426) (lf 2105595) (lf 2105595))) (node (node (lf 51129505521691) (lf 8265096193911231774748) (lf 51129505521691) (lf 51129505521691)) (node (lf 15235375299) (lf 138001058430984) (lf 15235375299) (lf 15235375299)) (node (lf 6241869909) (lf 8560289124092278980616) (lf 6241869909) (lf 6241869909)) (node (lf 3309867) (lf 936849888569327652) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597575) (lf 3506553) (lf 999907981276201030) (lf 1597575)) (node (lf 127005338427555) (lf 900819986804178998) (lf 127005338427555) (lf 127005338427555)) (node (lf 128107132035269) (lf 1130525563267301412) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474425509) (lf 999883785980035092) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 112710479093893) (lf 1026922978682372154) (lf 112710479093893) (lf 112710479093893)) (node (lf 11745452199) (lf 7822338331533634011208) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 7305541231908302716936) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 828752501456273430) (lf 811059) (lf 811059))) (node (node (lf 3691241495) (lf 16643981323) (lf 3691241495) (lf 3691241495)) (node (lf 105015911276699) (lf 15436775508) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973401685) (lf 7305658325498614562824) (lf 5973401685) (lf 5973401685)) (node (lf 3195139) (lf 999900282681540634) (lf 3195139) (lf 3195139))) (node (node (lf 120956816408716) (lf 123155772080156) (lf 120956816408716) (lf 120956816408716)) (node (lf 117111747289283) (lf 1130500272888872972) (lf 117111747289283) (lf 117111747289283)) (node (lf 14832804045) (lf 1044912086343385100) (lf 14832804045) (lf 14832804045)) (node (lf 3309887) (lf 855785095410728998) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483200005) (lf 9060401163) (lf 8560289157077627813956) (lf 2483200005)) (node (lf 7046733833) (lf 9150539923744552026166) (lf 7046733833) (lf 7046733833)) (node (lf 12175256454401242972170) (lf 1130514568553513002) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 135805189808295) (lf 792724797103849492) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433739) (lf 954875276826345483) (lf 1433739) (lf 1433739)) (node (lf 12550856883) (lf 1117002666804428872) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322191048) (lf 972852292208459784) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 958549) (lf 7674638250666331865110) (lf 958549) (lf 958549))) (node (node (lf 5972959253) (lf 7822239228152575868956) (lf 5972959253) (lf 5972959253)) (node (lf 12819325087) (lf 1035951074228043866) (lf 12819325087) (lf 12819325087)) (node (lf 8120901705) (lf 8191147077034557440008) (lf 8120901705) (lf 8120901705)) (node (lf 3244301) (lf 909828290536620064) (lf 3244301) (lf 3244301))) (node (node (lf 14966595743) (lf 8043618180232095678508) (lf 14966595743) (lf 14966595743)) (node (lf 8412670170696942895236) (lf 1130488178931875862) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1008928926708908190) (lf 6272613637970259607564) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244363) (lf 8191327237512327004198) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1368199) (lf 10469212171) (lf 1368199) (lf 1368199)) (node (lf 837764100167843978) (lf 7822320309438543102010) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535388921869) (lf 138002669437008) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121032777) (lf 114361557975060) (lf 8121032777) (lf 8121032777))) (node (node (lf 5435957257) (lf 14227767307) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578646) (lf 8412670172889455689804) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698569875) (lf 8559964864919107715080) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988130267224) (lf 7674728322658879438870) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 87421711769747) (lf 7822320292945868685340) (lf 87421711769747) (lf 87421711769747)) (node (lf 140749837828256) (lf 137998776573974) (lf 140749837828256) (lf 140749837828256)) (node (lf 52232909840411) (lf 7674728314962298044424) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522841) (lf 7453232293481722200100) (lf 3522841) (lf 3522841))) (node (node (lf 15100813469) (lf 954857684774584364) (lf 15100813469) (lf 15100813469)) (node (lf 1646665) (lf 1130491477735243802) (lf 1646665) (lf 1646665)) (node (lf 123710025179297) (lf 7453277316283856453644) (lf 123710025179297) (lf 123710025179297)) (node (lf 3424599) (lf 855785096081817648) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286739) (lf 3285391) (lf 909831590682116158) (lf 286739)) (node (lf 1351717) (lf 7379535399074901999670) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485861384) (lf 1130517866417356832) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15369789603) (lf 936831191234035732) (lf 15369789603) (lf 15369789603))) (node (node (lf 1269899) (lf 126456052113462) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 8265123232001670463546) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 999913474338046032) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307430383788) (lf 7231817313704694988822) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 82814444134824463330082835) (lf 15033524320) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1515703) (lf 1026937269984608340) (lf 1515703) (lf 1515703)) (node (lf 48934106488855) (lf 8560009900915381501960) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105565) (lf 7453223280784909303834) (lf 2105565) (lf 2105565))) (node (node (lf 33537319477269) (lf 9150539909450900865052) (lf 33537319477269) (lf 33537319477269)) (node (lf 46734412161093) (lf 1130514566271811592) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321741) (lf 738667307118788620) (lf 6510321741) (lf 6510321741)) (node (lf 3457325) (lf 8560226089090658467876) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3375485) (lf 972891881070067792) (lf 1335443)) (node (lf 1035923583015338118) (lf 9150485880549023481910) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595131529) (lf 1130507971215212582) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108474179749) (lf 792721498568917012) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7526974222789667537028) (lf 12483387450) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 112163608428616) (lf 1450033) (lf 1450033)) (node (lf 6510223437) (lf 675614712372822024) (lf 6510223437) (lf 6510223437)) (node (lf 2023651) (lf 8560027923010472411158) (lf 2023651) (lf 2023651))) (node (node (lf 819742003734659206) (lf 7527046286976412385308) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1126004372998013082) (lf 126458467663958) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66526426882121) (lf 8191102041038283653128) (lf 66526426882121) (lf 66526426882121)) (node (lf 3285391) (lf 828752502127362080) (lf 3285391) (lf 3285391))) (node (node (lf 2214846487) (lf 136349911810076) (lf 2214846487) (lf 2214846487)) (node (lf 125907840344261) (lf 1130517865075179532) (lf 125907840344261) (lf 125907840344261)) (node (lf 1826911) (lf 7453160222693544607756) (lf 1826911) (lf 1826911)) (node (lf 3195205) (lf 936849888703545382) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074084997) (lf 900805692213133319) (lf 8560289158177139441734) (lf 11074084997)) (node (lf 1333122667527831560) (lf 1116992771199778870) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 113813212455107) (lf 1130507971886301232) (lf 113813212455107) (lf 113813212455107)) (node (lf 9076843046387410583718) (lf 936839987327189012) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695879) (lf 126457528508492) (lf 1695879) (lf 1695879)) (node (lf 12550824083) (lf 9150566955237920948296) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322158224) (lf 5903633718300100444168) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147447) (lf 855785094336987158) (lf 8121147447) (lf 8121147447))) (node (node (lf 1261056275651919880) (lf 100066027552796) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12819308721) (lf 125358956118106) (lf 12819308721) (lf 12819308721)) (node (lf 136904298930377) (lf 891813890416492552) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162383) (lf 1044936279357980704) (lf 3162383) (lf 3162383))) (node (node (lf 12819095703) (lf 102266124582956) (lf 12819095703) (lf 12819095703)) (node (lf 12027664485213765386246) (lf 1130496975025029142) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 53332690051153) (lf 7969714092754625363980) (lf 53332690051153) (lf 53332690051153)) (node (lf 3457357) (lf 7969786166841337839658) (lf 3457357) (lf 3457357)))) (node (node (node (lf 139273) (lf 954857684640038919) (lf 139273) (lf 139273)) (node (lf 26941055131661) (lf 9150485882748046737466) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 1130511271360757822) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899593) (lf 909831583300042772) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9731940489) (lf 119856096297046) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 1008918473160179788) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972254741) (lf 7010456377123196321800) (lf 48933972254741) (lf 48933972254741)) (node (lf 136904835801273) (lf 7969885235038023893014) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 120409073885339) (lf 109961632350236) (lf 120409073885339) (lf 120409073885339)) (node (lf 5033746499) (lf 1130480481410842632) (lf 5033746499) (lf 5033746499)) (node (lf 12765561280206010400794) (lf 7453376393276635529224) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3326235) (lf 8560036937906308562980) (lf 3326235) (lf 3326235))) (node (node (lf 2617548835) (lf 116559775957036) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 1130496975293464602) (lf 40136939708425) (lf 40136939708425)) (node (lf 123709890961569) (lf 936849886958714892) (lf 123709890961569) (lf 123709890961569)) (node (lf 3440987) (lf 972878686393663536) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 1044939579503476798) (lf 1106053)) (node (lf 15369281699) (lf 8043618185729653817398) (lf 15369281699) (lf 15369281699)) (node (lf 110514274869385) (lf 1130496975964553252) (lf 110514274869385) (lf 110514274869385)) (node (lf 59930162520133) (lf 720660604922314772) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 42334217805837) (lf 900822189115768890) (lf 42334217805837) (lf 42334217805837)) (node (lf 792728653582860428) (lf 9150566947541339553850) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854109071898132620) (lf 630578715964833800) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 860209) (lf 828750302432985110) (lf 860209) (lf 860209))) (node (node (lf 12013756563) (lf 15301959780) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 8412697198885266473044) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215151174) (lf 828752500516749320) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974911) (lf 6494019610548032061466) (lf 974911) (lf 974911))) (node (node (lf 33537050976269) (lf 1116978477548617756) (lf 33537050976269) (lf 33537050976269)) (node (lf 55531042021381) (lf 1130531058946473992) (lf 55531042021381) (lf 55531042021381)) (node (lf 6241755165) (lf 101164465160204) (lf 6241755165) (lf 6241755165)) (node (lf 3522871) (lf 828755801064947750) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 3473789) (lf 1044953873154637912) (lf 1089541)) (node (lf 3288653861) (lf 8412634131997808754742) (lf 3288653861) (lf 3288653861)) (node (lf 128107668906121) (lf 1130517866820010022) (lf 128107668906121) (lf 128107668906121)) (node (lf 1044961022799544484) (lf 909815090625380372) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 253969) (lf 954873081225707592) (lf 253969) (lf 253969)) (node (lf 11879686289) (lf 8265096218100487585864) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632368042000) (lf 747672307484491784) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2056403) (lf 7674593214670058078230) (lf 2056403) (lf 2056403))) (node (node (lf 819742003734659206) (lf 8264916049926136627228) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094009373) (lf 126458870366294) (lf 4094009373) (lf 4094009373)) (node (lf 66526963769429) (lf 7453250292487068925960) (lf 66526963769429) (lf 66526963769429)) (node (lf 3350935) (lf 7453232291282698944544) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 7822239236948668891180) (lf 4228112411) (lf 4228112411)) (node (lf 125907571875973) (lf 137999446966292) (lf 125907571875973) (lf 125907571875973)) (node (lf 6510338079) (lf 6051225687487578062860) (lf 6510338079) (lf 6510338079)) (node (lf 3211591) (lf 7453340380972290916390) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221798021) (lf 918820090991050763) (lf 8560289168072744091736) (lf 13221798021)) (node (lf 1342104577746755594) (lf 8412724203990356328502) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 927853687049044106) (lf 1130517867491098672) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121032805) (lf 891809487940616212) (lf 8121032805) (lf 8121032805))) (node (node (lf 7600842271574581133446) (lf 116557292945492) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1458340) (lf 125357748158536) (lf 1458340) (lf 1458340)) (node (lf 6107603027) (lf 828744803935240200) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 936849887629803542) (lf 16712130791) (lf 16712130791))) (node (node (lf 50029725442067) (lf 7822257242551085383708) (lf 50029725442067) (lf 50029725442067)) (node (lf 17248542881) (lf 125359358771296) (lf 17248542881) (lf 17248542881)) (node (lf 136354006204616) (lf 999900281473581064) (lf 136354006204616) (lf 136354006204616)) (node (lf 3293455) (lf 7674755349754201849888) (lf 3293455) (lf 3293455))) (node (node (lf 1318945) (lf 8412616112101741101100) (lf 1318945) (lf 1318945)) (node (lf 113812943986883) (lf 1130507970141470742) (lf 113812943986883) (lf 113812943986883)) (node (lf 53332287299617) (lf 7969732107153134878732) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342673) (lf 972878685991010346) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79174032212100) (lf 11543085067) (lf 79174032212100) (lf 79174032212100)) (node (lf 59926403964941) (lf 8265060181606887161914) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323595) (lf 1130522266477199422) (lf 130306155323595) (lf 130306155323595)) (node (lf 136355080093896) (lf 909835981346619412) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 10805715081) (lf 15436144726) (lf 10805715081) (lf 10805715081)) (node (lf 135802102669479) (lf 8412697194487219961932) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974708232082422267924) (lf 7674539163777948139528) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1121531562716496056) (lf 8191327228716233981974) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 8043492070650799079562) (lf 8043699236229295472668) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 6644392003) (lf 1130485978969063432) (lf 6644392003) (lf 6644392003)) (node (lf 122610245001371) (lf 8560181037701221892104) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211559) (lf 828759099465662500) (lf 3211559) (lf 3211559))) (node (node (lf 6644097059) (lf 1026915279752052780) (lf 6644097059) (lf 6644097059)) (node (lf 57730333745223) (lf 1130525562596212762) (lf 57730333745223) (lf 57730333745223)) (node (lf 141302345441441) (lf 7674755338759085572108) (lf 141302345441441) (lf 141302345441441)) (node (lf 3318163) (lf 8560145030894435418160) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 999906881764573252) (lf 1597573)) (node (lf 15369281669) (lf 102266795671606) (lf 15369281669) (lf 15369281669)) (node (lf 128107668906183) (lf 1130511269615927332) (lf 128107668906183) (lf 128107668906183)) (node (lf 107598678076773038304280612) (lf 891797393312530452) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 95118293082253) (lf 954865381221548043) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693858444) (lf 9150593969139103825978) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448519) (lf 6124949611188743929864) (lf 14027448519) (lf 14027448519)) (node (lf 974947) (lf 7674566193072293806102) (lf 974947) (lf 974947))) (node (node (lf 5704491029) (lf 1884299) (lf 5704491029) (lf 5704491029)) (node (lf 11584834534455804051498) (lf 1035951073825390676) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1777753) (lf 8560027915313891016712) (lf 1777753) (lf 1777753)) (node (lf 2105593) (lf 7453277323980437848090) (lf 2105593) (lf 2105593))) (node (node (lf 121506840682637) (lf 119857237147676) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681115943860034904068) (lf 1130491476795719692) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 14832853149) (lf 909804095509004300) (lf 14832853149) (lf 14832853149)) (node (lf 3277117) (lf 7453277330577507614758) (lf 3277117) (lf 3277117)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 8560181070686570725444) (lf 4630585349)) (node (lf 7046832167) (lf 8265096208204882935862) (lf 7046832167) (lf 7046832167)) (node (lf 8560262142083443769480) (lf 138001058709546) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 135805324288199) (lf 747687700647411732) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1302673) (lf 126457260073032) (lf 1302673) (lf 1302673)) (node (lf 1499315) (lf 981894675970048072) (lf 1499315) (lf 1499315)) (node (lf 123709085556937) (lf 882780298318872584) (lf 123709085556937) (lf 123709085556937)) (node (lf 1728691) (lf 7453250300183650320406) (lf 1728691) (lf 1728691))) (node (node (lf 2214780937) (lf 9150359765465805717532) (lf 2214780937) (lf 2214780937)) (node (lf 4228309023) (lf 1117018059967332438) (lf 4228309023) (lf 4228309023)) (node (lf 8120901717) (lf 7305703361494888349704) (lf 8120901717) (lf 8120901717)) (node (lf 3547567) (lf 7453277327278972731424) (lf 3547567) (lf 3547567))) (node (node (lf 6375858207) (lf 9150404810258172526636) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 138001460477972) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025195679) (lf 828747003226963980) (lf 123710025195679) (lf 123710025195679)) (node (lf 3342663) (lf 7969885243834116915238) (lf 3342663) (lf 3342663)))) (node (node (node (lf 319495) (lf 1008892087498440732) (lf 319495) (lf 319495)) (node (lf 102816082649251) (lf 125356540198966) (lf 102816082649251) (lf 102816082649251)) (node (lf 1679437) (lf 138001461477438) (lf 1679437) (lf 1679437)) (node (lf 7047258185) (lf 1044931877552914452) (lf 7047258185) (lf 7047258185))) (node (node (lf 3288473613) (lf 1008922874092453972) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 136352864600136) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698586323) (lf 7453160220494521352200) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 7305766419586253045782) (lf 2039929) (lf 2039929))) (node (node (lf 85231410240267290920763402) (lf 8412553052910864777244) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 17248428193) (lf 1117019166726881380) (lf 17248428193) (lf 17248428193)) (node (lf 52233044189259) (lf 7969849198544423469064) (lf 52233044189259) (lf 52233044189259)) (node (lf 3227927) (lf 6272640672762163413028) (lf 3227927) (lf 3227927))) (node (node (lf 10805829789) (lf 918828887755554860) (lf 10805829789) (lf 10805829789)) (node (lf 8486430125394151096454) (lf 1130517865746268182) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 12986944727638820388896) (lf 8560036924712169029644) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3473749) (lf 7453367404769078444074) (lf 3473749) (lf 3473749)))) (node (node (node (lf 109960827576454) (lf 900819990092513334) (lf 109960827576454) (lf 109960827576454)) (node (lf 90673421238057828838834188) (lf 8043735281518988918842) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 112713566560397) (lf 1130514570432561222) (lf 112713566560397) (lf 112713566560397)) (node (lf 893005) (lf 1044943972181000212) (lf 893005) (lf 893005))) (node (node (lf 14027071633) (lf 1008926172627337306) (lf 14027071633) (lf 14027071633)) (node (lf 135802505322647) (lf 1035951073288519756) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510599237829) (lf 6493974564656153624584) (lf 121510599237829) (lf 121510599237829)) (node (lf 893021) (lf 6272613645666841002010) (lf 893021) (lf 893021))) (node (node (lf 1286173) (lf 112160655638556) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 1130494775062216712) (lf 15235326147) (lf 15235326147)) (node (lf 9224362949183415074970) (lf 8191291192222633558024) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3457321) (lf 7969786163542802956324) (lf 3457321) (lf 3457321))) (node (node (lf 11476967587) (lf 119858310889516) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874309) (lf 1130500274231050272) (lf 57729796874309) (lf 57729796874309)) (node (lf 9445746397716005191840) (lf 8560289126291302236172) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3490145) (lf 7969885249331675054128) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p33243 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc241a65181905a1d1283dc6ab0e0a41ec40b483d8e361c1483d883ca2ff32048ba8c90a2fb014c056517b8eee45e64168780a2ef079c1b35175894e453a8b9c1ad030645c605c809b22df1d3c4158742a2db023402680aca2d71bf4551516980ca01e48b3c70b009a069a893c49d224d1cde3df80b90e6e1d62396c72d22cb1d4c05c516386d6458605c83d10ea6457e40d87b88efb1df43fb87bca2bb017c0308c32a2b707b41345127811a1bec893515986de454628983d4a29f1bec2e5514da2060aa40178268a2930dbc2b3844ca233023c88c512fa17232125f7c10502161dec5f74c4d989a44bc8a0508d809e42328a0c6b905a944fe049849d01ad44be89c911f0556019c38586fd0df60bc41a89113069a08b406280d30356074c0e5801d006607b40fe81a508ba44bc89f8bff17e22e9c60c8c3d18b631540c1856704ea24d289fc05d227e45048a7826d04de2e828a0c05d22a2308a89fc70b034a1bec5d28c1717de2ff46238c4b04f2060c2b38934a25f073c062911f22922f3a626c2ab00ce44bc0fe91410e0e31340e28366a1231d7c40d8752989b0aac8a2912f03fa014c046913f00ce1c1c37e834d01ae0d9c16d82fd227a451c117914d17e6313403386b50d5a4244324849f07b601ec8aa824918d94246033864300ee2f5402e810b2122039405c8c610ea61cb43af812d0d32144c63384a118d5424637d8b8d22aa12742509091172a455e2898b30a2ab1a645c8514d97aa06d45f95147810e02245f7512fa25e0aac03386b9228e08b28a5c5130259450e155806722830bc4116512f8e120aac046913f05321bec00e802f00661dec8a680bf01a606ac0e981c5016202b422e845f02fe44bc0e79142a25f00bc3bd81ed003a1c24155913f0532019c044914b00ba45048a88bf118b631540858567089644bc0b05153901e1daa8a8c24304da453c03b8b8ea29f022437d89ff04aa1e043948751017203a45f385671825450660c8be917f2309c611810b01d245028a6c2ab00ce1bf41a682f1228a01dc60d8c4d04862e1a8a5c709055644fc14c86fd22920d3417882fd17a94526017877b00661bec06981d3039e11745e88bcb178e2f745f1826d0ace27fa8a1d143179d451e17882d2a28b1c1c0788366a2872ff461e8bef1896311c0748087021645062b38008a27f1bf41028268a27b066c896513b905a1da289cc7090dfa0a6c14f8091055244d289bc29f226b07fc1345133894a172a3dac82b0f6944c63b4872f905a1d42004c1610ed21dac394872f0ea21f2405c8009088d44be3b5880f0f91445e05c91170ee144b637e86fb2257023c0bc51298d721ab40328067061244523bdc1cb22051d863b0880f0ef5447e37e8091223d449e23c84588e671ccc3be5125809a01da891c2f3025d44863be80b90e661d5a88cc6fd0df6446288fc2a904c94476216910aa237023c88cc11102f9445e415874ea22b1bf406580cd0699444e37e9111817e03041a6510f80ce0aac886c1fd0459442e031807c9027019c15581fd045d1cee39d8812a2131c2435a804f00a218e2883c0510851441607b8076a2071bf437d9101811e05f287fc4a70b9543f62a084b10cc2432a87dc3ad0f2f169c280473f8e7e1e5a104c20704121b0287cc4f50fc21b9439ec73d104d43de2c881d90bb543d640e87418e8220f4879c6cb0e3543c615f82d4a1df1b6438f83130de943b60ff8053044143ae369871a8f2320fc3c850e981aa1722873c5d921cb1f6c41987faa1c71b0c37250e18b3a1c4a86fc12b05cd1f7641187dc8ecb1cf43b250dd80ea14c467147eb907e1faa3cac1e70c091ce639c879505cd436e3ec90d9907e1f9286bc6fd065a0cbc166826283cb16ac05081e50349435636a852d21a704ac28c50d1854e098a867c5a70d120ee424850cd873200543d6882b0e45432e37090c98bb2134641088230ff9131e26380c309a1431e31987110a014316363852309aa13ca861c01b00620f0a860c32d066242fe04881ff0552098a85ec06301f201da85dc063086e01f285cc09309460e0422e50b7a16e35f41f98d728df31c7437c50b7880e36041fb8d70a16b1c7433c43318dfa0cc2859c0c301a607aa203c40707e235da1eec06907b942c603180f700f142be3dd90ad901e1d82855c2c105a542a606480cf0069429e3828809104620d2100c20104061b02852c06909460f72851c6ef0ab5428603180ff086601e284fc5a3092d42760e385c2a1371c7c37c46f78dae1bda84cc0f7038607aa84bc0f7212b018c03b509381ee018c2168078a12315748439082a11f168c24d508d80c610d403d508b8d1a1c4a2fcc06301f201ea2f8c063085e01ea2f4c5f90be21c4a2f1c5e90bc61c4a844c4a1099e02fc2e35083971e159c5ca45c581260dec84145c18b8a034c2e05087838e17ac25085c6a10b018c24f841d07bd10a603180fb085201e2841c475093a1152840c21f042e00d283fc6cf0a8a1b9283ec5ab0e2541ee41f882ea0f31b0c371861f20ef207c403c833100d1e3e382878f102a20da83ac6b720e71a34838c5a30e2541be2c2856ca0db04640d1506b897a131406b5069903a419e41f883ca0cb1b0c36685330dc9418e08c8176a0c31aec3588648a0bf1b0c36786e4a0bb13842718034a0b716142d8905989b615aa370c6c30dc1) (ReplayFast.packedGroup 6 0x2e28f1c82d23c31d4405c5131863602e4898815ea3bf30f418d8c4ea3bb024439251db8dfa02441418266a28707f48a151d981c6036c5ff8bf90fda2e7a8ebc31b04a547562c284db0b6215b28c4c0672311474e0448252a3a34734125877f1049473636191cca3971c2437e829f053a0a8413447258dfa1c923cdc8330f3547264078784a38f0bc41b251b18fae1ea43a6514b84aa2ede04c8bb58f0e1fdc3a547ed811a03cc147917c8fcb083c16b46e58dca05e2392c205054e09a2372c6b9061e0b520bcc7250dca0cf4383872506762edc0eb836502f21c2c0d1894f173a03cc5da86e5236205145bc41798e0e1c9419d8bb703ae0d94372870b0df61bf404787e50fda07340bc81a9012a03cc8e391b122962dca8e3c7250dca2edc09c87e48fdb1c943728bb70fca1c6409c8bc48fcb44643f291190fd91cc63c380150fee1cc28e2d1190fc91fb65d9808f0e0e0cec0eb83650fda1c2c37d86fd02f2440c0d4801b01e601dc8e551c3854608b28e0c6e317731c1440f883310611dfe40a877e976f2edc372833d0e492ede5db91c311261bec52a87250dca1fb437e91c1176a07048818179005e079c5de8a5b06b216cc5dd8bc5047a171c5dc80d50459470639286e523861fb409d91c106b247145e381c30269471644986fb14aa1bf488c81c122062f440bc802f047a079c5e68a5b045a16cc06a85c717c5470e8e188930df6295437e8b79038205e40f38a5b0b6617045ca51c38dca1c9407b91b18fda445e35c8077009e0b5a5dbc8930e4a1b943f6833b0e161bec38386fd06ca2f9c5db9119179204ec5bd80f900ee006c02681a902f522b688b81dc8fdb0cf444846e5a3861b945e387ed17ee074437e88ad02691fb637d86fd238a2a523f2c1cd0e322f8a372d1c322321bf450f870b0d6e1fb428186fd23622a9428f8b670da61bec54a86e5103a20fc3f28a8b09b616e428c51b18df61bf454a854b151617048d847eda2321bf454291c323821bec37e8a950b0e135c5b38a1f0da60c54552853f0dca207c41987ed0ada47162dc8a8aa3871bf450f812b151543e636184d70a7e161c87c473d8e7a1f828c4c2a32219445626885daa22708dc60e47258e161bec37e91151122224c8e2911322820d441a791892232072c3bd8179003606a404a80772386452c5bd81af02721c9465c5189869e471c15591890105471e37d8a550dfa0d340e991c717ed47168e291c923a1473636586e2a22b44548a0518997e208f45bc91890e4944568e89115238a47268e48bbea30b0a3c0d45115a3a244548c2808f2399020e0418c2aa3a31ae416b51cf90661fb28e4d1c90276013c5c451cda2321c2c37d86fd06a20d3c0e5877b222605e400d81a900ee02548e1812722961c945c151c39792470c8e5c14516ed46165fa8bb506a22f9c09c8145178e2de40279184a39304e409d8c05212e2e228e3c5b91499208641188208eaf1d5c05c51c597ea44645eb513986aa44e28e1cbb322322ed28e0cbd522322fca8dfc7e9100221123edc8330fb546f61348c40a377079c1b251b98da216d438d51b5811e1bf48da51b783960d328dac26704ca00bc0689102a233072488c51b3857a0cf4190514b827e04ec5db913d1731420e8418b7897df01746258c4517de06f48a551b18b722f8a8d3c6fd039e0bcc1a6518f848630528b6c0ef22d92e768c791a7173206045ce51a7831a060c5da518f976e2f9c0c48b9ea24701940e79122a313018c0d5918900360d44891914ca313018c8c4518580c646128c4d097229a4616179911300ed45368c48bc7035a2f2288fc05f0eaa02e260fc2af0e491ca605c872f0f011c96041805f229a03a4394918f011602e43a787250e86469c01b804d009e014489c911f182e08dc5d08c1f08d2027260bcc17230a2e928d3c72900c601dc1879112a31f1ca48c78699234d463e0318c4d0e161c2437d86b50d5a194c8d8918f2366024c22e8459003e0dec8c9849aa3671a6464350bb809e42ea8c7c0630e161c2437d80c3019201dc00f804d009e014489c849b08b6463c50551b1989a1ab435a865300c61bec07d80770032007c026804f2272282c8c7849d08b946be0e985caa34f018c37d90b9190e03ec20e807e8e53020c8a6823d01d2017c8d38b81011202e43a887290f020ac48d6c1f32357022412a51a9811209ac12a51a78dfa0244154826522720a248ce519b8df6311c85c8c44a29b020c8cd83512299469637d84592316117c01c809aa34707cc11251a190361de28cfc0e501be2dba8c7d18f1845467611b823d16f9305e13c826f182d466e1a88063233601dc07d8699181d466e027823717f146660e7919585e646460328134a29b08f45bd48658df62e3c85c8b8c8107313437e91910106465403281cf05e60d441a680c701aa04bc88c8beb17f606b438586fb006211745dc81a3186a0604432899f0172159c3a78c390e4a171c3b885cd03b9020e37e8083010e02245f58c29039645328c8c0d901ca2dfc0319190a32b31345e6919506a22fea8cbc699186d465609c8bb8a32703bc03b509180ba02e4848812ca323039406f8b7f224a2e8a3ccc83f0f31463e135826d223e311a8c6c0d30699462e37d8093217211645d68479190146260d781b517cd461e2868b30a30b09b45d051838dfa1ae435681c506a2)) (q (ReplayFast.packedGroup 6 0x2e45e28751105a1da43c0910d82be003c12c4bc58eaa073c8868c1303022f12886c71917b31bec6388c792172159c6394bd1a336159c62547558dca1bec37e910d17a22a548a4875517b2074c907813f17ad2f668e2806d23ba451c0d5805b17b202e28fac10b179d2f665ec910da2921d5437d81d7038a443490e8bd70a2631cc2b38b3097a348648e2806d23ba451c0d5805b23ea02e48a4875504e2471403691dd228e06ac3a8882d0ed205840858bd117ad47d68e2806d23ba451c0d5805b23ea02e28fdd1fb17f947d63aa8bd90b5e074c9078be7827e2f9a5ecd14904e247140ea834f180604fc8a480d3018a1bec5f1856717ba11748fa837b17b145263aa91c500da47748a381ab00b6048c0e78be701721d4441687c5243a4524639521da38a01b48ee91470356016c3aa80b901a6031437d921b88ba47d41bd8c6ea4331d5437d815923fe075c0e181c5221a485e8ab8bd6a3ff47fc0e78271069e484e601813f17a947fe3aa91a5a3fe30125d9c45f08b11e960c0813f17651d5603691dd0eaa469490347558dca471403691dd228e06ac02d80b90ea220b43c0831b0eaa094c13592168eab1b9418d91c500da47748a381ab00b602e43aa880f0f4a034406581ed242608b290bc271242b02fc06882b8a4270b6c1a0521183f607e4905c68720f5481603691dd2409481e5fe8719189648160e891fb827e2f3a8fac75310361ee41b4805b23e144369078c79038a304a635c34f18d52f461a78bd484e309c48868c4f038a073c5e88bfea2a30c6c89ac01304b14436138910d17fe1c6462d81d117a304fc5e8510d838e2fd638c8c5a84e344d48e2806d23ba451c0d5805b189a44349078c0517ea2dac6208c7903862f5c05c810b0ea2454441685670ed21e043e2816502c2112c226831d0632165c38a801306ee0dd41388254a21b01b4626870706ca071c89a806d23ba47148a381ab00b602e43aa880f0f4a1c649058c4b06360d0416d910d0486309a8dec3a90c7146960e391838e32312a138c27120f545460d580b90ea6206c3dc9150a26b01b4626870717ef075c1b24be798f207445eb4bc78e9e02e250ad12718e501b65e38a15039e481c8e2806d187231e45fb8be718960c6c89a512fa25e322a89acbe7189607cc8e28bf7010e47d25f3c0d1018a1bf41348bab83fe08e4613406d942a073c5d5806d240a034411e8239226901b65d591c500da2fac11e8bf097571b9450a81c3039e2eac38c8c0497572f1c0d5805b010e02e4036874f10561d0c50a81cf0e32021c06880c50dfa310413291e704d647ec5d441878e323102036cbc70356016c04380b90ea6206c3dc8751105a1f143c087690e9e20ac3a18a150386073c06980c50df6061c85c845908ba117c1b48be706f612a4893918300da2eb40c191a480db021c02d83d100da0fbc8b98baaa307016c60491f1180d2f9e06280d30df628540e781c30356016c04380b90ea220b43b487810f8a061c22e836921721d4c40d87b917ce303c6048bf387ea0f425f3ca150386031437d80d3039e06ac02d808701721d4441687690f021f140c3845908be42e43a7882b0fa21c6463a8c710baa0fd425b4187810e06ac37d86fd16ce1c6461791bd16d631cc2b38a9504aa112c2268319063a1c540c34b678df61bf45b38c04978f28540e181cf240e471406886fb0dfa038c07280db01ce2f9c6028c1317fe2e7c60791e7224e2ff45b3cc0b0636159c54a4a15942a034406286fd179a2d9c5e7826903fe08e45e54b67942a2f349038be317e647145e3808716ce06ac068805b0df61bf49088bdd0ace2a5438a871906320c745eb91831792038c05c8751105a1da43c087c504aa112c22681878d0e00441ba837720f6061c0b0521197e647145e3808701a6031402d86fb217211745ed836906f62f6401f83ef07a21edc4168727002a04245d95207942a07445e6823d17a247145e381d317ae08e45e591db179e0c6c5f98087038e2f2407191f58356016c88fc72904b12fce06880c50dfa07b40f98269179d285635c86ad024604fc903921106760c348e2823d142a2f9c5f9835917e1285611c823d05be06ac0438a1517fe47d45fc831b06821e94407911e942b08e411e82df038e285460dcc6b06b2316a50ac0d1142a0c6c89a8359142f30fc8ed8c1a942b1bec37e8a15142d4846903813f2422301411e8c5f06b2313a908c0d1024604fc9039183047a300c1a78bfea41f071c0e98c04903320cc40c86aaa41b07cc18d826b04a5482e5fb81c717cd285637e85b9142948261ac8c2ca40f04fc5fd81c7187203440919183240b1c646175203869e30b2900c31b068146f606880c50dfa07b40f991bca3ff06045df51fd8b9a17028fdc039030602628fcc13f1825454606980c50df631cc85c845d18e20da48a851f3827e302a886c0d1019644328f8c3ef07a147168e291f323e147de40787a497f32ff48ed8bf8a3eb02fc06880e301b62fe45cf828f057147ce0e081cd027e1c6460951c5a232072c8e28bd6a3e3072c0e0813f180947be37e91ed854a46da397c01501721cbc39351eb8fee1e1a5dec145177944d637e8c19187a024489a51db83fe476a8f4c06503a204c28f2c1b7010e47923d8c81b0f611efe3d487bea3cf023437e828504c947961a0815f0f4e1fdc3b6516fa2de) (ReplayFast.packedGroup 6 0x1bf4635c65315452fbe15091e68f4b1cb464587a518f22fbc618cc3918d631325f7c72d16db31ac50a47a58e5a021c02d81b701721d4441687690f021f143d291dd18960c6c5b6910c8f4b1cb404381b700b602e43a8882d0f0230e43d28c4b063607cc12c47a58e5a30e404381b700b602e43d28a15847a316a3d2c0910ea220b4393874f10561d0c396808700b61bf415091e704ca09a45d8826b03da00e4222d1d9013211140abc15700291cb6036919b17de1c6439680e301b6039c50a82ab18623132396c72d23362fbc38c80930372021c02d86fb01721d3c3a9882b10361d0c3e887b9238a31346278bd90f4a31d48a28a14976709bc5d951c5810e06e48cd8bef0e32016c05c875310361ee43a7882b0fa201b41518b67238a461e63a834f18cd4516137849d17672ecc8ec4befa3362fbc38c918701ca036c0738a15054a45128c3d19b17de1c6404986fb01aa11741bd8369217206e4043805b01721d4c40d87b923e20a948c38c26a3e3016c5ec91f118dd2fbe8cd806d0e322fbc07180e501b6039c50a914518632d9c1aa8c0e97df1cb438c86fb233642e40dc808700b602e43a787531056206c3e891f317de309a041c08318592fbe3bc87b901261bec3d28bef0b8a127422e8369186147ce04381b90e5a1c6402d80b90ea6206c3bc87b90e9e20ac3e8919b00da2d9c5f791c58df642e43d28c6198e20d3c63051a7a40630ba61fc2db06992d9e04986fb16cd2fbe036805b0dfa30dc63a81f3069a0b6c1124b67893a04045b3845c8f4b016c1fa80930df616e42d983cf096e0da422f845a8e5b01b437e87190e5a477462082ab069a313417e835523f51cb638c872d0f4a0aa41508c2f047a313a3d2c72d23361e9437d80930dfa09a4019845b08be07fc132826b0d5a42e435a86530372021c02d80b90e9e20ac3a191d9238a02ac3afd16b02b226b2396c7190df6466c85c81b9010e016c6208bef0f4a1cb43af4bef8e3231041528c928ebf1d7c03686fd069a0b6c5f78bcf234e30fa8a2d145224e315a3d2c09300da1bf406c80e501b6039c3d28269004a035c24e8c5723ce2eba8ecc039013947165d182391741466e2b3919b0e3231cc15582a5180d466e2b3806d0dfa1c64639834d233630d462682fd06aa47cc5f3519b847a318c1a78c5497e7016c1b78bf2a317016c5f947558dfa1c943aa518780b61cb4618514581ca036c5d34c3180b61ee41e883ef186208f46284c93987a08f46144c77847a315a613cc33181708f46294c0798aa08f461a4bab80b6004c1e84b67804e035a3aac269175630e2398c0f3228909c611c8c2280db1b9437d86fd0eaa07140e38b6700da09c49028c7884e32d9c37d86fd152a01b45b38755038a070c37d831b17ae09c48c38c7684e31d540e280d304e2039c398806d063631d46038c7080db01b43aa81c7038a47745e84b6784e2036c07380d30e62462c3aa81c7038a2f648fc87310eaa071c13880db01ce070c5b38567190a302c0a18c92981709c407381c71922034c603c0bf083217d426747318eaa071c0e281c300da477437d86fd0e622f4490286fb242e31e2398c755038e071413880e701b6039450a8c0723f2159c3988c5a980f1c645edcbb1224e3242398c06d23ba09c406d80e70eaa071c3d281c5142a0c6c0e18b67021647148a3836f0ace2ec43988c2703be1fb250acc7918ea2ea42b38a1496cf2f9c5cd912717bd1e966258ba51892159c8938c468eab09c407280e317fe1d541a78c028eab09c407180db173e039c6079127181601b48ee8bfd0df61bf4602875506360db454a8c07088a121c53d475584e2038c06d8b9f01ce303c893806d23ba2ff407291c5228e1c2c6028b670636304c0e88bc902161cc40d191d88e63016c01e81f10e620962138c6e50eaa471403691dd228e06ac02d87a504e2070c0e281c701721d4441687690f021f145ed8161242247d25edc6fb17b642e45e8920f0216059419a831b063a2dac63c8c73089a112c009837506ee165c38a920b04a92f6e5ed8c4518e2042c18d816484e31e948e2806d23ba451c0d5805b04e2074c0e891ff233648448f18768a42305840b1810b06362f5a907cbd717ba454422651a5869e30fa138c06d04e21d543d291c523ba451c0d5805b017246941a781cf242546963a8882d0f8a1da48a381ab0df646940b1816100222f4418d8c712172113463951a597a24694903c6fb0dfa481618d8a9497a3460c62047598eb202e23d2c755238a01b48ee91470356016c37d87a5038607140e38bd917a20c6c05c8751105a1da43c087c5178a42e45f392050216057a902cb6d23f31c646454b6d8b160c6c2b3856922a2095c12c844916da1c5c19b921097cf2f8c2b38bdc978b1c6464247a58f4a2f148e2806d23ba451c0d5805b01721d4441687690f02466c8868bc52336074c2d7831b17ce30128cdc06d23ba48145fe4bc190361caa3d2cbc503a605640bf8755238a01b48ee9147035602fc062805b0df602e43a8882d0f021f148cd8bc121721e949078c0b22a2112412b845f012e09ac0598b9e8f4b07443d24bc1981206045e0519b80da47749038c40978b2f148cd91f917c5466e5e286fb0ace466c85c9219981604fc5ee519b8eaa4526604813f17b52f16036875523ba2f448e291470356016c0e78bd90636))) (q (q (ReplayFast.packedGroup 6 0x2412039c2710e4a31d401e86fb0d6a1ab424f80728e4b1c945ed803d0df61ad435684a700e51c961388779007a1bec37e8725240a01a403687191922312c0808bac8ef309c43bc8bc5093e1c6464847798d6a1ab41e6865317f206dc043805b01721d4c40d877901aa032401e86fb0dfa2a4c18d833d0e32312c8ad822484e309c450b806d0df6172c01e8087094e12946388c7306de2fcc2268c218f6e302641687c484e3285c03686fb04e2172a5d6c0910542035a22cc09308b109c60db8a17007a021c02d84a7094a02e43a8882d0f8a09c46198c3511530dbc2264271810e06dc02d80b90ea220b43e287810d5a1ad42538653094a00f41388c7f175a30242234271807a1bec37e827106362a4a138c087036e016c05c875310361ee445491db17e609c250bc4a9007a021c02d86fb16ca285c63c8c2f18e206e485c8c7301721d4441687690f8a30842264c3181fa07aa610c6fb217231cc01e80870e161c241b4801106da05846378241047205fc63d8c1d082a18bc02b87ed092e0f1250bcb6500b6021c0db80b9178a285c5fcc7191871285e37d90b90ea220b43e28a1717f1306e11c907897f300f40438719089a322a50bc751105a1da40db803d010e00440b2816104720c6c50b835909521c2c37d87070c022fe40ec8b48975b030c064808708be11842338c7d175a2fbc02a8c45241a02c2604c08722a2311411c91db1841301e37d86b50d5a0f340394b6998522fbc5d14b65879a1c9601e81578df61ad435680738ca62d4a01ec06d0e4a01cc01e80d901c6039406d80e717fe2d945b482a506aa0234607834f0942055a01ec7250df601b401e85ca97ff1bec63a908718092db60aa86fd035a453460282fd0699285637d908706aa31d23a2c6fb08bb024c22e4157a252035a01ec0730e4a129c01e8c7102ae314c626823d1865055e0398725094e318401ec0730e4a128401e8c7502ae315c626823d186d055e03987250942461c01ec073007a055c6268699189d055e392803d094a129c043805b0d6a1ab43298c07142a1d1405c403d80e61c942528b6d02ae00f406180d5010e2fcc3db82b9105a09ac3c0825682af055c39284a501aa01cc03686fd17fe31cc1a6835505fa48625ffc08700b6056c5d7c0b9142b1d4c40d87b917e5055e0ab8a1496db31cc1a78c62942b1c9435684a70d6a44320abc0730e4a00f425280d5010e01b402d86fd02b602e43a9881b0f721de48d381f317e6089461f8c72807b01cc01e815723ba313462041578e4a00f425284a70d6a1ab43298c9302ae1d160ad916a807b01cc01e91dd142900f639284a70d6a1ab4329803d22d5094e3858709012a119c24b86fd14f500f60398725010e056c0ac874504a600f45f78a15a34a310201ec725094a00f45d247458e4a129401e8c4684a700e4233809b0e8a20b43e98b6c80e71c9403686fb04a6038c0738073142a421c8ba8c0897570b7c50f4a158b5e45fa396c4a1094e3202039c72504a6038c06d80e716d202340728b65142a0c6c06c806d00e61cb45cfc0670546035a039c725094a01ca5b4c6fb175e421c5cf4b658df62ffc8438c56942b1bec50a908717fa2fbc5cf4a15975e2fbc624407384a6039c06d80e50e4a016c2508c8718ae2ebc1b78bef189207e441687b700e60f420fcc7690f021f140fc472d879a4512129c6fb0e4a01b489982528e2f100425b456981261bec22e837b004e116438482a316ce035c079908e84a728540db8725010e01b402d86fb01721d4441687690f021f1412981f921fe31fa2b1c1b7010e1cb2129c72500da1bec2e58a15010e06dc02d80b90ea220b43b487810f8a07e43a9881b0f720c6c39284a1190e0fd45d5825304d6158c34c8c548ac7030c0fdc0d5057107e618d81b7010e1bf42b4856322a2112412c88af04ae117c343800f03e207ec0fc826b0e2e057c0bf8337012e41ec5b28b6900a602d2605c31b22892f8e18d916a96db1bec1fa91fd096d28563928a150df601b48994a15836e1c94043806d00b61bec05c875310361ee45b691dd188e28545d0cba117b701b48a74ba1a3ba12845f98c4896db06dc39288a9007a2db43928ba100da1bec87f8c32974301b437d90ff18152db60db8157980e021c03686fb02ae30ac22280d50b95111604886fd04d207fc8c7415780b602e43a9881b0f7201b437d8bf30b96128463b403d8122021c02d80b90e4a01b437e82a123b62fbc132826904d607b40ab917518fe1d4441687270e9e20ac3a1808700b630845d6803d0889055e043805b01721d4441687270e9e20ac3a18b6d007a08e461a8ba306de055a5b6c751105a1c9c3a7882b0e86021c02d8c2317420dbc01c815782ae0262454c087036e016c05c875310361ee403686fb188e22a450ad0ff188922a603686fb17e631243d2c4a10b951cb608582df21211c9639687a50e4a04d463c875596da30c209ac755010e06dc18d81348eab036c0738bda826b1bec049805b01721d3c4158743026a316c34c8c91224e12745d98bb0826b1bec85c8c8500b602e43a9881b0f721de409a8751105a1e0403682a316ce324489a918a826b01b402d86b50d5a1bf461c865303e6089445482db05be04d45f147258e5a1e9462580930e4a30e450a809305421d523d2c72d0f4a038c0728c1b1825451635a86ad221b) (ReplayFast.packedGroup 6 0x1d4a2b4c6e50d5a00f435a86fd0ca61da45c4806301f215a40ab47698e2a302c37247538dfa287a396c03d0dfa2dfc5d58b768e2b1ae4356806d061a1bec6208c29179e0b7c0c390ff2305112e026807a830f1ad4356865314c502060958bd480db0204372871508960204372872d22ea0f3438a80f90df601b46028bd90e9e10748b48187133e060c5d4474f98f2301438586fb0e0e18043a98c7480db45d41e686e5228e01b418d9175079a1bec37e88ab152a159c0fc8c13105a1d4405c80dd01d62ec48bf841d030d1cb635686b50ca61c5407c80650dfa302c6388c070ad32a8c0ac89ad22ce01da231c72d079a127c3a787070e1618042318c791872304c648856900be03ac3aad1e303f1118e37d856708c61c6460287538baa2d22396c72d0e9f47e4639472d8e5a302c63c472d8ace055a392c4350cea442403d4715807a1bec35a86ad0dfa2e2418d8a95210645d4635437586ea04ba225c06502620dd600d9104863300f45bd80eb172102068a380810e2a00f45c08c471852017c03286fb06ea02e45e89087063231221bac03d170230a402f80f9188201943a9881b0f721c643d2836f07a20f9c03c801b026102068a380810e29061e02680f900ca01ea040cbfd188e30a402f8081017203ac62484a117a10206614805f007a2e0407c875310361ee40c38c4b0f4a12841b78c4907a20f9c1f48c4300a2020218cc0e1174a04d6026919280db1c64036403d807a1b92041c05b01162eba01ec06f007901ce13789c680db1bec897403d80e61cb401e8c4d010500f63968319007a021c02d86fb0eaa02e43a8882d0ed21e043e2806d026a481c63a8c71217231cc3bc844d08960044009845f02c209540bf826b04de2ea407a80b2826b01b418c8755010e016c39680b90ea220b43e2874f10561d0c01e86fb026a31d44548c730126449c24e8bb3175104d6036803d240d01b618c837523ba00f403686fb188204d42318724942b019c20d864307c504d609a837500da477438ac6fb0b962f4209ac37523ba0c646248c410eaa021c02d80b90ea220b43e284a10e3204d21bac72d06ea1c5401e84458df61bf454a43758e5a0dd43968a15185211145ed8bf8888b03542224a15847a1cb23aac1b7035a2ffc138472d863201cc01e86fb18ae1cb46268c2b0eaa314c1208c5d083601d45664755989a301a396c0730632315c39684a117b50c660398755189a0c64041c23d01050c6618c80730eaa3134613808700da016c6158a15017206e48ba8c5a942b1d4441687c50df642e462a803d010e1134225836d048212b46288c5d082a2b32392c7190e491d5634c80730632313c629875517b62fd23aac073094e2fd2396cbf5189d1c5618d8375847a30ba18cc03d00e62d948ee8c4d0d321bec37e91df152901ce03982a300da0c641ba81b716da0d5450a827086eb0c6403982a300ce00f403686fb0dfa0dd438a8355069a0bf43aa872d0202241406b47558e5a127c8a4472d981e04fc5ef471586ea0c6403982a323ba019c01e806d08c61c5438c8a168e2b31d4080877901ad118e396846308cb1c642b4446398ea127c6384375807a01b437d837508ca1c5423185cb0ea911961ba8319007a021c02d871508c61d5425084a508ca321a38ac37500e601b415186fd069a0bf418c803d010e016c5ef8b6717ba119605c88a918121d42231c6fb22ad0dd618c8073054600f4043806d00b6118c05c8751105a1f141ba87190e29118e18c808700b6118c05c846518ea128463c44658ea220b43e2831900e6477401e8087026a128425288a9190d118e18c8073054600f4043806d00b602e43a8882d0f8a1c641bacc7516ce2e8218cc073054601b437d8375063206dc5b683550b9609c218cc31900e601b415186fd08c50c661ba807300da119418c8a1718f245d46384a17a3ba00f403686fb0e4b172c2b4c6fb0dfa48146254319810e016c039846501721d4441687c523ba00f437d86fd0e322dac6208c7121720c64639446586ea01cc01e808700da016c37d846501721d4441687c50e2a31e445485c70ad231ca38ac751105a1f1403991dd00da1bec2e58135807a021c62581351152322a232c375007a021c02d86fb01721d4441687c50e3222a4639809324350dd603982a300da1bf41ba846386aa0d341a782fd24250dde5a485b516610dd63928375036e09c42538c7086eb1c9403991dd007a021c02d86fb0dfa02e43a8882d0f8a285c5b58c4118e242e42538c7318f20c662268a9508960dd41bb831d06321c54231846520f5285e03991dd0e4a00f437d86fd0e3248143d2cc4b094e3112392c07300da1e940db81b50e4a2f5a3d2c03d010e016c05c87a50ea220b43e28a1718f212945d0c8a918e5285e039808700b602e43a9881b0f721d4441687690f4a00f450b831b02ca00448c54a17a3ba312c252875310361ee48ee8ba1188d1e96039803d00da1c643d287258e4a317a3d2c6fb242d1c9603382f5238600bc09b4271836e06e463c407380e60d3c1aa8bbd180501ce138872518ea01b437d80730f4a31e2039c2710e4a31d40808b6b185e00f4043806d00b61bec37e81b900e602e43a8882d0ed21e043e28c0718e201a485c8c730ef2035c1508c4103e6113454a8255089600441ba8377063a0c6438a868702c2165c83d47798df6)) (q (ReplayFast.packedGroup 6 0x1b48ee914704ca055c0db91dd0546019c01e86fb0dfa2e045bd831b115e2a5445581f9105a1d443db80b901b20c6406e8b6516de07445bb844b171a00f48ee8b8106360a8c8b58643172e1bf435a87090572196c14786351541112e1b786fd115600f437d83d107aa0f9c28790890bca2e4a138c0f92249099603691dd228e019c01e86fb04e209945c48c73180a31e407c856712061d3c63888a90f8a20b43a880b901ba44945d4426580da285c0abc1d501f20a8c8ee80670e120ae4039d125053901b60ab807300da2fac5f8803d16f2094c11b8be880e701b40398157185e313c01e8b8904a6444a09ad087055901ce036815700e61bec843826508ca0ab4031813504a603dc03180910e121bf438a42658df6421c13291970df6421c15682530e590ab601e915484cb0ab40e3803d0d6a1ab437e8b8323be018c07b88af01ae45ac03cc4a70ca501ce0ab806d007a01cc5c78c3518aa094c225407380da055c039807901221c2437e8265019a030450b82530e2b0a7c38a826688cb024401e86fd170603dc1298465003a01348e5826688cb00f484a8b8280e7055c03980798e4a285a039c06d02ae01e40398bd080f300f45c18c3d00f21192396c699046e3092132c0910e121bf489b8264889708dc6114429807a46745bf4073863601b438486fd053601cc225826f139d01ce01e86fb0dfa420c0398b6e80f30c6c07f86fb210e00f438486fd0d6e2e0c62d80630ace228c12982991832271c13a8ba7009a02c403c8429214243ec5dd8c5118b213bc53f446588ca1c9602690968ad30134031919288cb1c2c37d87090dfa0a6c24b84650636112c2b48c57192209bc2b389c688971c2414d86fb0dfa2e9c5d885670896271a2b4c6fb0dfa119c4e08a7504de159c62d44658e120a6c37d8c3d174a312c624856708ce2784225cc1704a7013c84b415780da1c1c1b2406d8dca01b40ab803d171202fc065911683ab013c85e4187809a42f20abc15700da0344062803d0d721ad435686fd030e2e3c61a8755061a2f7416f8769188e09a40198bb30c9632348428695190d061e0ab806d01a2031438586b90d6a1ab437e8755061a11940e3818717de09a40d2803304a61de401e8b7f16ee2dec0ea8b6e84a71bf403680d1018a061c134826504d61c2c23281c717de06948ed82510d721ab43aa830d02ae021c0d586b50e1215a424b8bb30c96298c19e872505be30dc1298b68830f01b423281c70d721ab43aa830d02ae02fc065872d030e107422586b90d5a0c3438586fd034a1d4c18d8b9d12c51d4e6148ba5179e2ff40eac2df0306253a0c3c72d038e02fc06586b50d5a061c0268baf0c962f8c0ea44658d721ab43aa830d02ae01b40d580d1018a1ad437e846523b62fbc132826904d600cc3a98a170ef32ecc32590848ea7021c35a86ad0ad22ecc32587a488cb460c18d84650ea51d5603681d102ae285c06980bf01961ad4356807700fe007c211864b07c9075605f80cb007a44945c041878e161c2437e8497034a075418d87530e4a0b7c61b8bfb030e2e8a392c6fd17922f7c0c38b9a83ab31245fe8c29174a2f3c233818305be25120c3c18308ce25520abc06d030e31cc35686b50ca61c2c37e81571546159c0ac8c79135a071c0d141878d5a01b435a86530d721d540ea806d0d5a1ad4329915d010e02fc06880cb018a1c2c35c86fd0ef20c345b381c7030e09448ed8bef04ca09a40d2826b03da25343928c33179a2fec5b48c1506de042c0c1804301ba00543dc80988e4b00f416f8b7717961c9411d8be4929b1bec37e8a1d14a605644a641878d5a1ad432986fd030e2dac614831b15452d9e03680bf01a2032c06286fd1816285c5e8871504d10756356806d0d6a194c35c81d50eab30d43aa830d17ba0b7c531475583a247e20eac06d0d5a1ad4329915d010e06ac37d86b90dfa1de418681d5038e2d9c04a8bef030e2dac5b48c3717f60c6c075875515292dae16f916b06362f3a396c03d17020c6c3964b678d5a1ad4329870b0e12125c0d28b67186e2e8c5fd846704a6060c19e894496cf2dac53141d58d721ab43bc830d00da1ad43298c0b03aa2f445f78a6316d648223bcc06d01a2031437e81d1142e302c3bc8bd080db01b401e8b6d16f101b6036803d16da2e22036c0870dfa01b404882a104d20094132826b17de476c0db8b6717422db45d547a58f4a298c16f8c370d2a30ea5d9c0f9004a00745d7c42300f52eae01e8569171d2e86080849f01ad2db603680910dfa0a843bcc77904d115a601e8b7f00be15a25b5c2df17be2e6c19e825296cf1bf40368091054209a401291db17de09941358087036e2d9c07c871496cf457401e8b8f0ad2285c5b2c101143f128406b477981f21de250bc03d0e322e523dccbc10e8d1e96384870b092e1bec37e8be717be2e6c2338a75067a28ca3bcc0250e2b007403b4569807a2e445be8b6f0086119c0708463a2de0272036c6b50d5a1bf403686e504e245d4329815702b62a8a036d147007a1bec03686e50e2a15a43bc8b8901f2317c1ac84630b961d3e01e8b89079a01a437d8bd90e9e107403d804d22ce2e744cf4463894e118a3bcc6fb0ef21c6487f8c8a8ef30c6c35c86ad061a1bec37e87690f4a2a543b486fb0b961de23d2c4a708cb11943bcc56717ce0b7c61c47698636) (q (ReplayFast.packedGroup 6 0x1eca39ac7f70e690ce640783388e4f20b439347af905a1eba382c83b0e0920be41c8704902f20c438247a1905e1c123cfc8370e091d6e41a87048d57205c35543398f3e0ce239ac7a10671043e3ad810e802b1cd400a472b8e560052393c72700291c8e391801497170c6c0db8340942b127c50a4b8380ce470a5c0c09121a111560498454816b023405a40b1811a02c2116c0670459115e049845688b7024c22d423580ce08d2118c067046108be033822e8467019c1194269812209a2130c09104c1098e048826284cf0244133432d8dfa0cb22bdc6fb0af515f637d857c8aff1bec2bf45798df615e21efc06907bd04de032813680ff018c03f40af811a02ba056c08d015902ce04680b282630194098407b80c601ea197c6fd065d0cae37e832a96fb023c8314177811e05da0bac08f02e905ee047817a8b031bec2c043e180d20f821f1c06907c5219601e886496f70e0485245f9809e17e25bcc0fb21192dde028909296e700f45ca4b6f807a2e4a53ac03d1721287601e8b8c942f00f45c547b9807a2e0a3d2c03d17011e1e01e8b7c8ed700f45bd4769807a2dda3afc03d16e51ca601e8b78825f00f45cb407d8ebe01f47db8ff31e523f7402f808703e604bc7a881ad01d21ca47f98a1d0f4d04be7ee81f31e52021c7f98e6f025e37d406f826f008206248a5412f825e1ee212ac6890e2504be03287a480fb1d7c03e876b025e3c7c7cf8fcd1bce021c0db831b03e609643c387f70eda09544f98b9a825f04bc3b48a170f9a07cc11e8d0714ea32a250bc0871f3234a479b8ddd063603940c1803904de285a097cb89025e1da65b78f14825f070c03281b706361da409781f3020a1de411e8cc3031232a23b4c0891bba393413781090312095c3b4815e8ed71d7c3b58f1f1f3e3f3404381b7063607cc12c87870fee1db45c78b9b9e7e2e6c72c413380ca04ca5cdc087021206040af4b8f80ca070c097801b020a2daa3b5c07d0ed62e263e68f988ed701f43b58b8916de2e3c0f981090ef2060411e8d06971f08f46614b899a522e1e79b8b7f828a39323b5c07d0ebe1dac0f981c300ca04bc00d810516d62dbe11e8cf496db0d74389868904412dae078808d0ef205fc5b5476b8ebe3c540e18065025e041400d831b036e02245b6817f02be1dac40787850562095a5b6c0f1011a2dae05780ad0f0207aa5b4c72120e101f63af807d1e3e3e7c7e68087036e0c6c0f982590f0e1fdc3b68a1d1bce09544f98f3f03061de40848e5893e701940e1812e84ab021c082815f0312396203ec75f13e609541ba8a1d00fa2d9e02782371ee501f603280779bc23cec0748f1b010e017c72a8041047e01dc03e8fe501f610bc7f08fdf08de45ca12ac05f011207cc1ba8a1d16ce370c78280df04de06c412a4a7581be09bc0c18a7496cf07cc5b38065046e04bc05f807714fe013c3bc81091c892d9e082877914ff29fc0c181811b3d29fe6e681891c6d29d6044831b04b21e1c3fb874b0ef2000c04c4779811206dc18d877902bd27ce7cc8f15011206dc18d83751e6e03a450e8ddd04de060c12b87870fee1d2c3b689f2943b0134032919286eb01940e18374942f2edc12b47818e4241ca3afc75f0f023edc7f98f291fba3b8402f8087036a07cc3e28f5101d215a4394cdf504de095639482548f8b08dc1298f8c8f4b013488247818f4a3c7c7cf8fcd0f023b123d2c5690f4a017c3e28f1b1d7e378406f82371ee6013c1298f3b028225367f1808700c601dc03e80fb085a3f847ef846f008a45ca3e2c08903e61f147488daf036e0c6c06f826f04b21e1c3fb874b0eda253474e818313e70264001815e929b094c11b8ea88f8b1f143c08f05027238823e2c781046e425c0278f0e8f030b7c0dd81f301120c6c3c047a59f323c5475a8ddd011206dc18d810b04de095c3c387f70eda057c0c48e4c8ebf1f143af8d290f4a3ad2451c089011a096412b81f104d645f47b347a5827639323afc75f0f4a021c0db88a30f9a3f32481c5f70e2522ae0e385e703d50f9603483e491470c6c0f9878184b21e0441687a324011f3611e8d368f8b3edc3dccff30f4f08f46ae47a599ea08f478f477984b21da68e4876a8ebf0b7c762823d19bd1d563fb87a68ea73fac3a8c23d1aa11d3e16f8ed48e5b16d44f946e58df61d7c5a944658f521f320bec0b9069e01b2039c08501be09e4021809880db01cc036808f007a1bec37e8465038205f4011801b220a2e3c5c4808b038244b40bf913d223200f45c18b77233e2dbc5b9805d03760104372916f01311b9601e826b04de46d45c0407380e6019c0369119011e1bec35c86ad0dfa11940e0817d005e470c1ac830688cb1c1c1b1806d02aa0c3c0bc4135811e07345b240b9807a2e1a039c06d22321ae4356830d02aa05e2036c6e5026a01b405c8073189e00f45c480f723ba310463980670e161c241298077183a0a64026916700a209b45df8ba90e5a31ba039c03d171203dc8ee80670e1201ca09ac0b9026a1ae412982d6826b119405c803d17061bec09a8a168e5b12640c48469125d119605c806d23ba019c38480fd089601ce23280730e2b03f415182b888cb019c0279104889700f41ac8b8681731c1c05c836484cb07f411041f9817e055e06185ca817302e4036803d02ae2e2205cc0b9007a2e3c0ab806c8173) (ReplayFast.packedGroup 6 0x11bc8b84043808601bc0218077170e061c67a8f0500c603741388dc2830f2e1c021830b00ee1d3c0c347798be61c4a3a7c1f30ef21d3c53f8433106d29fe06c807b009a2f023a7c06304e229fc1a78bbe830f2e1c0218077178a1d3c0c380eb1af11e16219807e8e9f341c0c38bc48087010c3a787851e0a051471047858e9e010c185878500ed2e5e0e985c89727040415c4b6b815606923c2c1f300be2dac1a78b97171e1e125b5ce65028a3d1a3c2ce6f028a3d423a7c077173a01dc021830b06aa0d640f9900f17520d64807803d03e60c6c12c878523ee06dc1a082db0e9e39940e181370212006c5b54043861607cc03b8b87008633d43bccb93174e2e6a021c30b00ee2e840ea81f30ef2010a41bce651e8e051c815477983aa018c1388a7f0ef20d3c41b40438ad229fc6f680431f092e1e03b83591aa201dc1ac8f2100ee0c2c1ac856906aa2ef241bcdf500863e323bcc779175e04240218d9e86170c2c6948837170d0e161c283830d812f260449130971f022418d911e861701dc0ea8f6703e203e478a8e4d02120c2c79b813903023eb475a8779174a3eda185c07703aa3d9c7268f1503e21c946ee830b171d2f1e1298f7300fe08ec21a8fe486bf0d7c38943df893e0f7a5e2cbc501ba03ac6fb4bc59b9a03847ab4bc19bda03747a34bbf977e04243bc8df501ba3d425dfce3701ba367a5ded00f03e62ea25ddc4d70ad52ede0c48e5497670afc1694bb1867a09625d4cba91bd92ebe6ea830b1c892eae1ad871297530c2c7324ba7869e35425d2d1231747006c84a4ba19e0a061c6e18ba1031a38825d0c04303aa3c3a5cec3591e412e6e6ae87790212330a5cbc1b7035a3d425c9cd070302330a5c7c3551f6d20de41b8076929b169c389483786b23eb23a8c34701ad1d2e15281d316c901f61b583ce80ef01dc7f580771fa601dc790807d03e61d4413791ab23d6037c044805f0e9606b43ab475180ee37b403e80770ad21d423d1c4a707b901de03b88370f463f341a88f3f129a2e3c6a0494d9bce3e7c78f8f3f030603740218f7d009e021c02f8e590082051c84a910b200a03ec21690031ff220c6237882a808709d402147a3906e01dc03e8831129a3c6c6e181f31c4203a40c680410f45253611e80e900be2e4c6f08d37172e3afc8918e550036051c4a64b97827239525cac46f01352e4e5c98037172a2e5c0208045047e442c740842f1ce52e5e5cb81471b3d2e5e5cb8df8972707cc5c98b9b233236ba5cdc1f3172604e46cf4b97847e442c21b8dfa972b32a40208cc2972703a40c187a384de1e8a418c07710620d44782483180fa1d2c4188f3a80fb3c5403e8f98906f01dc2b488371a820d445c78f3e9723127c1ee4b8f828a39625c6c62f17131bbc33c48378ad22e242b48077106e08f467a8b8d0e950a5614a8712971b330c09c919919bd2dfe3cc87a096cf00cc1e248a98dde156241cc201044120de03e8f148ea7144c096474b80fa07cc03b8753106e373413780df235647ac3a58838906f07cc41b48a386f20f9241bc3511bda399413780df031201043d14753847a20dc1a887250ea520fe160833090770dac1e848399b9a29fc71b8041013120de2b48d06905b19f43ff407d80ee01f479b882d16fe34a241ac62f078d20ce0e79190905b3eb407485691bba09bc0c180431ece013c84a80bf1c9a04e48ca8eb48f8b0de41e247a781ea121c0584043808607c43d1c099176a46aa1bfc37f06fa1b0212bc053052a123c058407d80ee0d447d6407780da01f416d825700ee1e8a185c189061501de3d382570f8a20b403b47cd905e1fdc2ec40778f9a018c5b38076905b095c3d3806d00fa0b6c0f9882d0f064684112482da35620b41378dc28f8b095c3e28831846e08f47b982531a6d1f1612b87a700da01f416d87c5046e08f4787825319e91f160f9882d0f0a47dc11e8b8b0f8a3572416c25923560c6c1378df48f4f095c036807d0f4e0b6c3d1cff31e3e3f3418d81f30f451e9e2b482570f9a095c2b4806d00fa1e9c0f982db047a33d418d87a3971609648bc87a2861704243bc430386061acc185477d8efa0f4212bc06d00fa0b6c78a8fb71f323e7c18d882d1bba09bc12b878523ee2e2a416cfb71f3201b403e82db0ad234a45c38e4d1e2a0c6c0db882d02fe04248f2482d81e2228c3c291f706810026045800888c70214231482b81ba45ca411c08923ad1c5e07387169037022c454481780c2468a40ac655216d203e37e90c0901702148ec4809807a420a203c409080d1886362862082bf021c0af409d810a02720b0c08702c10596043816487a301841e84099810a0262224c08b08910f3e03083ce87ab01841ea43d380c20f4a0b1c08702c5089602f8224825b017409644478116111a04dc085013513de36384f689f71b1c27d44f98d8e13e227ac6c709e909660448258889b022c22646e38d861b8a373c6c30dcd13ce36384f284af022412b46238d8a188a30ec6c50c39187e362861e8fcf208c3f3476390461d8a400c82310111ffe41988168f1720cc3c5472b90361caa3aec81b0eb91eae4158bc68e4720ac391479d8f561e723b3c7ab0ecd1fde40087fe8fe320043f847e990021fa23f0c8010fc11f3e40a87ce8f8720543e147d7902a202a355c83f0d55043e41f810e8f531ea43eb47b38f52))))) (q (q (q (ReplayFast.packedGroup 6 0x36ee2cb858b1195218643088689b6f02340488d298d163772430cdbb1a520c6c430431f811a024414d82970cf61c44346868b063d34de2a48500863f083c3618de1063e1a7c3678881111a212c69b83350b2e429a18fc86911a60cd418f4d21811a024404781a1034e0d64388829a863b0c744574ceb811a023c2d481a697db02340478e3291bf1494674431d818e09ac05d82b906392186046808f17da34a218ec31d0e1e0c5449488df018e03144308dc699d32efc3ad4861818a02ec4308dd50b3207aa430c0c501760234047886903d616842d188e911a6047c04b8d8a863b0c5449488df066609ac7228019063a0d6484b8ce919d636f44308db699d7031c015822d0122023c7888f17047a33aa674c019212e0d6446f80c7005608b40488ce91ba6379470b8d2104863e5270bc239046e34ca6f2c0c7005608b40488f5f1ee208f46894dd399d20d74389801906b200ac13582210c5a024433182b11fa133a61a88359066609ac046831b19d2374c430c89310d21b3c4304ce984ea09b46f2486186ba1c4c33d801900562db4469831f8b2e2ee218ecd51062a24a446f83330d863934674831d1b76212c430907f057a207c3cd833d063d0c7618d831d1c2d395635f82d69c2f243c4498545105204ac47d4ce981760064047909510d2243c0ec8e8b1c2e04ec6744dbd811a023c13a826d1b79374e6e9826f1ef12ee63618bb89c9b1c841358e2d818e031405d82b91b8f0d341b24dbb812236ec6e38183031238b26e3cdbb011a02446c981811b8d391606380c501260d340364bb9977238de33186e29bab375443448df811a023c46f8e338b4a079c0d248df811a023c46f88d31c3316ac0d348df86661b0c3438e191bc216a446f890f0a6e38863ad8e1d90422f7a46fc6c3110a237c70dcbb920fd3866046808f0b06069a6fdc4d709e9379e049808f0b36379a6fcce011b12060c7014df78daa437a6fac4d50a4e13d26f6c5950daa04ac293811f0a32436c27a4db7811a02440478db71e1609bc7864de789be15fa6f0c08d011e069a6d4c71103492fb65f682df1c023a2c0c68da89b7316bc2b64bed811a023c77e8e19031a36e2191c091011e0c8c5f68b7e9b770234048808f1b763bfc0c68e1a9bbb086c14e473f85ce1cfc3714dd582b224126e7c6bd05ad372e34088789a6f197430f4d29811a023c6948d3690531b3c4144d299a5238cc0c48dca8e731ce44214d379a6e3c0a414c2e721c61cfe39f88289b9b05645bf83209b87133c24b4dc18b6615b26aec091011e3c947eb831b20251cf639e84f49aa300a4062813697c72f8c3ad4c23984613ca5e5c6c3179534de70e818d1b8134a60c081831b31341e0c48dce99eb0a9c102822e99530a8c648420d80aa02c2105c20b041a1b02649d1cf0ff6176a648c1fd045d32362e480bf09991c8e1b783d5089b308422645d780be07bc39145d38ba6175c6bf4c8b81e60a140584c8781fa071406b4c858b4611f43894c818b8a15ec27f85ed0ab531fe0e380d698fb127c2654c7b85420a0c130c1ff04c131e632b862320ee1b8a63bc46708c2366a63ac73b104931ce6d181431b111a8e11e8eb885d703fc0788da085c70b8c35182ea976b09bc04c8bb523a531c63fb882e98df0aac1164c6b89161332631c057006931863088c5f8db61b0262ec1c9022204da62dc29318b303cc0584c5786860b1c1954c55867a417c834871a98a716ac05581a898a30a941a64c4f86ce1d2c3024c4d89aa148427a4c4589aa3112625c8070c3d31262da91b9188f176c3fb8844988b14848dc84f50fba210a621c5a1177931062d08500987f0eb42844c3d862a30ee16082d49873140461bc6bb0c6530d626f90fa9867137c2804c2f8e8a1c4a1e5cc2309f50f061e0801f079530ae3cf873b0d3930a638f8712984f03d40584c258d7a18e2611c7e1105d307638e8712983316cc60bc5850bb530562cd84df0a05304e3ed88070c3a1a9427945718b7215c2607c4df0a0d302e10d82d6980f0b0416b4c058d9615148714c03876614225ffc68917f12ff62d790f297f70ee431c4bf98b321bec5de4bf58e42079c1b14bf186760cb25f5c59f17d52fbe3fd85d897d705bc2bd4be98766431a5f3c60f00692f9641390e297c71f7427a4bdf8d96438a5eec7af0fa52f6e2ce825497b3183c306803497af12a42ec4bd18a6e13cc1c581a90936075c25485de979f137c2bc4bcd8cf61c4a5e5cbb90dc12f1e160832a978b07fc1314bc1a3aa1fbc5dfc82121c52ef63908712976f0aa419491b6975f023407880d697530de420983dc974f01540574ba1a3021eda50fc1c701fe287a5cec05d0a264564857812c9737063404c43418eae1d541a04b878b4a06a253fc04d015d27ce08889f2906f0724088817490631a3424c46038aea2df22fec6030e1e17f23d1c2a505711d3e08b82c102e91c9607c85f180a217c2138c22105860b520c3c3790f450276070804508de027203bc175225604642bc404380ee010c7cc81871a6e09c479d81451ca90c2e15c80d5099509c61ac8fd2830f3c6c0c38f3b03aa3dcc07c8063010e017c1388e55212a01fc6f08147008e01447f18fdf086620c47f0418780c60c2c7f0818701c209c46f0430b81f22f1a0c3cf1b1fc2021c02f8725212e37841aa803700a22edc7ee8fdf036e) (ReplayFast.packedGroup 6 0x15427b9c5a90a0d3dc6065802320fa05da7b4c59b0e253d9631583c4911712c44454f5180d2018c6a783f31ab13cde034806319960fcc6604f2580d201940318ce707e6337277fc06900c6343c1f98d0491b31a1446c4ee388023b8a3e6cf510f99242e0318d4c917f01a445f83f5080239c245fc06900c633041f48cbe90ff01940318f2490c7161441e47cd8f9a3cdc431854d117e1bbc38f887e911f076474b487f807a019477f8e308f9b3cdc431854d117e1f3443f890b11711f3679b88bf0dde1f34258888e921704ac79b86ef00ca018c66b488f9116242c4784863917e218c79b85531e6e1bbc33688f7111e242e0328063119f04ac66b48638f9a22fc7b28f370dde1c7c2a9866d11ee238c48584af007a08f411c888f09aa033405e8065025637b47618ea710c6233c15c829120f9049609381250e5d3d9679b88bf0dde019c0318f651a493d9e33e831e9ecb3cdc45f80670dde019475980671e0704ec72448bf8e3e3cdc3e684a900d2018c78b88bf0a9a10ec1c583151e6e147c37986c90dae223c471890b11ee163426a812b1e053c5e36c831311fd22fe78b88be9e3b0fd41f98d869e2f1f3403483151e3a3c5c1fa9026917f1c7c18a86f30dae22fa7afc68b0e253d56034806507ea3bbc09f8f549eaf13542794f37862a3cda7a8c6d906223afa7a3c06900ce018c6938f6504863e727a0c06900ce018c1f884091a4d3cfe11b82391a893cee033806500c63cec66981491c0d3cee0338063028604f465b48bd917a23c42a188b8917b14b429888bc8f9b0c543e68f1d00ca01a481a90271db6143c79d86d711ed3cee38f86f49e6f033c06580651e6e3cec0a185c91db53cee06780cb0b9240d279bc0cf0196018c2e48d569e5335540a08cd68f9b3c743e64f259c623c9465d806500c63c9e09c8cd69e4b019471880631a0138c6718813f028a382a718ce3102763a5a790c2250ec204b278fd07d10c53c7606780cb0b913c6e09d8ed69e3304fc7a647cd8f9a0c5478c4f1780c6355a78ac06500c63394686813919911f3606580cf0b923c6c03283151e2a3c5c44787cd11ed3c6e377843120613c6674090309e2f01a403386d70ca13c5636c88fe9d173a2c86a4f11827e05147074f0f8e2616a42d583c29e1b01a403383fb04823ef2785ccfd047e33fa782c24104923cca72fce5f197209047234f038a32436c2794f019ed2090468c4eff819602f4013801703d616a438982d905aa18b435f82710a0e1a341e24efd80d201940318ed31a9e04fc7a24ee1847a08e47bb4ed58d16086c762cc2505a53afe0338065057e0c2275cc06500c63b5c6a9813f1e913ad611c8d809d530b7c28c4e9d80d2019c327c60b0c9d3a4603480631a9e08f47f44e8ba1b21fe2740c0cf017a133a739c43700fd39be0e481309ccb167c0d44e5986d60fac1e74de5809a3792726c051223939163d887c69c673d0411e8f38976b11fc3b6c37b08a915d6084818902c1057e2ba9100800b08241164003863609bc002815f0006003c5da40058eda454c8f587491046001404c4e2d8ace059270dc1b5021604b270bc351065537d60dd812c9bcb03bc03d4ddd80ce08bc01580d69bab1bf43894dbf8b4a1802622c58d188936f638881a291c3182c4704d5d858a0b5a2b5c5850b6615aa694c68d01560a6a690c3a5076e00d2408c8011021243e32d8db71235240636b88ff8e3e1bca13bc277115d23be7ed8df304de3fc2474d0d90a3122ee2ca811f1be909de13b88bb12512386335863291bb18d435e82d291b3084431148bb8e3e0c7406380c501760d3415c83609113024c047859f0af921e643c8db108c236b243cc46708d23b9a3e6c12b1db51e7606480bb099d1c560638705805608b2191c4af0f990c7e63885da84ef224c6a88e45063a21e418f888911b2379c434832304ee310c47f42778d86031c04680910056023c2c58159057a0ccc78c8dbf1d1a09dc382879d06420b7c1168f12864721e418f8d51063a222443482bd06661b0c046808f0cf61c3445d858b02b21c141918dbf1d1a1e7413783211e3a0cec16f83630e2a3c4a45dcd51063a0c7c46c8de7019200b400c88ff11ba23842a485f511de22ec1ee90b102563b4c66b83f51dad23866f388e11aba14cc47748e1818e03141a648dd8e1a38b246cc8e910f20c7c44488690666165436786c31b963482469c6bf05a922265f6890e90971f84279431f90f20c7c4258ceb10d1212e44986c30126023c434884b0b0616342c288dd20fe15f42bf881d11b216bc26990d921a9212e42588e90a6e075c19986c30126023469487f70bbe12a482f881f0ffe19ec34388d3110b16ac24b431f863a36f447088851bce22240ac817f0b9a031405d808f063d238618e88791b7a1b0c2c8833311c21a1470d48e18b220ccc3618e1b0126023433d868711a6238447485a707721262470c5cd0192031404788e11bce24042e381590b663c9a6dec8790a6e16446de88929ba71ffc6e3c81f0dcd36f619986c320be207c6e587fe9a53209c82f88929a431ffc40f853f21c50c7e0f581d91e010c766a8831512520c74457831f10f12236382879d2365212e046808f03410c7e0468091063e34a4446867d1a42212c19a88610b2a162c4428de7111121863658bb8863f0c7c063802b045a0d641a78d2110c1)) (q (ReplayFast.packedGroup 6 0x1a40318d031a120fa468243d580d2018c1b88d631ae20ffc6bb4371917e35b41f48d8086b732ac1f48ca483ef01d4008835b03ee01a4031837107aa33040318cbf00c61de42fa83ed1a1e1bbc2f985d317860f9c259c7130b5e12ca1eac37100ea00441ad806900c6353c6a68d0107d217d46a9437180ea00441ad81f707ce01a403181b306e202e46a78d4d07d20dac6a985ed07aa383c3e18ca29c1f016404280dd0eb10f5603180691a9e019466b85130f7e0f521b8c07500d2018c1b88cc08f8717cc38980cf017a122c265437183ee16bc0eb835b002201d45e187c307ce018c65f83ed19960dc42594bc38bda1de25b8c06500c6336c1f48ce0917f0fcc7cf47c383ee174c5de477980c622fc66245d38b5e033c065806500c6009c01186fb0ed21d148818513101223b2259c70d0e2201c4300437180c61bbc66542e187ce0194031876919b60fa41f68ce119ce17b42f986ef0e2601c606780bd16e100461ad81f707ce033c05e806505c20dc4008807107ea0fec70a8e85099217d409f8e3c80e3018c1f38027002e0f0c06780bd00ca32bc79b8ccb0a263314264854b1eb100461ad85d30dde19541f3837103ee0b8428f80cf017a019c032805909660fd42658e0f1c9e2f0c0de8513108e23f4038801089670dc403182e103ee0194657851311920f9c06780bd00c6132c2568cc486e307dc17083e706b6018c3af83710966168c72587c31c7e0fec3bc8e849c7f06f40318059198a397423a84870bea330c64b8cb322b2037439b47c383ee0b841ad85d306e212cc72585130716147c32a86ef1c7e103c3e188250dce23f271fc35b0ba638fc2594e419b2208f46ca4e3f87ce168c3778e6307ce19e43178e4100ce08f41218e3e9c83019c72382391c81398e031875f1cb73e545d54e4b8b46018c3af83e700ca1de470744b386e20b842e983e706b612cc1fd8e4b00c61d7c1f38e810dde398c72d8f95175613fc8514e6380ce08f47274e4b819e02f47c244b380c6033c05e84cf19890dc60fb82e10ba6018c1fa83f31996392c0318e5d0c5e32d425983709cbb02140458c9708fe330a1b8c06300ce32dc0f78065195e06f402c91652342089411b82df06e1392e17083f50ba60fcc0318ccb06b61bbc28a42e18ba60d6c0348e5d1cf201a40318cc1081639fc37780671c960f9c17086789cbb0d6c1f38fb70bda01a40318a1d0ef137ee38986ed0ab5174e6fd83e70ba6018c05c835b019e02f426787799c861de2728c5f51d0137ee03480631976398c1fa8e668ba701a46fd85d31cc537ee0318cba8ba7018c05c871107ce009c00b835b09fe0f0c387859d1ee211ec24181f700ca0fd476b90291e46144c2b388ec86b70d6c1f38027002e174c2d185a1078639446fd4e578d9a438a728c06900c6394466084031ce139461fc83eb197d174e2e9835b07ce033c05e84c9090622f46fdc06900c6331c73d83ef1ce90d6e2e98e5706b637ec1fc8e51047a3972728c0671ca1395e03480671c960d6c0348e57047a37ea7bcc23d1fdd3d0606780270e8a0d440364dfb87ce01a4031875f1982331c1f58cbf1c8637ea741c3e7117937ee06780bd177a133a2e9c0690ba637ec73d84091cf137ee1fc83f51d05174e03480631f9a33021adcdfb07ce033c05e806900ca018c1ad85d31ef2353c66b8d5507d635342678e430bd23d027bcc5d31bf60f9c06780bd00d201942678f79204a050c7694f798ba60f9c03283ef07f2407472185e91ef1174e0348fbd0ba60fe41fa902e8ba74094204902286b707dc1ad85d29faf144c7acc66111f910367ac903d081a40fa7acc403080a41327aac3ef07f60fe482245d38b5e0d642ff85d291e30fe47eb45d387ce3a042e98f55117a01940318d0b1afa338c2ea851311e13d5603283f507f23d6409f8ef28ba70f9c74080690ba622f47aa90488ba716bc034806500c634146b985d319ba14344784fd787ea0fec82a4e43819e02f47214fd3855e08f47a3446388c604a44394d43846e350a7e8d0f523993efe2d183c29f7b01a40318d4f1aaa0fc46a94f4182823402689c26f04f2344a721c485099537ee0678063004e1d140be4cbd8b0e37ea5dac027002e0f1c34483c296e3132c402c6890cf11aae0138017078e09541e1462187ce156228ac3e70cf1144603480671f7e3d047de437386e61024205904c86e74124206904a83ef07dc034806300ea3302170c62f0472390a0fbc07503ed0b7660a85ca83ef018c66483e703ee1f3445e8559198d07de0318067196e01946578cbb019e01647e88cb3035e050466385e5198a22fc79b83f307d203ac37782dd0a2214540fb82e1010a022c0438c97198632c42bb8bb486e332f41a78cb885c306bc3ab873305c107de0318cc719761bbc0338cb716e207bc0fb81f5196a201440e862f0c421b8448c42e1825608920fac1f703ea1aaa16ec06300ce32dc0328caf16e2016442388fd002345948af83d500220dcc1b8909105c20b7437086ab10393f462f385eb1f9b331c1f88cc49f6f0f9c7404f9f87da359a7cec60b0c693e6633c86770c1618e27cac0cd017a19e434582b89f1b30243bb4f85899e3a12326c6510d5e19327beced1027e3d0a7bcced9027e3d2a41ac027002e20d274dc62b0e2538d603480651d3604ec71a4f778d1a02ac24d455189fa) (ReplayFast.packedGroup 6 0x9c00b83c707862ed437687271d3a1bac2ab46ed8dda156c471c5f30bee3422466c0631e821daa393c8e3023e3c7a32fc6eb07ce152c3e685130e4e23d432f88a980c636047288d0e8e4f3a7447b451582720042231c011027203b41f983f507ce01c445584630a2a1c9c4548efe8e4f032c05e8063004e005c7a081eb06ba1c9c1e183c509fe1c4c315868b016232b2393c3591e82019c0318017004a16ac389848f0d1a327c6508b6d046e327228ac46301da0fcc1fa83e700e222ac03186ab0a2a3d042fb88cd0e4e32b2466c6ef119a30be3158678919b3d04389472783ce349a28ac3e70d560fd40338063004e005c67e876b1dfe1bbc72d8cff0a2a0f14317823719f5145603183f5193611fc1f38eff0dde12a433c90cf0aad118e07683f509520f9c0388011020e22ac0208c7109fe233428a854b08c63bfc39390cf0cf11c9e031876b00ce33f41f38027002e0f14315862f19f608dc5d58cfe88c713fc1f38027002e3d042fb85e708c60f1474d83f307ea018c6bd8f1d08ce144c46444638bce038404a808507e60fd425483e7019a019c0318059004a117c84f868d04c6118c6988d7b1a761c9c78e4463810a019c0318059171a0d642318d231a8e35046998727837a0dbc393446380c6016468984628a2b13fc1f38027002e009428a8f4106ba0d643898c2f078a1a345b68b8907e60fd4033806310d930be1f983f500ce018c315863110db34c46a482371a3d145627f83f507ce018c01380170ed63bfc3778515078a18ac43645158952433c28a48cd80e203b44558c7109fe033c0138745190a23341dc87130dda0d7428ac3f50a2a3bfa466cc2f119921b600b83e7004e0f1404a80631dfe18bc72d8cfb053e33fc13c8875095621b2642c0cf004e11f422b4c2f81da01c41fa80cf004e30bc77f8cab08ad30be03880ed115631c401384ff07ce005c64283c50c561c8401380cf185d32166388027019e1d141f383b9216a3212638c09507ea0f9c067806700c6009c00b83c3176a31c43a2847b194632fc3778835195633f467d8e5b046e33fa655c027019e1d146554cbf87ce0fd45da8027019e02546388745002e0f0c23d8ca31dfe32ae2fb8c8499470f9c6fd4c7187ce2ed40138017078612a406580bd18e2427c2d5855b03d61bbc77f45d78e860dbc2eb4c71804e005c1e18bb5092d2f9663885de921717942ae85c2919b12b425888cc8e4f1c9c8f0488b831a06046e24071802204ec03842dd9a320d646a14071802204f40318b6f115603b400883e70272342c16e8d6907d20fb46be80711b090c36344907c80e33a0403885e885bb018c00881391a16019c6968b6f11560f9c06580bd004e005c4858d7d05ba07ac1ae83511abe0b7c78783e700ce01943888bb50a06222c35886bf06190b761f380111156018c09c8d0b12162dbc06780cb0d560d7416e85fa9217018c5b78e43194522ae00880631156242c09d813d1aa9242e45580ed00ca018c66b83f91db122ae008887f00c603b41f380651156335c1fa8e511e3522ae008813b1156018c43f80ed07ce242c1f48e511aa522ae031801102760f9c43f8e511aa60b6400b83e7004e004409d8f510c5e0f1441a84ff004a22ac34682209157018c43f80b91206019c03180110276349443f80b900ca1c4c1ab83031a960b7c445448d804e005c2468be48a2311d426541f78be617b438940ed83ee03b4008806500d204ec76941f783ee03b41f3806906b232fc45585111ffe10246558ffc8a2322ac65f81f701da0f9c655823d0a2132ae7218caa91570f9c65f80ed03ee0d647288d05171a22aa693c0cb017a005c0f580af0bde123c5de4d0586b201a40338d051f8208f48004d0588163c3265fc1f701da01a41f38cbf081a39446534cbf81da00440fb8cbf027601a40328ee31dd932fe1f38cbf00e30c540384cbf87ce32ae06780bd099e01a40318a1d0bd1329e6538401080a412a653d03b081640fa651c0cf017a17a426741f781da07dc71a4be589fe0f0a3f4c6cd0a2e1fa45f24bc38962217a455cfd300d23d1c11c8f7a83ef03b40a2801081db01a4031801100ca353c66e81f701da328a423c18d108d1c9e04481f30e4d211e06e809a81db01a40318bc31ae6019466e810707ce22ac0768e811ae103b6031806900ca33741a88d5b0376019c69383591a7e0b7c42380ed2122158c0428cf30336329a455c06300d2019466e8107178635cc0f3884780ce01a40318d2700ca337406580bd115607ac6ba835906a217d40de8d3f1ab635c407682df108e42425e1c06300d2019409e8cdc83ef0044031806900ca33740fb813d1ae50b7638982dd17691aae01380170b423efa0fbc06300d22f0c6b881f70022019466e8d4f143a0f9c0138017025604e40948d050bde17dc355871319561a3434583c50cf20f52655ccab1a6a019c03480631a4e033402c802522ca46846528cbe9a6b03340348063004a022465fc2631a6932ae034806301da0d6469f4ca583e60892355c06300d217dc2f78a1d07ce1bbc2a586ab07a92f0e0fb806300d2019466e80111786328e09c8d049787018c034806519ba17ac2fa8d750a1a35ca45ec6330ef31aec28341f780c601a46a7806300d20f9c45e8d73062a1562008c3e7019e02f40fb84cf0021076e0ed9164802301d400887788f87))) (q (q (ReplayFast.packedGroup 6 0xade15b829e89a313443734d09a1ea438a683c3af0c7134161de821d843a18e2681c7ff103e473267bc67d177133c640f86e099b712c434e4cab886232aa65fc205054e09a2655c4190c99328e29a85370a422b1a64ec67d16c131563698c54979306dc5e44c9b9e0a38ca646c4a119192e760de8b9c8107039c04148058952201245fc3fb117d10367aa840c993306e47164c6b81ea31aa5cac0e1172931f60808c7c990f0a946434c8589aa37b25cdc041173515c626d857098e301848ac4c4d8b4234da5dac59f1769240e2cd89029157081c455465f80ae197a60ec5ab1eed2f0e0888e6e974b1634626480b81f22e9206dc0db1015287637d86fd02f600c489580d308ba072c03645d38196018c0348a1d0df6033c2e985cb16e52dd6361907e82bf07340af4603839a180a146c481051a2dd45e180b097bb116422b84df06f6141a5e1c01d003e098c06a8456976b05bc2be4b8d82de15ec35f833097031c443868a7e96eb030406182630066115a5b8c4a717512b7625785d894ff15242fd491183ce36fa481c16f0bd923c60fe822c91c7152426f8c40919b0a8c11948ab85de08c2454c1fd0461222e33e861c90eb1a7463a86e690bf0b0419640b381ea02ca41ac5871069211e33f867d160920d62ca859312ed20ae4458d071e0d20562d085028cb319643308b5e900b0fd465347c38db6182c32447378cc62b721b9c3731029101e1b98d81080e36121b9c8f106e51c9e332866315b11bb632c865715b9057e08c815e8d5703bc53f469b925e24e41c989308cbf0a0c317862183fe08822f9c5990bdb137c2bd45e98c2600d22f1c3791721175e1b68461088d14561028b80899303dc73944b38222448a180c64d0c920c0409b448d854608ba244c0550159120e1fe846f008a03841b584831cb21edc8af87af0faa0e6429c84b689070ff4237804501c2149c296839917ba12da23dc5270a5a14cc5914463810e018428581b90e6e39621b8cbbd03d50b8607c8e72832301fc88580c301db007c1ee40718d06187201dc68320f1004606780bd00ca0f9c0768071007606441fc83f51de6133c01d807101da0044032819107f20b841adc1451d410b861f3819107f201941fa8ef307de3ba472180630ed217a20c8c06500c61da41f38ce307e20fac6708cdb1c863a0c355819119ca142c1708c1d11f90b8603280630a8e338a0c8c06500c61da42f1403b80ca018c03888ab01da0f9c03382e1007606446698ccf1ca20d6c67083591e4a33545c684b283230194031876907ce033c05e8027002e0fd41fd819109920d6c74f8ef507860f141ae84ff1d3506461f383ef07ea064406580bd00ca16ac1b881eb1d3d0dc60328e5109063a620c8c3e7019e02f426783e707f60fd403280630ed2019c1ad8eb71dea2e343778e5b1d5608dc763403b85c2019403180710ed222ac076801107ce019c0c8803b07de0fd41fd8371091211ec7408eb71dea1bbc72d846288f7117c03280630ed20164388870f0b3a3dc423d84831b5a3a3c042882a88f7169c22f83e700ce01941ad8eb71dea36c4749847b106a021442381091de2175c755448986e20f9c28a848d09120d6a28ac3e7019e02f426783f500ca018c3b4806706b63adc2478bab08c708f4763437187ce0fec1fa8065019e02f40338027002e13241ad8eb71dea0f1431783708323075c170807101da00441f380cf017a01940318027002e064464c818d08c613241ad8ce107862f0c27f81a888c70044038806500c6064464c818d03ae0b841f380cf017a118c5e184cf19c1118e2d581a88323018c038806516ea0b8428f8769115603b400883e71f6e0d6c670848d07e63c9425886ef1cb6244466a851508c6217c0c781910dce207c34d87fe8a2b3c94031806500ce334c1f38027002e0f1431784b3846e3342231c06300e201941f388ab01da0b847db8ce11e4a1bbc1ad848d0ed2396c66a84b101560ac443a42e180e203b400883e708c60b841f785ed0be617d403280630ed21c4c72181451d310b86231806500c601c43b488ab01da07dc1f38e4305c1118e032806300e222ac07683e706b6118c6708f250dde30bc076807106b6019403183e70d561da45de446387ce03b4038835b0d56019445583f507f63bd4377807101da0fec03283f51dea0f9c03187691156118c72d8ec688c701c403280ed07ea019c11e8eb686e308e4755435b80ca2dc41f783f51dcd0b762d3850680e3004409d80ed05ba01c400888ab0272118c1b888cd07ce018c2ab85a10a0e137c25987c30bce18841f48d6b0a26145447683e9019e02f40318027002e232422a8d6508ce159c1ad8cf1033602ba310c5e7019e032c0318027004635fc6b3851311da145446484551af2159c2348cf706b6066c0bb451587aa0f9c402890289670dc446683e700c612a42fa85f30bca343468183ed096622a2231c62106e30f9c03186ef06e212a472888a907da340a16ec011027201c4455801108c6197c008813b07ce22ac28a8071171a3944231806700c60b7469546eb8b0e135c279465f87ce033c05e80630276342472184cf119a07da28ac46300e222ac07680110a2a04ec1f386eb0cbe22a403187270dda390c68485590bce3f5c6bf4727819e02f403188e306ba133c68446ed82760f9c37584ff119a1c4a375c8cd00c6) (ReplayFast.packedGroup 6 0x3c6e1608f1b1eb13f86158824e9fbf1a145064f5998ae0c3c28a8f589fbb46c425b4fd78e7a1b9a6a0c6d5025635027bdc4db1a8335042b64f1d8d1e375278dc02f1e393bb68e7856c9dc705540d14c47988e1c6a74fcc5d026600bc74cc2cf1cfd3a2e2c2852d1926416a396c5b30e593a162298f1a90071d9c401481190221a72611c39118453506742851890fb12e46a042ed80be0bb443e4dbd86fe0f1269fc4db0b623a648ea4d37870a0f9269acd370c45336e16083151fb9328e2d78fd086270c4c5f7c2c102de203c855885f0b3e05bc1a983511b7a37525e0c6cd17811e3619d8bc68ccf045409945719d1617621eace8520b50c4e189868907aa34d43338b588627199c5a486671ef634fc18982c10d962c845028b010cc60ac429f86e710ea2efc40f87ef0fb60b5c375880f08c205542b846678cce1a241ea8d35062634fc5a98f85164d199e1898d3f1d1e1e344ff866715f11e367478f8513de2bac333c5450ff10c4e3338b5b16920b04189831514b60b4c2e08b39101e16e40958c5d1db5199e1ea86671dc61a2469a871f16c5199e61e82c116aa16cc69f8b2916123a7c25785391dda2fba255c4a508b10f5669f8c3d07aa12ac5a48b19159a27fc65186cb0cce1b84412873b1e0e336a255c3d5058234fc36584ab15a22c8450286670a761b9c5df881f0f1a1f6c375838f16020b5416b85ab1dc60d741a9820f03522f1c04a86810562094413e44ab8d9616142d98f8521fa2aea1eacc3d1a7e2ca456f8b5516b616341ea85b30955336e1588cda9b83127422c47f9895e15ae3318535856221d21eac5851dc61a242d582c11fae34fc29a83d50ad6110c3fc838b0c5e1bac85587d906a61fac42f81551b811fe62d985851f32124440784a902aa17643fc8dc08ad714d426b85850d12101c2b587ef09521f7416b86eb0c5e0fa4200855b2216124485c8d729f0b16cc2c686cb0a6e2efc3f788431b8243cc78fc1550676217a1eac5350b6616341608fd71eee3e140aa8dc10fde473c3ee87fb0dd617641c58401095218cc1ea8f1e895712ac5844fdd901e0b4a776c4d70fb6473c2798dc1071605547764311862243c27edc7eb0ad93f5e10f82d689570e3c255853521ce1baa7e9c7ef0fba1baa7e6c4db0b6243527e0c3b70c6d3efe25284569f7b0e3c8624ec782aa3b1a6a1c60b0c6d237e36688de8ad716cc6a1856a9f6f43248714eed9dda203c73f8639003a1c447cfc1a3034e03c40584f95803a00cc1e14f859dda203c31a4c5f8c16317a55bcaa70b1e2ada6e0c4d71b813dee580868714093c7e307860d1e3d09ee158827a9ddb1af43078e7e9b8703147764541894a1722294c08d012602ec0648dc28a47148c65185410a512c8e78d832a8a472c8c7bd852296472c34591852f156d3dee292853b15813de61ee864c9eef023c0158e7e8a472b4c2918b3a9ee33ec47bc8d548a532c4c2948abc9eb338fc1a181691bc304c41814d3f9a7e0efc1d983ab0b520b046f082d7042e230478f4ce98d8633a269fc5a9181e30f469f4f5180c601a405e80cf1ea13d561ec864c9a7f34fc2d485071bc21afc27084e305ae0b548408217043e02f406680b104c6385c0d44f51899a10ea7a3c1c5034534fe34485a90a12141c2ac8de10d7613842718bfb0c6610c42488d3f21013d06196832f01223c6a79bc52d13f53c960478091065d3c7e78d80351e3b05ac73f45478a66151c5604f1b859a0b3c01a4d6b9ad61262787c2a104c5292636686cf14910c8e2c783229e1b0dec22b4f078d0227fa782ca0d0d0e2c2277fc1e306c93bb606881d321ad3b9e3448d349dc71a24728456f82aa15ba763c1d703453ade3408a0c9d3f16342c28b189d3b16d487b4e9b8b22163c4bf4e998fde1f9c86a4e9386f6116a747c67f0d022792742c7e70fdd3a0e340867d14113a062c88585133d15c65a4857116712cb62d98b2c96971b6c30986c093533a045a5858b13513a062c28591134139fe198832d0552098a73cc5b9166939d688a90e29ce70e2c2834e218d863882738ce710b1e16444bd4e7195fa165c4d14e6f8b36137c02b850697e343cc0aa8bf09cc74324373484b8d0a1ffa406c84b101939761c98391155d396e2c3858d1691394637e907c9847135c6114e4f8726304a725c0f101590c4e1638c5706861b64189851506092f9e31d8635077a2f9a611c6c7184502d602980b4971b167c5c64e438a4a14dc59a4e3f858e0d0c1964e359c6a1a1434189e49c6b28243438b0484ff1e3c13f4ae59c6a2b944b9858f130d2b962c8859715c938d62c9858d0b2a25e2719c053015d17ee24e85fa9c5b41dc3734dc79826371a707c49d08ad37ee2da831e9bdb0e0425184569b8b429c30f4db18a622b7a6d6c359212a02e26bfc15916a935ee36b86529af305644b64d6b88ba127424d4d658b722ce2596c5b51659356e2d383bb0a0d230600888c09a9f00bc018826901aa11726a1d1cf17dd347e33e8d1e9a83130406b4d3f804e033c22e4bd18b56207c41387db0fee2f4269dc4cf01fe069269bc7e1101934d61d788e09a670c1c698c1c9022205da693c0ff099d347e32b8dd29a3305541964be589622f92585c5b30b6a2c2a2a0c52b0a822aca203c4d70ad50dce1b98406966f16e459b4d1396b616cc5aa47f98fd61fe2686c11f21f1)) (q (ReplayFast.packedGroup 6 0x1940318e15048232ba39ec73d0dc13afe36d8ebe9fb70c3c1814f67876623826dcc0ab1fb534162cf8db892231c844884c818d1a34125fdc68917f531f620d8c7c973703745cd4c338b3630ca2bfc6fd0afd049602e8124859b0b3419544958d8a3d9a249c42519010fde24a87110925011e02383f706d6186c277839c90971b1442550858b121d6a7dec5931f79420e16282d4a0ff083c311507b8cfe2c226aace691aaa04ec76c5077a1ea1b9a815c29f053a0ad413450278b6643aa15bc09f056d3f4e0468093093110362068d69205636127e7c6b10d66046a7dcc0ef0161000e06f8002970f051409c8cd4956f079c5c34aab956e16342c98aaa9eeb0efc7dc4f3783824402793c6b50c6538c67c88d8504723f226f4c21f204d101e7e9840698c30afc6304de39e6e281a6ebce311a023c9c65d4279875613842834275811e0244198426f83a60cb2136c26d1f9e37a413a8f7e84db09bc13682791bc509be6eb826f1ee941c62c685dea0d32dec326506380a2442a5cac0451729416e1a8885e9a17072c880435b86b638e4663813f1c210d6e3bd835b19c51dee09c813b1a150aa615482688e8b0cf4533457f806600bc37d91010ef6034c3a2806c8acb1e6c40c8565064115062a0857e82cf059c0d181c30235374e3618dd2a07f0ccc8d9503188a61242815c3ed1ae53f1e2cf8fc6a027404c38c90349f8f139c0b68fc720533efc2bf4fc78b3e3f1c2bd845702da42a2813cff705a9409636d82c90d81408e1bc8ff69dc304245e44d3d9a7a345c7708f628a8f15142a3501d86120454360500f9b9e18d27fbc2c3058a00d27dcc3ab20350b261648fb88f4f01543d34d3da01e34f27dcc2cb006935867fb8d61047a3ee27d1cce70a2635da6a3cd471f4609246974d47847e09046a34b158d4213ca585cb0b1629406e6ae82d7058600d2807c243046e34927f8cd591fe208f47da500984360a7a442c0ab11092c5658685b9162934f67cd8ee11a7940160cf87128db31b64801c2cb06093fae0e385c89e3b3c747cd82411a793f6e2d588309f8f167c2bc48a5914a16d44504f778dde406a7acc09f03493c7611f82491a493bb633f8bb88ea30d143a84cdb8b4a2ef20f2c1570626169428f872103ce17fc66d860509760b040f285ca9b6336c45a14e85894e10fa29dc53f0a752c4e7768e848a7b2c4c29e8527158d3c6e29f853313cd14ee2998b108a5f14bc29d8525158914be55d852f16213bb629e852715893a16588853115752c4e58985311579390e5e28bc69b7f27c429389fa977f1afc6ad816f177d30fe2d28c3e9b7305bc2bf4bbf8d7e379c742857e96a30de41f0415782ae1fbe18985a50dfa0b0416a82d7101e05a40b781e7187a1c843898f1b03522d44029822103fe0cac19d868f091e14246df8f590a9216940d4868f171236fc2e584a70c9a2d8a1c8cfc9201608f46c241579e360c4c39081570b4a1bf416087130d1e07943658eed0722161c26b8bbf0fde1c840f385a5034606a40aa8db91b7d0e4636589ff14aa195c373881f103a201c86c8e43159a0e4446c4e438e4212fc72189109ddb1b2c5228b1920be207486c8b111b8716e46e14ee382563b6274fc5870b262be272dc6db0c95390e59885af09aa434a6e1c4db21a5055e160815697bb0e4c5ee4c238b0e308a6dfc5a50e26122c6df4bf18e422fc26a0d0091f8e08f46c141578626055c39085a51e392fc6347871282af055c5f84cdb82d2370a5f8c1e50626079c2d28b2916862d542dc8f1b17de29923d0cfdb0f412fbe2c384d51dc635020abc1e519b605a40ab4bb5862a0d8a0abc15706251c7660487d282af079c38e831506c60d9c1a28b930572055c48841e582de0cb41a283471eee0c4c0b78e7f03ca009406b84510b7a2ed2576cbef0b0e16245764bef9636164c57d4bdd87222ac25e0ced10dde3baa481c4c30976035a421c53316690c4e5f8884306262d5a421cbf10626210c4818b4f187a2d8416082d7101e05545e08b3c920716a426f816f120615fc2528bdc96a3443c28a8bc690873c6c5f785c106262fc45a88e43187a396c2aa8e9f165a3bdc77690eb108620845ba4eed86760b7c5e385151f8d390e721852b161d396e5208f8514a12d465f88c3d06260b0416b880f02de2d440aa8f1b14c234fc59f4bf185822fc25eec5a90a0e069c23f8bdc8bd318442f44d19867634642b64bf19dda3fac3658bf10b52281434282d7041e203c0b78b491e36296c32e9079239a1a9440f881d100e436446c838b0a12147c59c85b921a52d2e5a5803497e33fac3658eed164214fc87190031692396c26b8d6517e1400e78d8a5b140a30f40b7880f065a2ce474f855505a60d3c09582b11d91400619d8fff82de0cb27fec53f13d53fe62dc8bf09fe70e9c2834fef80ae0f1401982209fd730f47768b5a9fd346fc28c4bf1903e20748e7906717e215b27f2cee323a934263658d089c5b38b430f4e1da372387442148e991d22072776c31305aa0b5c107880f02de3f941878fe91d0616cc365880f02aa2f042c2820f149a19745ba9079103e1a947764fe993fe1a142a286cb21c6207486c8a55166219742da90790d4a43525e0c52b17813f9616b880f02aa0b5461e830f1fca299469f8b429fcb30f416b880f02de2d527f1c20f180d3d662d7865d1fa1) (q (ReplayFast.packedGroup 6 0x1de03b814b1d5903760a08d4480ef346c0a08cd080e700b41e24039a1fa075c39085a10072051c03986050bfe18941ad40738072037487e8077008213ac2e6813900e602140b185e516e206545e1910923d2041417d81ad03ba1dd43ae812085f733cc676806105e633bc0d888ac832b075c2e68ce11bae06540d88cd9069e1a645c34195808203740ee87732276460404d845f08ce337c252876d0aba15dc2ba8ccc82c7152401c80dd21fa01dc2e6813900e6075c04287210b4218042f1816319ca33740d980611159058e2a4872103ae168430085e309fa00e406e90fd00ee173409c807302c602145e18493032a06b40ee87730ee244ec85882fb00c21eaa17dcd750ace35ba0cac0dd21fa2f0c01c8073008201dc2e684eb19f233b40d981dd0eea1d740908105061e04ca0b1c1d70e4216842a590ef0bfe44240a38ce280e7051401cc1d700ee1c842d080390c0a15242a5816300ea168487e807703ae00e439086050a92152c0b186010b9a06540398cae832b2dc4660806101ba02145e18e23035a22b2039c5a121fa01dc0eb80390e4218142a4854b02c618042e680dd035e07743b99181024633145b88cc107e6332c8818b890ebe18ac3178bab196a01cc65c41638e42075c30086050a3e16bc04a8ab712e2213c06e80850b9a22b40d88d08807343f404a8ab700ee1c840b1819505f600e40d681b31eca2f0c71340398e42037487e8077012a2adc0eb8163032a168401c82fb0bfe15242a589710a3e12a42e681dd0ee6460404d80990d0e15aa17dc13f0bca18940a58e10832b075c61785a10bfe33242a4854b09fa178c4b48cc10a2632bc5e18cb10be6124c50e896a82c7075c87e8095156e01dc39085cd02c62f0c30185e51eca065403080dd05f506565e183e70bc6330409f8e0c82c70f9c2f181d701ba43f404a8ab700ee1c842d085cd032a06b40ee8773227646042358cc10072026c04c8687198617fc2f98e7d0a3e152c2e281631ced330e2f2814b1cf530be2f28625198e2f360a08cae88d7018406e80770b9a43f42358194943b159c66146258b4217940e8850309c604c2235c1ad05f707743b880850f55058e2b3846b1342058c1998e20832b0f9c2f180dd010a17346588e1f00b60fe471285e51c4e06cc456407783ae1c840bf8183031a2f340ca83e70bc630bc03b86031c4a0fe470f4077985e2f340ca83e70bc643f403b817f030628740c687210b4213f42f28f0d1c3e0fec71482fb027e380217dc065039e20cc09882f305fa0bec17f83490052006c018901d120618941e24f65836606bc7094f0d82fe06340e58bc307ce178c09f8e0d07f638547b2857908eb11d47864f65a25605dc6ea801b006212147b24c2f979a06540eb90fd02fe060c50e818d0e4232c4301854b03ee0f9c3328c2e8c071684301511f8dbe19e25fbc34d0182132a03bc1d70e4201dc1b146038bfe180c2814077a1fa05fc0c18a1d032a0f9c5e681d70e42168489185ff09fa44945fb8bab223e121406a80d3093a15e403b8177005e006c0188117078a0cac345826297ef1c845fb51278c7a1b02892c183031a01d4658512382fe1c840eb85a1179a06541f390fd03062874250911f06c9287650e8728a23f1c4c24281010995441620885e29e230dbc1e84195831a43f439085a10ebe065438949d78d0219f44eb4195a20a20542a4851f1e2219ec0c981951c41289e36786cd144d447605f80d3099544160eb90fd031a060c0bf87210b4213f42ff86031962052c7124f11831a060c0bf90fd03ae1c842d08adf0a9643bc2ff85032212180c8824f0d893a3c325e6c1d70e42168430285490a962f3456f90fd03ae1c842d086050c022dc42a4854b223a060c0c68e2317863c446608cc507e630be6178ccaa23b06343af8bbc9e2304fc78883f51c1943fe00d90fe9c47387c71183f51961445e15e8320979b43f40c681d70e421684302875f0a3e064c0ca8bcd1c41444e5d68bc6a21b07340ba510983a24642855d0ab170e32e2882ce01027e32c2881c1d71bad43f60eb87210b42014487e80fb0c0a152488550ff80620f1287ec1d70e42168487e500d9f560b7c80650fd80a2441c03d842d0c091d363d9874c8f0b03ec3c250f98d1618ca87ac205054e08b2873c8f1009e030484a50e181a204da86dc1c30345435e8c88133017e006c03d50d589460e041f250d380ba017c17445fb8b7a17ec2bc4fd7855e1a7260bc5b1182d38762958e1c940f13542928fd693e327c429c8a069ffb15147fe4dbf9e3636fa3f9c5bb02c244ec3f950d195320cf452b50c9861e43c2863c3350ffd431636183350b2e340a860c30f176542de37d90e0a16b1fec34a85d88e731b4c39c90ea9a6f096c18948ab91560f9469b803305ee08c2858c109035a05821abc3570e251d4e0de8752a15f0dac1f584ef073142ae0a2813f1c1117b62cd85ec8f831f6c3e04ead827e3ab2453c68b114d3c563778ea49d470ecc34588e09c77019478a8ea31c7604fc7094ea38276051475150a78da21ce48dc50a582de1afc1964f199db63c646ab4add8b1e2b72851c15923a90436086810709e9145e26a8516a13f01a4031843b08ee3d42821c3ef2085425e48685b50b6623b2849c0110b6a22e2846c5b5110d39d62c685371ce931d663a86e2a11304ec09c8d0ea10f) (ReplayFast.packedGroup 6 0x42746c8850f028236347a081c1038a325c6c58d9901ce158a38ad09d1b22073c64b91251b4e1c548928da7213a44a611f8d90a24b073c64b8435224702fc03f5103827e362287ec0e901ca43ee6c68e7b192d432e1788d98a163190c11740ed884203b403d509da13a362405f80d1039e325c84a801d1ca608b284ed09d215f073c64b509d9cf63634790c0bf1e42050403f84371b4517c61ac8d8c88c7368c05f80d1213a325c73d8d8d212a050400e8d891b2e118c6c882f50459118e6d1909d192e39ec6c681411b1207246c580bf212a013c6c784630476369a231c14b192e17c46cd807f084610d46ce8da101d6118a84ecda318e6052c0e18d8c839f427409f8d89039e36640e88e46a13b3634802c1c51b32071c7234ffb8a260f4a7f8c2491b293fa614182b89f730b6c1164fa5a12a325a7c5c1cf026d3e0687a8e531eed3df62528da49eef3624790cf211b423dbe34a8da69e4339ec6c687851e413da61238d8f1b2e0bd48c44f6186da112273dcd971cf6369c1298d8f048a3d8238ac7151b293d9611d8d8e9e8336447a082371cc13d861ac8d949e83094c6c74f299b1a3c860a08da2801f0a8c34c8d94801b06ec02e82df0016459484891a1001e0892005c00b001a3c8278ac2a3054a36446cc81f305be386e11287611c350bf60d781b11b120bf46cc4f0d848e369a785c13f192d27ce09f89f29e1309246d34ead81f236542118da7047e09146c88d972286363a750c06301f2035a740c3f507f236842f28da29c1f02248b24c639b2e0bd46c8472386fe318a102c20501d601840458e0f0e464592707c36f12351c8e0d781ad1b12081e5e18d8a840b0fa46cd805107ce442a0f6c207040a07f414b832b06aa08140fe829d0d1a1c441038331052e089c1148033005e00ac03381a902ee15740f68da116ca383c6d28d9f026e3624289872283db12a410281fd052e3684030826b1cbe3634075829d0e1a1c440d481ed1a470d3c6cb49f3826e36220f6c2051b26022410381ed005e3664195836313e605d48f08d231b1539f66c782451b2939ee72f8d9501ee01fc21a8e778d323682730cd951cbf0d646cb49f3836206ec0db8d8d1b12362c17a89f29ca70bd46cb42f185e2365a5bcc23f046e08f46d38d8f192e1a645bc8da09017090c6c7477d835646421bac3751b4e1c5611d81d51b1d0dd671183e70e4a366c2118d9d06d61df43928d9b01f2022402f881706d60b6c1ba8d8d1b2e202c6cc807f07ce10d41e887151b41391e38c8da49c8b027c0d44e399c7235a41fa90409c730fa41f78d7c9c5314fc2a28b1c9c4f09241218f909c073d2c68081431d2d38060a181490296380a4f8cffd13e137ae7be8d4c892709b4249893c9bb32d6c29c8b288e0b11843824d23a2f2208a1e4c05707911f4e3e98c09089105c60b8885e9a2f345c7c58fb50472356268bcd23048208ec68b4d239ec6091c6924ca19e6a3acc09f8d24993f0cc40e5832a832b06546918ca1047e327a691c241049237620cacdeb032a32b268acf1d1fe1326e64d8f0b1a1d3446795824119f532de123823b19f921b672f886d199608f472949d3822e05d2436ce01047e32da328c86d1a2219444e9886d1a22194468a4d1190da0914123823b1a45274e11f8d10925b274c2ca892c9c4b0fd41f48d6c9c4703e403f4e1f8b2a165c5744e0d895e177a27ac4d50a4a13d26efc6891bbd20ae26b811f09e9124e41584929bbf169c1dc8fd2980716842a48c02921f152440a40218cc6024401090c904ed00864878021019200b46ef83e49c0309041248e469bbf195418a89009aeb1bec2cc8712994f1a3483e49238d661af432449138a9243ea41fc13b1cc10fee32a83fb194d19461208249048e3d82062c6890a520ebc7e94021818a008432a8f171245031601086510caa1f0a010c655123e032406380c5004202ec0ee864c8ca3244c328883e9237457c1e847158f7e178a328c65512361b5c38a86509237195478b483f8cb6246a048c091011e20fa489c65b12252f9e3448be69adf1acc1694bfb8d1218ca3bcc5a707721de45fd4d459d423c5474b4cf999f209745914cf9806a05cc7a04bbf8dfa05bc5df81a506ae0cb2679c68b1779087634583bf043933be307821517f533b674089a70b162d22670c3370b221ffa66fc1d506cd336633e8bca99a315dc84e4ccd84b60caa63cc67d18f133260b78e3e998f11e407a849d099533160f385fe99871ed43d64049809242ba660c1c1186132e6155910f061308b410382d2860b0c1418481cf203a04c2658cf77208131d66098cf084131b04329820918e92d9e00e8b6698eb0aac17c822c985f0b0c1694c278d16086c7ce4b898d1618d25c3c0f703d52d7e2008ffa943b169c1dc850090232044311426f839a09ba456d005091e1a2c106486d90da22b411e82391f0122b67b782431f49213e02d805d00c233723bac6fb1ed11dce36685b121951dc63688fe90e351db62cc85a502ed1c161b684491c8a0e6a31dc04d1f7118960298c268c071b3c71b45f38d1218ea2f1c1b101d61d621f1c49f07c517162d385088aeb1b1c2ca87fe8927368c71281831c710bee33182fa831b06340c48f0888d731d434e42fb8cb62d7a0eec70501ad065611e8dde82c73ca40a5813f1db1037606e814b027e3b2206ec0dd19a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8b416d8df5219504a60de800b1b4a045c6c5800f1b3a04446c4850f1b4604a408c8c97027e36342f382350106367a08cc1171b16046408880310036008c014802f173208b411790250c7a3dda11ac4a519a106f60058da502223624011802901da368450f84a11b1a035c07d8f0a81b3008c01480ed01b2158c06b84a11b41002e017800b1b220c6c1558fb90016364418d82ab022236240de800f1b3a144c08b8d8b020a08d484880891b260ca465f431b8e323662005c1111b12002c16f8d231b31002e5bc8d95001e367418d81111b1206f42898105046a002c848431b801e36740888d89020a0a841528d931b320b7c3b0875285e336340dac3551b31059664b90bb1b4d045e08b8d911e420d0406a800f1b3a045c6c881111b1206d408280ed05420a946c98d9903e63c5418d82df11e6143c40b82f11b4a368c3bb85632276368448581648683045c6c881111b12123487e823506823652246c1171b223c840888d89022e364417883419b2e0c1e16f834f1b310bc60078d9d022236240da808700ba1d643df87570e66045c6c8822516f2004c0f78d9507a2363c1f380750bf2325a11ac00f1b3a04446c48105004600a407680d90ac6035c6d084a1093a36945ce8d9e822f00bc08b823521fa12346ca4235822e00bc11a82a70556364c6cc8647094508d670d8117805e045c15582f10459045e08881551f9e00bc08b8da7046a158c87e8da11b2a2e0c73082cb060e325c1ac80e31b1908d66cc82350946364c1a08317197d0d060888d89010e06d402e8340894704446c48087036a01743ab8755171508d60888d89036a021c02e8105006200bc07682db190e365487e822d21ea478406a8d9322760c6c0b2855d08ba367c64c891a822f055400781110caa3f3c49186490d76046a03dc11702321912007c1111b1201ec11a8d911b2e0b7c6cc8e53001e31da11ac00f192e08d403d82db005e190c5c18ff11b4d003e03d82db02223624017865f1b320b7c6c884a3045a10740078da08cbf128c11a8023005203b41ed84231d5a369c06b82a5055644a46ca44a38036442a1f2c1111b12008c01480ed094508d6018823507c9128e3a581011b322e7c16f8d90846b01ec16d8111006200bc06a82351b220f846c48f291f4a325a03dc1111b1204140188b8f094e128c24f8da51b3e36840de808b0ac642442868da300f60f8420f8f6e80f72e3c2538da5022236240de849f1b42158c08284a31b3e022c848850d1b4601743ab87330186006c1ed807b192e04fc6cb8d8d0d2a369c32186ef1b2215642ab8ca5047217bc2718d93047a363c283865f1b292e3e0188b8f07b93e961208da7083e31ca5c7c1111b123ca464b8c73083e369c5c78ff09e5339ec2108f28971f04446c4805d00623e9415182a5054236446cc8d93037602245c791650ac636841ee8419083a31cc64b47618ec232927d2c1111b12008c01480ed01ae3a8407e8c971c8304fc6c64c87854600bc7dc4b8fa3423292323c2db0461044e11e8fa48223321c32381131b2a0a8c6c8805f0222362c1508d93171e021c8f0837500de325a643c1111b16191c0898d95054a36641508d9306360a8c6c881f322f20962089cb791b22321c64b802f022604545cc82491b4e365c17a82310c82449a643c64701822e8a5c7c64701aa04446c58023005206b40db8d8d1b3239ec64382ab1c82325a323cb8f1b32191c6918d909ca70d3c6ca4d2396f2348c6ca4e4788ba115c2ce857a98ef08f464b4b8f804600a40768b8f01b2158c06b8da10942391a5c7c1111b1606dc19d86471b22017c089802f18ee364c0f98b8e98ef0cb413446479ca631da322c6450c8e1b0270dc02f045d31de017822c9237172c6d247d3826236222e8c03307ca43541f08d9f094e36947b7841f084610546d18c971b3631dc2e8836d0fa61c5a479c5131c35081e6cc81bb1b1206dc10345fd81da04c2231c5d503ae16bc6ce84a90d2a369c21b8da30bfa142c47984628bc7366c6ce836b00c2024c1f3856301da129472f8d8d0bc6018c07c8ea1175a0a946c98d990362246c70745e39cbe36346ce8d9b07ce325c1b5806107a204fc3df8d971b1244245e182f31b16366404385e29e83397c6c64e61886a040403f47158296363473087149e432de46ca4e6186d60fac1e8915f00c2147c2f88d9501ca31cc17a90f50efa383c6c945f1829617c2631cc63037e348c6cc4c63811201842b187570e661d643df83f501da462c7fd80131b12464416d822518c5118e2b180611cf61c946c68d9b03660fa48b141cf81f601fa0d5c23b047e363c2fc8d9481db073c64b90051b1a06ac6ce80d3017e3c846c480ed08c51c566c88f41192e08f4730456381ce03ac87d41aba15e06ac891442d87d201f20d5c7151b42158c6c481c91b16021c0d5909d1b22017c0e18d8d01d645948af81d11b4a0f9c2168da30a160f4a231c1d108c636922b1c7151b4242746c8805f035644946d185631b1a03ac89685131b4a07346c5808722ca457c09f8c97224610b61f3842d1076366a896c7151b42158c6c680eb213a364402f81ab017e04fc64b912d1b32072c6c5808722ca457c1e983e700fd44b638a8da10ac63634075909d001a36422b1c7151b4242746c88f410382071c0e28c971b1636946cc80e70a26158a892c7151b42) (ReplayFast.packedGroup 6 0x45c6c4800b0252325c0068d9501fa3902006c1171b12002c0948c970d320bac720400b801a00a40068e77001a04a464b800b0492369c6cb841b0862109c6ce8da30e2a366a005c00d0252325c784800b142a3672005c129192e002c006800f1152202a007c129192e002c00680b71b1a090c6c78d9700261bbc2fa85588017003c1538d9301120aac6cc80d5018e019c0068641044e016c6cf81131b360dac005405b9b2602241b7800ba1fa04a464b805b001603b45cc82431b1e365c0418d9b07de0f448af813122ca06ec6c4408b8bca1562041c2d10e45003e033800d21fa04a464b805b01da2e640078da1227e367c04580831b3a0dbc12482431b4e363c6cb8c91228623c417a82ef05ee18f46cc8d890d8206ec8b2915f07a231c41f383f907de36946d18d9b1d021bbc2a84083801e368403380ed093e035c01680211b4e190c20d83de801f1a64006c129192e36540968da7001e00346d080831b220a8c32180d8810736540418d93001a36842b18129192e016c09a808922ca4684652875723d607cc07182a504b20cf46cc41359b2e36541a7820681c702243ab91eb0355020e0948c97047207ba006cd9501da04b46d3800f093e020c0068d9081070a8c3218ddc801b04b46d3800f093e106c5cc813501da01a45d68d93001a31f422f81f305720a940b28d9908ee12146cf8d9b06da11243e387cb234247ac5d88ca4801f04b46d38d9d01c6020c00784cb001a06c422f8129192e059423b84851b3e366c1f7844918420f420d8c36f06d6367c0898d9a826b132c00684cf0d1a2ef2089c4270a21020e0718d9d01da36840898d9f026a364c5d680651b1204a464b8083035e06ec17841359b3a04a464b8da10226367c5f987bd0e6606c46c88ca5026a020c16d877d1b1106c61288d9d0252325c6d081131b3e2fcc3db8c0901c603b403382a303ba2e7c62b808f1036362c041815b115d044e6d080e301da024c5cf8d910226367209ac129192e158c02d8d97069e366410382df0379044e0948c970ac6016c00580ed0472363c6cb8359069e36346cc81b1039e364c70791a1102e0b6c4f940e39b3a044c0fd81b51b22038c6d08129192e08e46c78d9705060d3c6c9820718c6020c09a40e38252325c72f8d8d01c6035406780c900b6002c0768b65093a36946cf81b3011645948af8c710fa506d60fd871103da06d47a041eda1ea462414e41b5825202dc64b41139b3a035415c8129192e016c00580ed04d6059414382911b26363c04481f1047236446cb8359069e36340d48d9901c606c405b8757119a2e0c8f581ed1046044a0b2cb991756365a096c129192e04b46c88f691b12365c1ac8e40825b04a41208c9680a3014484a41298252369c0da8d911eca05946d0812d1b3a04a46d391071b360fb41b583d10f7a1ccc0da8d91040a03ec5bc8d95039e364c1ba8d97060e3622102c0fb0252369c652823f0476364c0f7cd951b1e073e1508fe8836b073c48e812d1b3a04a46d381651b42441c6cd83ed06d60f443df80611cf6363467a81ef05fa1d6487e8d95195206d20f7c1291b4e23344548e7c839f04b46ce81291b4e05946d091071b360fb41b583d122be01840108e7b1b1a018c00580ed0c9a073c02781fd006a184432483010db636248c490f5035e36546c990fd1c1d073e094812d0c9a3e040dac1291b4e05946d091071b1e04b46ce8d9b07da0dac1e887b722f203ec6c98e7d03e20a8c0d5d1a9057105960948f6e826b3df46cf412d825a04a46d3849f0d2a3682096c1291b4e0084031800b173204b46ca823f048a36446c78d97009e07f401a838305a21914455412d8252369c0108e7b1b1a018c07680f9175a3a845cf8d93054a364404481f306ea366402f81ab1b1206c420e82df1b4208942b19120825304a46ca81191ced04a671187250232368473d8d8d0846367423182051b4a178c6cf4119886a073a08bc00b0bf9044e0ba8d8a82230fa441d40d99952363c78685d1216102de6cb82f52205004e01488a905ea31ca007ce61192e10c46d185f11b2d003626585a3099d002e0888d89003602dc6ca800b1b1a04fc85e8c968017004c0058da5016e365400781111b1204646c880d9001a06d205bc11900532de46c84013801e04646c881111b12004c0068d99054a3c82009c0d5001e04646c8800b1b4a04446c48105016e158c87e8da11b2a0f94150812d0ec2364a007c1191b22002c6d2800f1b3a04446c480ed0a1e368c009856321fa03646d08d9501aa17941f282a10b86364c6528f8d0251004e0888d890232364400981af037636346cc8e7b192e08f41aa8d94802704446c481191b22365c0098d99001e36742878da31ca608dc11e823f02ca363a009c1111b1204646c882df022604646c8800b1b4a045c6c5800f1b3a04446c4805d004600a48b2915f23422de41128d95002607bc09a83d11b1e36841fa81d5192d00a60058da5022e362c011802901da022c6cf84a50aee07e406b4113845e365406081191b22006c089422f823236440888d8900ba0a846c981bd8112448465241198016369408c82a71b2602241518d9521fa04446c4805d055636640dd875908ca04a406a80ed0b9504a608b8d8b001e36742ae85771036367a08cc129037a003c6ce81111b1204140178119192e0fd41e987bb215a)) (q (ReplayFast.packedGroup 6 0x24fe1998335127d246e1f98d812086412a138c05704e1201606a834c87e720141f98d76921726c419b8940917b1a241dc85a711791bc633783b30a9a1bc4386870f187123ce2d485088d5f1abc358854d17d123a62ca811f09e913a62cc85a109d11c9e291903687d3196c393439b88de01141f4836b0222330c1cd48dfa0721a647fa48aba192439a451c6df05d522162a485a10a1121e682e8506907f0dac41bc06122c1139e37d86c109cb139c272803490571a6479e46718cda3c5a03dc3d900f600d2246c879091a36bc2378ef0885b1a3413f42ed92e626044ba883505d90c9e7d18d8684c320fc6a542458d86470208dc4e7023507ce2168ba1013904de0e5832713a5048e05f80d3099d03ce0068671206d03be19b89c280bf017c293853f149d017e51e8533148d000e73380f31876048c41b8f230212021c87882d905aa354416280031fda1fb463d91891bde3f547d781f300be03bc90a813681df0104162806504d608647fb83690e561d1c5cd882a80070b54162812321e2000c7c5901080070b5416282d921e2399c0798c3b024620dc791824501de37bc0c480031faa4384130424585aa0b1416c90f10246399c10c8137017e070c84a88851e91048e09182d883931d3c16a41238246094c12240ef81e6014c07780ac8247399c76b81391e9103ce73380f31e92048c09c8ed68247048c0798c3b0ad207240d04885828a354a41dc1a10352167c68540f387ca048a077cc67018203cc0778fed1aa643c416a86bf0d66001411e8fae90730e842014123824609121f2c25305b1048e878812307c9072673281c8905704dc0e18f4890470404267481b8a8e14b456944978a8e2b1c2a18b3a8913125c244849090333f7c5b0471b8da21c6a354c6c50cfa431a190c79b239e0c84354906e902f2514341894a80e712bc34e4019803201ca405c66b1f391fe671e90891d49198632b866114d60cd44b647e58d7a1acc65f864a8fa70cf48dc47cb867a43aa23ac59b08e9197e341865e8f8f161c41543f387e638922fdc5990bf515ae017856a83cb18540f241578c2a055a0dbc549187d000e0db80028f7f11847b0463d8e4218f23dec68d216d0a2614490ec8f43169c7f947958a1639623c7c59b179d07260e4911a8efb149c5f742ed8d8e237a165c2cb2039017602e82ec8ef71a1c3fc456b80363f1a29ec6d11b8511fe340856a881304f43bd44038b3a40c21fec52f0a790e0e1bc83830a0d0fe655f85b515910fc60788ba687d701541bd847f078907ee0fd8e3907f20fc41f58d6683f707ec204840307fa35c2204d03b0812358a0fdc1fb20791dde2d18689097e0ebc24845638e3e158a217c435085e3072119c2ab04651dbe3f286228ec3163c1c9853718e913462a284d121ed1d662c78e0c8eab0c4c3468e508ea704ac779474d8b6a0cf441e472582561c923a5d1151cad06168ea8185182d040e26a86cd0a6e16348718e75103e20743ed90d909ea04e428c409f813e040a399c441114610fa377c66d1201081e7ad86ef1e91071e0e382068e4b0cf415e90a68e471c842d28c4f17e91c5647486e08df3162c0ac87a08ddb16943ca465f8b26393a177c6c705dd196609585271c21191e08f873c8c8b1b0c68146418716238231ec5a5198918463808fd706cd11d66198475179d17f63468dd48bf30cdc340875a8be70af46e641fb83f641222f8c6fb09be39bc41c427b8d0209ea2f1c337012e165c3c782808ba31b143638ab88aef0a9415c80bf18a1158e18a85628adb04ac767456385a61acc37a45518a961be2288c2bd1031026e02283990e9a026a08bc521022d143e38f8bb48a1b0ebc2f944f3866e0cd44e844a380d2408a1e5c6c70795123643c8ee488cf0e141ee4465805e00cc7ca8be7078d118e24d859d08ba0fda224c7211ba9111e02981a687eb0afc6308b4a87db2f6410d81dc87cb0b5476b82c502650f7e10d83d38e223dd461282d686eb16142d98c930ad9003632c800c86830d041ba8cff04723cca1bac243046e33f21a0cf2d19f608f47954329805e006c110431b809e442a183c33519d1091e18382471a220c6c2ea8f0086373db41208d1c848f32dc123823b1a5e17546954307860e3cc47c985d51f1d0c1e183831b04723ce42ea8fca8637343c2ea8d86860f3ad47e243019b9e18da17ec39300e10bde305866b1f810bd610c8c0685df165417742f18b2a25aa177c11f17c50bae23d8dd90a7e151458642a7893a11e422c42a18126129463f429d8b623a2a141c70d06c109fe25f908e848b3b5c733813b1aa508d659785b5168d08be0e08b86844f35541138e0b0292335a113c143027a32ea103d0b30b9108166c187191abd07ee71c84011ae5058e0b18e0283df0cdc34380970b2e09fa0f6c3ad0b8907763458638839f136c7fc4129876604a20dec51f182906ee0b58331051206820dac2e70a1a43aa0d8c5af0e7106ae1ae8c5283070cf415e8165825614cc41441618a4a045a09ac6b30d623dcc096c2d7071641fa094c5590a05045e26a83930b2613ca089c3ad0ab103b600d8f9e81c739bc60340d984320b5a05bc68d0625020e387870d0922126407a80ac80b71a34442402988fe3a4a009ce8d030636aa003c0e108ce159c0b0876f22a611943a48447000e026a007c70f035100363768ad48017) (ReplayFast.packedGroup 6 0x58e020812100ca018c21582268243010406685d300ce018c00b80251a2a345c110829106be21fa066c023008207dc1d98ed5121a033c06680cb017a019c03280630572345450f81eb0b92037c2188eb91e32175441540df80ca018c0b14069947a0b5a020c1f7008201a401180cb017a048421580df03d6091e16b86bf1ee5037e60780cb019e172406f412183ee01a404cc2d70d7e140a034c1f70132032c06780230a0e137c2e180410ba601a4316871306ba037e84b8e3a80d31aec358806900ce194c3394099808207dc0348067076610ac28186730d621aec3294041884a07dc01185d3019602f4033806500c6005c012842d048e1944436843f044209ac26c84f7193607ac1ae817f052a065402080df01321d1c3ae8121020e339c11e8ebc887f22f41d98f50884b07dc0118655085a033c065806700c6091c21f84250a0e137c2e190971a8d10fe32a806303ee019c034843b0766193417d4247885a174c0348063002e00941ac8bab08aa10ec1d988c5121a033c065806700c61724123442d819e02f40348063087a10fc1d684cc83ef008c06580bd03ee07ac216450b80ce0194031850b04723282285cf2f1f1217547c3448d9a02355c2ea8d5288ab033c06680bd08621094635909f057220c426642db90d6212462a884c83ef07dc16d842d0046243406780cb05d615542e48455212e3324846445593620d6481a41f7885a008c48681f711d614e422a447f8676250222ac90d019e032c2aa85c911fa11542da8359136107de011890d085a075c16d86d316ea151440e882721b21fdc60c855508fe425c0fb88ec88ff019c031816f1282416c1aa8f7085b711fc011890d00ce01942a282db113a12346848c5506763f6c441448d85b6008c48685b511ad0b6e011890d08fe10b40eb82db0d9639d4864908c85b7008c486858d08fe10b40eb86cf1cea008c16d833d11490b6e011890d08fe15142d780cd01960b6c1a6848d0aaa404a246c47f004624342a2905f085a075c41387f70bbe12a406680cb05b60d341ac855511bd11fe21681d70046243447588b30a72163423f830f112a1b4c19e8c470b6a23f223fc02308ab23ac4868539019e032c2aa85c911fa16d481a442d80461554011806500c60bac1ad434190aa0b5a011d0c900450c9e75f867282c30a5455b402380462242013c2b108d5008e39085d3004616bc013851f0a92179c2f0871302c224920fbc12b0a32136c26a88da82c3417c40f87db019a02f46848c5506760d9415c82870d1a2f1c44c889d1142058445341b39866172a013c02711f101f6032806306b5009e03e806500c604ac01385331249008e16d807d0e4201a40328063004618f40d988fd02561fd432c85a10bfe0d640fb832719ca142c66e43278292221479d8427210d07de03280630b76338a0d9c06500c623e4299812b004f338c2dd835906b5008e03e85d30a3e15240d986cf20be207c41087db004e235c3318023095212fc0fb847f119221cc32f868b11e9008e46b86c30e42174c0658023122221742ca811f0f8e1cf447684d30b3215ec2fc86010e2605d44398351178e0a2c60340278a3e417c40f87db0a921c842e980cf019602f40138017004a04ac3318327086210ac488842d0c021c4c1a0868d16da02b416b83f70d7e1d3c7234341819e02f40328027002e0d040578457091910b606780bd00ca009c00b85990b4611541a080af09190c9e034806700ca018c75e8327047a3b341ac8ea509ee421a0d9c07d019a02f4033806500c623f409581b30caa196c4908919184e0ae443d82b11d62090466a41b38a9223ac0338065085a06cc75e8431122221ac08f8e06885b1524475806500c6339c218891110d6047c65741b38a9223ac032823d047206cc76684311c12244408f886a836715242e980cd017a01941ac82b9036612a40fb8291148d06ce4758721019602f40328023002e2444300886b0eda168c08f80af1bf101f606680bd00ce019403188e90eca01f447e812b1d66335c11e823904823b0c7538edd05720a3c218842b085a36ac76b8ed108de235203ec5490a3e0f9c033806500c6417c03e81b302563acc1208cd68ecb179c43f41b38a3e417c40f87db0a920f9c06680bd00ce0194031807d02563acc66b8edd047a08e4218842b1d863a9c4888ed71da20ae4147842d1b5611bc1a0407d904e1d9440f87db0b9a01a403288d714fe2b240d9807d1da60b7c4e941b3824e3b6c0d9814c95930194031811f1bae079c42e407d8b9a01f473549d39dfa274c1aa8e9094ff01a4033806500c63acc7d58d251f66049c09d807c91d301940318226918b0a4411048558d7e20523fac86b112a23ac29386a380ca04ac08f8e108cb318f4435806513a223ac08f86588683231446488e910a903762cd8c0e80ef0d0406e814b028201dc11b8cd28b77019c03286a31d9113de03280630272051467344d980ca018c6a4813b1d9904862aa84eb024101f665e85bb0fea457c03e83cf09b213da523ceab08623aba51ec6bf0a0d068605881a08ec31a0c3b0494185823ffa443c94121c6209c3fb88871092144c87b4a1f91a63dca50ac06500c637aa4e9c06900ce01944e949f38dae1bd24e9d00d1dbd27462d08a7e9363019c0318d409303162c8634243848634b24b5c1e31eb1250636686cf110d))) (q (q (ReplayFast.packedGroup 6 0x1c848dd4037821a16a451686cf0e0207d45368333006e147c1c64037867a0af467585a90d9e195c3739077103e20742d788070f361e4402e8425159a137c60a85ed0f1e3dcc0aa837b07d60e2c19281a90c4618743b7808903e246ac5bb86070b8e1e0c01b872b10520b9411c81070cf2332a212c5b915890e3604c88f3041e206a0faca6b03e7060c561410d95be0fa455d81f3021a07d42928ac30cfa1cf42ca864483eb1b9c40f81f515761b9c40f867d0aea25ba0facab912da1f342ba41f387d20ff4536810d15ae07cc5128183156507ce33e8dd30b1a28b419e8557002e2b42086c10d02bb0e34536410d95be0fa40868a6d02ba147c0fa833d002e148a0aecad7157628b419e90770b5e1c04373881f0e06304c19986fb1cba2764653868d0e421094568410d821a05745178a6f12e20cf419a85f282bb0fa40ae810d03e6174421685650c2e186429f8ab512ce19f40ac888c8c3314fc55c4617821a05740fa842c8acb29ac288c67d0c8910b60f9842d0d9e14445e586e7067a207c3cd91170cfa2132288ccd914d505760868661021a057428883350a7e259a288c53f14cd0576086815d071b0cd44b7415d821a057436786e1103e1f6c53389530f8e29a20aeca0f066a250a086c3e915be04340ae851f0a4618f42d781f5071a3f42216ca2b0eda21520aec5d10a221b3c370842d02ba0cf436786e1103e1e6c2e891170aca2ad462a85611a3d159615e86cf0ba2315456686e1103e1f6c37585870aca185c322415d94ce0574534442d903e473c3ed8ab91596161c26b86eb1ba610b41c581f713ad14462e88a2b0eda347a093c1e717da1c8c31e410d95be473440f8ad7021a049c0fa838d8a7e1d120fac53f1449049e428833d14d904360868ca30a3e18f42914017802e3f42086d1cd15ae207c4288a6d159a2aec2e891cd103e20743678791057a0b94414805d06661f6c38187011826197c08684d7197a0e2c1cb838d0a2207d430c8127103e473c0fb89d8824f4734412877f116a04ec093824f0e560acc8b241f78b5607da428d1cf0e061c045128a0f14522144609833309ae16ac1c581f7136521366bc8aca83e707cc42689668be7174455e8ad9145e29bc567897103e619f42f948558cfa374a3b6ca250b0e28a2216c821103e17443b687ff085a2ad48428aa690a328941938a228e7b1cf44b3484d8b2a162c55a420b8416099a424c05708a920c629582da905704ac76e481b871631e2406c6bf18812006283806909c613843fac219042600d23e6c67d15ad1dce49182d48edb19fc33e8aac815f02bc0d3474b85821d2c60347658dce207c40385a905820b5c10786230716156428447618b0a1dca3aec6790ea30fa481b41cb83963d1a3a5cceb0b52329c10c82131b7a00020bbc1770652301a39ec9710a4a25a20f4c1e90c090006000887889cf0004273407b800201ea272c00109c91c8e000872287bf00041ef43ed80020fb2150c0010541119600084648bd300042f443d380020f4a1fac00107e91cbe000913e8deb000467c46a380024092350c001177d19660008bd88c3f000488945fd80022c8a2f0c0011bd1174e00087508b8f00047fb45c380023dd22ddc001120515ce000901a85930004164456f800221f2285c00117cd13de0008d2089d700045d744d98002420206bc00101ad125e000906a806b000401a44558002417216dc5b10e95033655880cd05b62b4a21fc5fd03c910b62c3859315511096055859d103e2f444038c1309a61a941c585790c3e3074228820f10460a7a193c6570e060e4c114869f0d42203444542f18d1a30a2038c59307261d8434f86a1101a01c216dc4af208108a632f8cf083ef02ac6dc81a7088615ba0f9c58705e1076e28f860482c72004352861e82bb161c68f415b82b6057439741218b5e244206fd0a51a09033e35f8d04819b2af45ee8ad88197206c24b40bd80022e345f5825d09c902be79b81a880c7144c0f940118452396a000c001062a00440578063117102be03180010dde23da032cf031a49018e0328063044e02bc000854b0a9a02f2057c0af0196243400085b50f99032e000854f11d102be05780cb002222dc26a88e910fe22dc000871f0ba6079c2f788510e2630ec33d8897066a0bba065c001017b1f34849890c815f000418a851f11d1027638f807d8dea019e35982d480b3086c34588dc80831a245b440258e4245da000c0011181008e33c8650802f16bc31e4001802e009486480010046243406780cb00ce019403188950256010448385c30b62339476d8ebb047a3b2c1ac8e3a80832434296859b0b3e23ac2aa86a310d5009647e8017a19200042c18023121a005c2a28c051a12209c19d87f70bb643dc0eb80250b3e0b6c71d857310bd00960eb80cf0196171c71d4017802e008c00080cb017a07ac2cf9096802f008c48685450002425c03e859b0aa90006011890d03ee01040b180bd0196287c0f5812101be147c066832700ca3bf400088951092221c4474001817a008c06581f70082058c50f81eb142a03340908efd06d6243406f84311d72019403184eb07ce016408887b722be46043d7801708be0e64000806b19ae340409381da802f243406780cb017a005c05780250b92018c285848c804b243406780cb002e0094110826b013a17246e485d51be1) (ReplayFast.packedGroup 6 0xfbe823904f07de361a486c6bf1219250635e86b30ca524ee06c8dbc9273237c626492d99d62496123889905ad24865908591131924661078e730c45243e2c28591133524363d088f8920f252c2c58a509207257c2c58a9091fb16642d18af891f3356c2e348f78a3e1814175405f80be374a47ac12b162123b64a78595148923ae475899f0b1225fa475c58b0b2e2be2474cdd3048a151452448879d36221c2cb8b0091bf0ed446ec455121d236e1298cde83ef0e2c0fb48d793460cdc50148d591aa257c19b89ca91ab0ccc19a89388ba3182c6e085d10c99210e2a288429193085c44548c58a662b82460c3ad100121ae1238f73043e21aa45fc5490b52026440a88850e42079c55b86b70f921c4c72282568d231a4448848358eda20c61478c588fdf04cc27188148f67464441981c306c51ce62a48c148df3136c2dc86f8893719ec4a6884685ef087c17b445192460f642e340a99062165c3f740a38b3a1a3424d84910152028c22885d30de90e76344873885db20d417685970b162b8a00ac0150f660e72453c58512f11b064538e1f0d8117f62fe898d0b2625fa2fec5950b2e2baa176c703106a17f417648bd866a06d245cc1d90bbd22de36686cf149522d666680d680c73d347a48dc91e863d140318e9691670ed42844647965a191a0b5c16b006920de42f8bc702d234dc06b465f9506164c53c4619906e197a11ac2350b662cda1a5c34b0c322bf232fc65f1311229e70f898a914b229449d83351399229619b833312c1228652c8537148505ce0b98e98826f04dc16a489d943e0b5444cc3b50746171a44ac895146a164c51f489794b6163452248958b1e163451848918b8e0b5241bc5950b2625ea26ec4dd106d223e29f8986911b14cc543488b85860b5a443ce9b134d220e4418a310b2e251a441c5950b26251243fc549186921f6344900e8e7b1cf414c487b8c9621e61ee887381aa08b2435c21708a9218e1df83ab0069217610f82170c62000242ac5a904f2026428184e309b121460fc860087f70fec45f8d6307fe35c2426c5970b1628ca418c99b0b1225ea3f7c58b15ed1f3634490b68f931bb43d38ab68f8f1a044ec47bf81a20d1c72147bb83ce0c4a3ccc50500021e0e2d085588edf0ea45fd476d80a606a23b2c60b0c950ce62c883388e971a0450546a18d422bfc2c98b1e8e931a2c80442a385462e4a31bc0c101aa13322e8c5d10c6d1d1653e852b15010fde86a83f68e7b38cc14d4739877230dc50e47238a6614fc58746c18b2625f2350c58d0b1e2ba20f7c25103dd1a4619d8bfc8cc300cc00f82208cbf165c57346479cf22d1230cc5931639185e0f083628bfb16244c245f383c6068a2f1c6fb09be1b021bbcd6506ed1746455843a8b7f2f0c42f42f3857e0bcc16a41e9892e07a406b45bb8b0a20c22b2c2c7068634cc71f41038b6a040a2b0c6870bc514be26a82ee885b166430285ff0b7e125a212c5950b0e266a08dc16d02350ce62da86c306710d2e2c7858d15cd0ce685a86910ffd036e1a580d6812b0fa48e6881f0f16201c06d89d715ae1b2c01b83390fde27644b78425066e165c557867905622b6c46c821108d64744140838b0952088c04a906907ed10964ec838d12dd0ce64eb83390d961094381892d042241e4352852f15760bbc4b7442586721b2c212821113b1109683c86a515760fac4b743398a5e055a143cd851c62389c5c1900a8223079c2d287210d96005c302833b09520174157846a81b700dc06d86fd02221a344b78b6915a213442da8ac4822300dc56b91cd0cfa036c41387f712de2abc1608111050e2b442a282e383b21d62143c0370b42112456b91cd0cfa28b440e87910d960b0406c867922160a1c5e38331067631745628df702561a9c1718c1b19cd0a1e145828721ea1942088c81f100e2aec72e876e81b7036c8e6881f100e2b5c01b86c30cfa1ffc2c1811106722b4421285850d1a02ac3508acc884b2b442c78aae86732b442c68aba822319f40f387210672044455d43398b06161c2c98acd155e05bc5b540db81b60ce42a340db806e2b5c38080db0eca0ce606d803715ae4734380881f100e1c84088c6fd026a1d2a06dd1cd103e2b5c01b84250a4600dc56b91cd103e109433c817f04d600dc18b855b05ea0ce488587bb0e921f246c2811108be02ac06d8dfc82230f04263904520aa04448268ded0f7e4142212c7030e021b2c2d281e70e42109402e82af08d612a4302851f1576304c1c58c1d1cb910965f6833b068e0d147e880170b5e147c48885bb15760c9c55743f98ba617f21f5c53f0c8d0c8619a833d204e16cc0ac832110810e3619b884a864b0ccc42541b187f216cc2dc8ac0821b02ac2d581a4806f043401b8ad9145e29bc362867d036225c419a81b5159e2b1c0fac12b057a0cf40fa8df6820f0cf48338799020e43aa0fac7930e721e6c083c5af020e445a0d8c10d006e29bc51782bd067a07d45678c150ab2137c7b98ab7158e0fac09581b10f1d07d60ae8ac683e716cc431415d825616e439c410782aa17b201bc3e9145a29b401b810d067a07cc33e81070a3e305433e815d020d06d60ac858b1119057615e86cf239a3f44322881f103a1e6c8338791222e06d42b08abe820f1b3c37090771796207c2d7879b222e05542b085ed159900de01b815c80bb)) (q (ReplayFast.packedGroup 6 0x19e40598b2902a60bbc5ad415380ea164425881d90bbe1ff43b1815102562d0a059c07501662c24344815316b61c842d1823885c32b7c02c8075061e299404b89af12520b842ab838f0ab21c842d0820716861c24095840f0d1e200487f8e4d0795103e486908b05ae0c6c19483cb8266339a1c7c30f125215642d0820710ba275a170cadf00b201d41878097135e24a433c82e10ab20bbe2d082070c5a275a103c5a10e4211243ba820717790b8656f8b290ab61c840598b090b461a2411cc44916d242dc103caa51afe05e2059c595095a103a02cc09705c2016481b40978cca2b7a02cc05905c22b7c103809707d243245a18a6512e220aa04bc5a1135e0f7c506866518da2ef43448b09095a025c81980b31be501661708adf135e2d6c25881d9047201641f4903301023d3a103c2e115be26bc594855b0d8e165417786e5040e3adc61d8a0d14ca25b4860820f0f3e01d433282b10efe093a177c9af1652047c1f48e6c85c30b8463482ef071e16845de86790c5a18ac40682d2871f0b844d78b29023e39a2177cadf135e2d6c25881d9205e02047a542e1a19229942ab8255047216845a1897102562f545de87c10cf109561ef867884732d6c56f84b1135e16440ec85df0ff63adc506833719c20bbc6004207935e2ca42ca811f0d8e1b9475b8c3b12da2a941e581b5071e2d5447e8b090df61a245de41f59d2e071c76d40038e3e0c54001807c810342cc6934003862a000c040890115b502063d18655219225bc11c8ad10b22076418a871f158a25c4516812b17a62f546a280812166349c76b84af155e169c17889d9066e37ea001d0c9062a1c7c00184fa8103126c1ef880280070c5438f87a312e20954001897d0cfa126c0408b3c80070c5461d825504721e8c00189a7153a0cd40fa40038caa0c5438f8971047212c4001836706c60b8462881d302461234103813f1dad000e25890b31a4e000a177c1d72166349c17741f596ae269c52d8a9d16721b1437c81f516910bbe2588c6517c9095618a871f0f4608e43348c3b07be15dc26480b910060bbc2c18255110d200e33d894d1d1d0bbe4b6857703ae1324177807517091e8e11c85528dcb086c16c42ef97ca2d620b1c67d0d8e0cdc10885f902c60bba0a9c4b103b201d408f90711006054a11cc71f062a08e403e45139dae1a647614239862a152c86489710472144c3728aeb148a2aec47a84ad00ea3b5c3c28cd68dcb0c5438f86e509f515de1b3857706c51b9611c83150a26152c3728b5d219225c438f87a30bde132405c87130f8318b416c47a386ce0b846eb46e58c2a397433a83c10cb64082289d0c90b46144c3448bbd0dca05e2289c71f062a19d427dc0670de508e618a854b219225c438f89010472291455d88f500ea335c17084c906cd08e618a89010cd219542a584fb0bfa211c11c8b0515ae26ac2568075081d08e618a89010cd2152c27d83c10bfa195486489710e3e39745e087a31cba19a42a583c10bea179c2648cb1203e353411c8af3095a2b1211cc6551eae144c3ef90190fae190c31182391f511e8e72e836705c237aa27dc315120219a486489710b4613ec3d184c9167a2b5c52f8075119d1e8e33e85a30d8e0c5448090c90e3e13ec2f384c903c202e484582d50d7e0b043a7896d0af61e8c3e08a8b149a06d459847c18a5e1e8e4b78c23133d13ee18a890121921c7c1b3836305c202e484587a305aa02fc1608c50881f0e3c08f840f0f8213ea13cc2790ef111762c785890b2e266213ccddf0772169c34482791ad6014c0008cef015a030c07a845d219d288e498859713b926264c485970b1224d24c4c92f0b162782212c425162e162c4c449498b1616244bc4113982a044c06e49458d9a14ac5e5484d909a25142c48948943b27944f789f91f7a2762490c9210b1a16544d34a15842e000247cc8f90b261634580461d900e1f6c30e86a509f107de0fb86ea941f086c34682d7141e1af48de4a0f843636dc16b85730d7a3202176c6ff05d9275e13c8069077e15ca4d1cb450b16268a2e3c21b1b6e3b5416983a5076e171a4e9c2130ae527361dc80dc87bf0f7c6db821b01b2302c13c83bf0b8d26ce34482d71f320ea42e3450b8c1a136428549b189ee0772232c46505a9262e26f90290bd9261e1dc8854930b287c67583ab0bc125de88790f5178d254e16c8271143d23e6575858f164122b64a989aa914f2a841148a7a913b1a2c8074889a322317486d486b9df2464486b81c31d1236140a28f5c8343464462e80bf038606821f6c8a712ed03666ae83ed03ba1af406c44658d7e23e204ac6df012902f644480bc80e314dc038443f8b5610fa015c02b08c91d8629587608a17183428545c38b862156675886a8fe733ac44e46ed8e421bb2309cceb10a900463098010813316a404c46af8cde1aba2b5c0310ad51dbe38581a88c1b18343b747a189c21e8230fc5d30c3d0b3e0dc87f283770b3c0dd4465803a1192003c1b9000d03c607888ac87bf36dc1ef43ed9b6e0fb237acf250de917862f082d892fb19f452f4957866e27ba077c957066a03ba4abc957066624c24b8d083026525b64b683370666258a495c335125525b64e783351279170e67585c292d314fc2998a7c92cf14cc4ac49619622073c58c49538cc625fc114898c9287253c4ca853d133d) (q (ReplayFast.packedGroup 6 0x1a3487f8213003211541fa855b031a13ac33c8d14831b0ad4154829b0d1a1c3400187090432086c87f8213003211541fa855b078a0de40c68d7b0ab10a6e001829b2282310a14dc2190426086c24d84eb0cf230ec16a87e512460a6c04684a28b7f44143b942a980060aa4388856391a6141a05dc1eb01762002154c2b50426000c2b187210b42310c1b3836108921adc89c87310552310439e85f50921158e15a82130006126c29844eb8e3e27ca24dc5590e3e09a41b084c921660714275829b18760aa215ac213056a126c86482d5045a1acc35e864a85c3151c170453191a6141224dc21b223e0162249cef51dd611bc6da447587d20a1a205d1990b7d0fc618a806684d30c5438f836684873d746c2813f1df108de8229041081635a20eec3151ade23fa0c8cb8318de0d9207bc0f71e7e346c11e8f7e81ef3e841218f6a812f2d7c80340819a5a3eec2008fc280fb405476d82df1f65000e03e8b130006081c18d819100fe0c3c18a82d71116248c07c8557012e08c48058f91046e3f2203ec0031bca2c4c103831b20c601fc18a82d7180e222c7cc80c1017e03dc07c85570cf209a4345874f0925000e0018b1300fa158c860888b012e0a1c001807d0ac6025c8608b1316de19e424d831d00b202040ee80410bfa3a3c603861083bb2484603896d11d219e433d8e8f077a3e62040c00300fa158c33c868b0cee182c0ee888b21822c4c16b8c07141e0b14815813307e20d6a03ecb13000611d4040800316262dbc32a807d0cf2086c316804121922ef42cc80591d1e17f458986e71ba6207c40e87db21b2287419b894280fb0204390800300f902065898003010211d6864838508c6025e331809688c736142988e88870b0c5484d40819242000c5898b6f0bfe19e433b88c9043e086c31790c90bbe126c1688463010211d40fd80310709118e2ff8679043624840018b132192016432a862f0c5a087c231835b0c221efc8c8461192da374a231ce8f06b604cc8c88031017e034c09180ad08c5126e001849a8bff000c04e45df92de2b144ec87c7145a2b7c19b86d51771000e28f80030aad171e19a86f88ab7462488783608a8741146c2840d08020f8c82a43c38786131c1bc83728a6304ec43545199df2361409d8e888a2710045c890548a1f198c81b41018e4218142ff8101223a12845fb8364877b0ef44d944fb98ba0d6a26ed19106b5132606084c88937126c11344c981a207aa258c4c70f3a142a256c0d51ef1126e8788970891b088415c803301863de223ad0b301020f740fd43858c7e0e14854846687f70fec48d447380ae0b6218ec30f01220c72232cd851c4e402a185c92305ad00e664d8039032904664fd8119137d0406080830a87c3168431685070d6e2ef21c1c50707061ac435d83e107ba192c06a88f0881f343c01c8cac87970c6c8318068871f0eac1df862f04dd0bbe1d3846485c3150c2988b3a84df0c3c2b98c070639081e18d82d883eb0c6c83182d70d7e14120e4c40d06e6131c242894c836b1af41c4418d8d7a0b5203ec31500f9046609590dd1bca418c0c881191b663ba4777839b1de505463468370829f16542c389a0829b03548c640b383a620145cb40598166016209bc0ff099902ce0a780b316860534293852d16522d6c09b8c03168626bc1878207039219ec532812b0fde2d84362865b036a0b0460a85a10e42054413785cb097a181482d8b7d102905465c08efb084e221209bd0c901662d0c0a6852d16b61c842938b2914ca25c40958c3b026d05360598b43029e26bc0a6818d061e299409581510b421fbc1038be10cf6072477b81b5058209bc0fa80e3186630d41d183b30e422d8432d8ef9084e1a3c37a83510c0907d63908b430da22d542e5858b1ef612f40aa905b0c0906d64d78aa50e720cd40da8b54839316bc2dc8b8108ea2d520a8c0b3029e05440c6d0c9031a2d0a0a6c0b3168626bc594811f11761f8c3ed87670ff63a745ad872103920c3c532812b029a32120e4c0b31686053c864818d92e23b8c5324137935e2a9439c8b5502b23a3409b86170391053e28f80b3135e06341878a65029e15240a8c0b3135e2d6c0ec859116860c3c53286d50256249c1f385b521ee311c3fe833f0ec61f9c0a885190a3a01bc26e41c1876619ac17b8f671a861c4450a414f968604ac28f8b290aaa047c45d8c850e421f8c3b3814d829a053c01e81d711761f7c3e785af0fba165436385b90bf22d5450685991ebe422c3008b61193a2c24254852f0726064c239418da19202cc5a189af14ca25c40958bd517a606342a48b5b03b216d40fa418d968604ac28f89af165215542ca8c85023e22ec39085af0b721f7c3f187dd16aa1cec3b385f90b3205345068bbd03ae171c33d860116c214bc254865b0c2102ce18a871f0166147c03e40b3862a1bbc05990ef12e23b640a9ca6302562d02059c3150dde26b418a86ef0a9e15345ac80b30cde019e03388fe81672c9c864871f062a06340a9850f06c203f40f581c110be02ca0a9cb270676054a11cc12b0a25054e08f8152831b19ec33e884712fa42dc59e8b2d1909054e6228b4081672d0455183350a5d016602c8db10a3e027618a809c80b3000c4d78adf012e0164187807505c202cc6c28de5063601fc7448dfd05ae02fc07b874f031902ce5328adf1252) (ReplayFast.packedGroup 6 0xd6407b408191e6148c33b81fb0c86020431f8b6f0e223e6410d82d10626119c06a80c301a6129c15c834d040a08f404b4075806e000c479807503ce169439081270c7a0c3c25083fd16de01047af911d099603d4066c1a50c7a16940f385cb02de040203ad0c9000623cc2918b6f098e16ac01b86890e26048c8c8807501430d741ad40758006131c34485ab0142031476a8ec50bc2189c189815d11a60e2201bc679000623cc03a87210a4607d40458037061e1d4201bc523006e02540668c1d062507d600188f300ea1c8429186790e1a1c3c050840d095207d418783e90e4d07d62918095158e2b4c5178abd09aa16342da85708143131c5bd849f09320284267415d8246131c0188453198e113c8808d3a80eb000c47983fd16de057483e80750dda122c55b407582ba000c47983fd0eaa19e40fa808b006e01d486041f583ea01d633c800302ba1d5447983fd16de16ac84583e90cc201d4864803683eb057400188f307fa19e43aa90c1006e103424f882307d211920aec00302ba18f437681c98942132c07a8ab682bb000c47983fd098e19e404580cd012a198c1879036819b131c066408b846e022c1ff84011b09022e6be840520a9007e55884af15a500362d485ab0781000e001800d062a007c0fa87830795010e0c884c9045900e68448ce6803f003418a830f003e00bc16181330072010c0ae8217042607f40ff8037012a276c5e38e1705620d3c8558c9a8087003418a801f0cf2085c04540398006003400f831502ba085c10181fd0cf20fa4097804316ce169c01c85030d62192c5a88373090a2da45d580cb072100e6001801f02ba085c0218b670b4e003418a867907d204bc109830f0586147c27e8271040219ec23e848f00b21b24370881f100e246436e855907d219e40ff81fd003a0a6c01c83510bce385c6b0878f11aa2184483833d1205010e0068315003e057410b83e90cf200cc00180430a1201d42d080ca8087000c006815d062a007c10b867907d204bc109830f005e147c2ac85a1177a0e0c33d83f300b2081c021415d801a007c045c033003a09ba03ad045081a144c6c2401f801a0c5418780030116095400f807504ee0fa401b8095081625dc5178ac7025638546738ebd028a08f475283591d9901d6001800d063a0c541878d5d10c6057200fc003001a022c12a831d062a09dc1f4812f003e015c22a8075102a140c065870f0b4e1f140e4407584ee022c00f8057001a088400182d104aa0c541f4812f061e09c4346893b0dba000c00f800d0116015c12a831504ee0fa4097827105a20884346893b0d92147c02c86e1104a1dfc1e28379041e193411180750499007e001800d0116095418e8d5d1caa0aa400f8b5106e60ad401a88150776131a15ac2a9000600340458255003e2d441b98e55074e2054263401f800600340458255061e0ad400f82d70d661af443d8922856b000c006831d1aba022c12a803506f20c2a154c003001a0c3c0458255062a09dc1f4812f0ab209c416b82b500aa0b84118865106b20aa2170c6bd0d66248c325887317510ad618e82d7121a0c3c2518923046219441ac8c5b055301d4207427784ee198c02c42778116000c00683ab077e0c74137863108aa095418a830f025e09c440a80cb08c509c600683150006156427f8bbc84ab0c541c78678840f0abc43a418d895221d20aecc07006d022e0458e550116003418a800304aa01a205dc33d057a0572045c00d063a0c5400180dd040e09c400d801f043e0fa404585050b8a142427484c7019602ec0c6408b840e003418a8003063a09c410f801b043209dc021c003001a0c542ac85a107d204bc5de868f061e0e0c283906115b600341878003062a15642d083830a0e4184454812f177a19ec390851f01ba0c741fd805908ee130c25d808b0bea0fbc1b285d3217e342c30880430abe2d4a13bc00d069e0abc1878003040e0c542ac85a107060c74138821f07d204bc5de867b0a3e08647878bc7006e0fcc43a805884e311543cc42558f061412103c00d063a0c540018679043e0f8422a85590a090036103800c81272f0c181400d85b20034001809300ae432406482a9001a09c4049c003012616842b140c9812209da049c09305b102ee11b8d8508024152049c0bb0006024c06486770a62015c5a88255073a0eac26382e11121095606580f28193000c05d84eb0196095402b82b50c5e0eac2df889101920f74170c37311850ad6275875c81970b8406542a98756224214dc6790442099401984ad0919095600180bb0a61003600682d881771564049c6df00b1003600180bb0126086c33a8551001a04bc62182910506204c68a40bb8126086410d80030cea02ec12a8b5115b60dcc263868d053509561c2800d04a90a6e2d383a70a52224212acc33031a0b842a1418d819606c42e090568177019c2ac40938006063405d82190426024c448803106f61154620854b0e42086c12a83e9025e0fd42ad90688177063414d800304260864049889106f611541548559093609a414181c50e2202ea154cc330a021e5c22c870f21660d9a14dc21316f6432416a8b831281063615a82190426086c00182a905361c24386868d003243fc1e2845507ea0de42ad818d0bbe13ac33c864c8bbf152c33c8772831b0ad4154829b0e1a000c38482190436))))) (q (q (q (ReplayFast.packedGroup 6 0xa094c5c30b5204a202fc66314160ccc02f4287850e27ba0e4cdd303920912185c3c905ad0c062a2888e85df1b3c15e873e85d312bc2a288b885cb242c199892a85c3269c4ca8fcd133d0b6e53e832714e50b3e3358c268577076441387f70eb10ad62a2888c85532a1c19a899085370bdc3358450850f0ccc5dc405f8d861ffc40f860300bd09e620f865284ab1b3c183832504aa24d2105c325041509be1378a5a84ef198c52f8a4514b601c451d427391762cf2138c663114e2a12118c231115230ba137ca55129e29342a281d905b509b654c8a8912be2a440ec85ba8407080c4e841e5902e079450d4267939a09e2131c5450a6627d212acfcd12650936192895c824710e421e849d024508f62648364846f14cc59c4221921e268a105c9c9060e24da094c217043e000422a8128841326bc2c88b5a836b19f40da42078d1a02445e386f502e2096c2b78402840b2ca42ca89ae84073a143994201a15638bc67f813b1d2907f665a813f1c09024e049832c83f71a7c07841ad835a16542c589e883eb38d457287fe83cb29448518a4a83c71d142928537150d072636788a0836b1a0450141b19482164c51b41af8cae08a41f58954835b24c42c389348217042c167416d81a2098c64f41699132141201cc6570e45007e00f80391995059e213860482bf04ac249415d964e16345ac414f8d7e06d2091c0fb0999046608c86830d0a277208cc9ed0d0e2b9a080c14f1636162c4c740c5818a2ca207ac6850d0624bc4e089b513c60c844f040f38b222bd2078c6c51b8903365ad85b51685032e5068337135d03161c98b08818714fc46240a195420ccc50440998a8215ea04bc169012b0d1c42f408b8a661514577408185b20864448407586662dfc81f4057927e13cc4b240379dae404416f8fae8063079c3b5802b00ba00b660f87b8805706b40d7872922321da2011cc0b04361af45c4401f8ff2051409f8e148033203c3df8176801f0f4c4eb400d9ea635b409f8eea80070034001831b221601fc6f28c070036078c07c800f10760d92006c003001a006418a801f0b56008c2a981e7004a2fd48648c3b23da068a011cceb05de287a00fc00300320c5400f80250b4a079c16c8835156d007e0018019062a00342a98a1f00ce13f437485a90e3e0c5416a86b90e26287c2398ceb09461af44c282d900ce254c33a829104120d8200cc00d000600642ac81e717da16940128bf50aae287c87881a9034611cc8f78cdb05de316a00cc00d0006155c00c8987000600342ab831d0032243416b855903ce314c2d481a3156e1c84187867907d204bc66d848f09160b741c1860107f6057c04a81e515b10066001800d0aae156455b872103ce16a418e801910aa0f7c4eb821f0f4e02c43188601017e030c3ba85ca8033000c00685570b5215640f38ab70e420c74187867907d204bc66d801900aa2d9c62d819100460a547f740198b52091c06e88010eda189442880b0801b02740018037001a16ac00f812700320ea406285e08033000c01b800d003e00ac09380cb16de006402b83c7005a00c41be807507ea03ca03ac01f010100ae67582ee803f003401b8003003e079c3908c530f91007e00c82d1063a0c3c001800d0b5601d40658b6f003e0c34285835d20da059c26e401f81960fa4231401980ea003443e800301320ff401b80750056430423a400da192022c0018037001a184c03a801900ae0ff45b7863119b60f0c8618133003d022e0018037001a184c03a801900ae0ff45b7863119b60f0c26390c3061e04cc091401f8a1e131c00f4019800600dc0068075113a430400c81e70b4a18f437684a10f4e44740664019800600dc0068613218201d47ca83fd098e00645a883730e6e0a1a00cc003006e003430990c11f2a01d416b86b312461d941bc8878801b00341e0801916ce0264424850280eb01d401b86790c5e0b6203ac037063a19e431783bd006e19e431580030c260ff418790c3026601d40508003061e04cc5b78cdb0e26167c04b407580060c3c33c8613006e430c09983fd0142000c18786790c2600dc861813307fa2dbc3178c0706b601d41ac80f10e9101d686181331f2a0ff45b786790c5e185432a835b06b203c4133826d00ea1b9c08c4075903e1f6c50e4037a19200dc03a800311e60ff407a81271daa25c406485e100621834258808b0a1e007a07ac03700ea000c47983fd16de0c7407a83010436087c10b82d1020216ac0208bfb0a162db435d8167034646440b680968203000c01b80750602087c10d88f307fa03d408086ed0342048e2318663003d040626381c90c7903d6001808b081a0f8c5c88c271a8600c43068625156e12c203ad0c900ea02064b8822680eb000c47980750dda148c040870f06ba13ec0d14081800623cc03a86ed0a462dbc01b830d006e000c47980750dda148c5b78081155603d47af87130cf618b418982d70d7e0aec35982c50586082c099801f06b6077c1ac85230caa289c370881d0f2228b4674810101ee088c11682e905ca035409d85c90e323a1a080cd1b19c634e4095827313a9007e5638a2f003e1d4a07ac081000623cc03a86ed0a4600dc388859f1f32086c10f81a1012f17040d88d831dee04ec7434081806e19dc00188f300ea1bb42918b6f03f6190c04087130c5a0b5c162813306b6) (ReplayFast.packedGroup 6 0x1b7c13b82eb04e20cf417788f5045201c6580810315e500e602f88470222000c0f38721218200e416b8ab70d720b0c2b480a519b6064462d805d06763f442d7891104be32ac1bf404380be04cc1288c0700e2017c4238251239a207486c88250e76207c01c86c3110e0c0c3228043035d06163548a9c82d301a413782e1239e1aa454e8a95030a2a2a034c545046d010e00190c105ae0b6435f86b30d7a0b0c18e81691132147c03480dd0e221c3c81580430d5609e4157807303620cd44d3427984f219420d7c2510006247c16b86bf113205a406e851f046a06ba0b4c16905ad01c64238ae5239a207c361830305b60c043548a9d00e22a1216dc6cb04e20c1c45642bb839e2ce20d7d1cd104e1fdc0d742518006301c1a08250855314cc4ca425180be473440f86cb0bfa14ec45686a904e107ee35982d683632a3c154853d143104ce860805f180e297c5508183167904660fd824480d7164c1c98b15045100e68608663000601ac06489250071042e36f826305764732076c5b515b903a64bd805915e101ae064806b01da03a408581191462301c538818315c104668e6881f100e03a446c868504221e2c08c870308e20ac41404119a39a207c0748685104a1cec192809b180e2a02085d1cd103e201c46c879b072600e40bf853f023222542c3858d180e29dc62a8183207e0cf408582ee8233473440f8325180e29dc0818a7281d3473441387f700be1b7c4f881b1023227ac4db89dd0266191412880e91386060c4f340e982fe21bc43889eb239a209c3fb88250e760c5c39a8add00e61d642db80e90ead09464ee82e3126106c636f89f10d9608a41d540ed80d60e8c02f8e29069603b471a86450666301c53c40ed80d6017c343864506661dec6038a9881370ac4039406b87224734412877f103e1e2c40386cb00060f9c1c183a70362084446c90790c0e03b41c2817f00d61c0c08882b1049e0a0404d851f10e9026e23680e7013501ae1d391cd103e201c46c83850d960e0c10890790c12181c35288250efe0c94322806b113e29c4509839505620444235824f0a3e12a4073834705b501ae1d391cd070620943bf86cb056204442358251049e147c25480e7118e28c40358ae1068f244409285af06f509468e6881f0f161b2c158846b095211bc48883470b5e09440fec78d1fa103b61d381b1239a207c1c18211100e23641c285a5075213c407681e7156e38ac31d81fc84b34734412877f103e1e2c158853504f6093c12c87170f521e221d4d1cd103e201c46c83930d96084483c86a70d4a20743c883250222147c6038a1114e604ac6fb83898e320dea0d8c05f036229045878183180e2a0a0d8c05f0712164c0d88af10306301c32f4389800603241c1803900be191419981110a3e301c50d8a89025613541bd85af04be0e221d3c3a307520e9c1d5c9b513be060c60389c0875326dc4f38183180e270a1d3c6cb1e3608a21d1c05f137627dc0c18c0713950e76502893d00b227e21c8c003068315241a0438f8b5e04ac26a837a871316940f38ab7034618ec62e801e870b032401c438380be38d21bfc05d0466194201cc6df180e00e21b9c6590bc50c0e443897f218e29ea176cc571c7e33d417642c783ce16940d14093858e0d0c62b851501250bb669883028537070c18141d183a217b20b3c42b02cd09b62c78c2a84ab19ac6a140d9866e278a02fc05f01b2017c6db825484bf18f4218891080bf301c02f40f584be0fe202fd0c10192017c001829b05ad017e86080f50b861b7c6e783730a7609b407a85c30cc618e4388805f0dce207c3cd86a10e06079c59381a30b26055453d91b31475017e7478dd30dbe0bb402f89ce85db0ccc551426da182032412ac003076e082e1d2857283cb3a3c71040f5a182301c07a41af96b243dc4d641639e1e0d3c19540f581921b7c01c80031dce373c1b940ef8b66134202cc52d1d3900e602c82d702c603d471a86b903ca19748e688250e76207c3c588071c6a00e40778dbf12d2084446c82b1066613bc34e828108de2312077c0391c6a1b2c077858317e22b92077ce2101de371c27681af066a0ccc34d41e591aa18643918e2081eb0b5c0b180030d7e0b0c49c88990d9601a428280dd0e1e160c28f80f503ca0b9446a90e3103a43641bf90e3103a436440f8255041507962c1824519d2197442140f58cf61dd407a88430d9603d4871826d0c8e207c6848c55239e0794868416385ae000c14d81630d823a3c452886082c71af416282c3000613dc31c8711147900e617686cb00722b94390868f1ae900e671a803901de235432b8e37140e207c30e8393018625d40b189de8073191401c8e2085db0bb43658e3510c203bc17288d50cae38dc503881f103a187486c839306fe030c183897486ff0dfc4b383370a6627121bfc37f066e271c29e89c486ff256429e895a86fb265c5468321149d0dee366871486e71a241b9863484c7098c6f1430b86fe0c2a1bcd17b2359081e37a83a1040d0dce6838676868f1a0413ec2b104f905b673f816d16f90cb649b89350ec224ca123c2c10662327c0bb420d888e3e7a01acceb10020ed41d189d3006904ce2c7858d13b903b662e80ed026504a62d48129063602bc10680bf220217ca106c0b1041a091a029c0531061091e029824686370ca46ae430d917e)) (q (ReplayFast.packedGroup 6 0x40c545410b8b1a225c54e81831671041e502810313f103be36589ef0a6a29145908a8518aa173c14340d995460ccc50540c38d4a312a051d1111dfd01be25981a28033197403791cd104e1fdc00c80030186036408382c101460eb40398ced02ca03bc09240738122000c346810b00e5028e051811c82cb0aec5a4411d8d9604740b280ef163105968e688270fee3e14092c059166104765a48d0d1641028e04880030d1a1ef4085883901460ec408cc20706a630ea085c0910582000c25c84c10ba605c445a4107803201bc06180d90216473441387f7103a436440f86cb020e33b40b48cf6820f473441387f7103a047408381191539041e19a8106823b473440f8921030a473440f86a9239a209c3fb811980b22a2a085c0d9239a296c41387f700b2293206cc0030d1a473440f86cb0b461c84839907517f211240bc891301b205646868a8481b32a5458c85950d51030e001806f0032253c43480c30b4e2302061c0c3134e2634081899481871a342d1844912c6060c4ca40739072028a037c07300de185400c8e83239a1b1440f881d0186036441387f7073903661608003239a207c3ed80d90e06042c4ff81cf13f1042e085887f0681042e45d89f881b3473440f86450aea162c4f7887f13fd030e4e7896d130215d4061406fa39a207c30a8e8300e60cdc3628ce1100e1b2c00c845f00de0c5c06c88d9042201a412c907881b301cc8e6881f071a162c30a8e8300060f9c00c845f01b2042c087c54903d9042e8e6881f066e15d41c688250e761dfc3c58807103a1b2c47388e511b2084415890790d3a093c14086a50d4e181c30480e7007e062c0cc90cd024a043a06cc8ed10fe2952037c073239a207c1c6858b0c2a3a0c19b85750d8a3384001881d003201bc06c8ced1642041c52d40d980061c8425f80d9067a3f4417785af13a223d206cc8ed0e722952037c06f150a21fc54e40c3939e27fc4de810713dd01ce49e86151d06473440e90d9104a1dfc365894f04220ac483c824b0d4a265403989a71c3a16d42958ea880e7000c1f386151d0617348e6881d21b2209439d877f103e201c365801908be253c43388d904220ac483c869d049e1a94303860901ce1c5c01f87d5024a2654154915f07a2146a037d1cd103e2a542c5884b139d009e01385850b1624da013c9fd0b2224d200cc65d0072083c03787010e06185400183e7004e006436591cd20f2207c41386a5100e1fdc4688b011476188c5798e1d0b6a14ac19f85d90bb606443f4406f8c2a00e410780190cfa221c08c403b81b225e2013c65d0072009c107868300321b2c8e6803b103e209c35386070c12201c3fb8623072a042c4438073218a030c037806905c501be1098219012211548e6881f100e207486c8a5b00d22ce429e806f1691030e1748a9c80e7473440e8791104a1cec365894f134e219c25780730a8a030c7db410b8072083c34191cd103e201c3118393104e1fdc00c8b21162214ac07640c385661c6409282e680df166c48c40278d0600648e688250e76009c22e864500de0b04061811d066e042a08ec09b05e5030e40e90d90dbe030c19b8263137227d429e89fc818726640e7899080df1a0c8e688270fee209439d86df00de026c179872d04c643da037c68308ba19148e6881f00de431419b89c880df117412682f2804f00e41078683239a207c403862307160064365803b0c0e18241ca839301ba473435386a5103e00e410786c303ea0cb48e688270fee01bc19b89eb1ffa0b8a00cc65d0006006401c86c3004e084c10c867d0186152446e8c15012222044658859117a226a061c0190072083c33e86cb20f21a9457581b112fd009e01c80270006083c71a91cd103e201c311838b1109009e00c8039041e38d42e686cb20f21a943038609004e1c0c061833703622772061c039041e38d48e6881f100e188c412877f0fb61b2c42b885312e61a6c1cb82b108d6093c38b87d512ea1cac08e84f4804f00e41078e35239a207c4038623103a1e44412877f0f16006436590790c12181c35380030b9a046401383230366434c158827b0502093c044804501c21c5c09287d1018620a419f87aa8033197400c86cf00061a0c01c820f0d8600ec37186a7103e201c311838b07260b9408c8347042608640b28549182a237447d8091120a21a42e388ae82cb20743c886cf131a0cd454282c112c22fe4145832b067623d4173406f8d9e1b8c412877f10b624c4158824f00de260c092853307120592013c02703650d1e001896d05821efc407817711c60d064ab898c85cb17f447188ea8033000c3418039041e0c8c08c80190426086434191cd103e201c449862311ba0e4c52240198d1e0b945fc82c100310cb64db8337128d0c8e01c820f110621342a48c33060f1b2c40d43038582203a180c39309f10966304825885e724dc257832c8367288c2c98595125d059e2a485a10e420d440e9860502ce12f40d942e188ba0fb216dc59b13150b5e2c2894885871abc37842798e0e1c2c37d85c10c0a12fc6e0806d097a46ba0adc08702b509be33585d084a319fc191407b811e01ea11bc6d10e9905de0bb912a8453149c29741b18b2a0faa0d7c2f310650646075883e82670ac42b04111976e36a2021c4290f7100e6099865d0266010c01c8c07000624b486086cb00be) (q (ReplayFast.packedGroup 6 0x3ac79a80f9008a07ac2f780fa808b03ac79a81c31e063aca00dc04500a2001c0758f3501f230b40f080551a4a01947258e49003604ec0988eb280cb30b407c80eb1e6a001c028804503c20154390829506e20a4c69e40558d5605448b64045800e15a40758f3501f201440f581c3008901460328fab00c2001c0758f35185a05fc0cd819f1c923c4c084807f1a4a04ec0a48eb31f62070c0288055035e464408581270a0e155204cc1c30131039e0758f35038606e47d98099a3d2045404c85c080ab34940738c2d00aa0d5c1af8fa717923e5c68a8d3d0c5e0a2202ac05501f20412028c00701d63cd4724807f1a4a05247d8819f01f230b42fb871300a23ea402a810584ae123c62d8d3c80a3001c0758f3503363c4c724807f1a4a05247d885e71f6617dc2e680511f5a159c0d54051985a03ac79a8007033e1c4c03f8d2501ce39240cd8f13021205fc0328fab00c2120414681a31f2e34f45e4805080ff15a40034065800e15a47248d2502923ec4001841f0d2a3ed2022c0651d65001e0038eb3008a3ec409e8e4880a30d547d34045808a3ea40ae800780a203ac79a81c3232204c472481051a4a05240038fb100fe15642f38fb302260bfc07f411386aa400a03fc1c300fe4642082c0eb1e6a070c098801b0289001e00380eb1e6a392402881c3232201147d481491f6210ac7da86630c9a2d8c03fc3550225001e0758f351c92376c5e18f130312070c0988105008a3ea40038413082e01fc7d84007830e2dec7d980071f5901fe0a48d2480a303e40228fa900a2349403f8fb5000610ac07d407f81f201147d480511e39011607c804507ce100403f8d24808b0114027cd251c9203ac79a813b1d66070c8789190808b376c0a2804f1ec639240a38fb50c3608742378045073606047d587b108420e7c2778fb0830311bc07080eb1e6a1d1c3ea8b95096e05fc0c485cd045e3c4a0a3c0f900fe10dc2118fb109063eaa075c0eb0429051607c9094802b07546458f631f2e012c30d81f1002903ae5e181451a4a03e472481471f622e8c7268fa91e2639240c091e91f6608741f384331f5e03ac2ea820d0ad2376a10ec0f900fd085675981391c9108362378fdd172905767598e4d00c903ee1068fb081f303ec7cd80fd01f2057207dc0fb0d323eba106c1491c9103fe38c8fa681f703ec07f815d9a4a3cd40a2c1451c9104d647c90c9026a01ac0ae820d1dce000a09ac135062a000c377815c841b2d5c2c68b24840f43240354203862a1bbc001408389b2114c04142018cde000a0b2c3af0005046e0ec816481e7166c001803501e60b1408d41f38da60cf40f941f98b621614417831f0fe2075c7f241038a5a040a0a9c343061e054a0c5c6d70315059629c816483eb086c02f41e39a963e9c120901683a336ac16f8dda8287153c00141418282050c68741b3859e000a0d8c3b310a906ae0d5871d0bad06ae230871683470a5410640f786b6380407b8409028e333a07bce01179a32ca03bc07701ed0666100801f10da326c124823f0272334a0c8c5490405042e358810a825f19cc17d812e831719a43794179830605e462641858cde3c5a0c1c68b0c1e085431c41798d76087422a4171928a14ac3498e6282d31bec2ce82f082cb30648728cbc814707e405141278e3e049c1b1415385da1b6c2b24135965216345ad405b983a016c1c58443080d04a65d290e500b1049e14d81138db2378204ccbc30131042e35d86bf060903ce5e181d10b3603ca081c4db06e903be22e80ee81e7137c04c408d811a023c70c40ef85c20b5c07940a3a2661222038c25d059901ae32e80030032040c01c80a3043201c439085a500d6147c3768127098a425455b8295051e00c2035c019020600e4051807101620c34373881f103a1f6c86c806a8163079c2d287210df60a54732406b816201ac51d8af30a7a2be2058ca45162214f458c4071820600e405182190426083c00c807119d616a4183800080e31b7c17581030072083c373881f0fb6185442382771c5a1a9403888f516222c842da837a80e301ac03840a3820600e400c861501de1694051868f0891028e2d281e70eda1c8455b80b100a6028a077c0c90dbe040c00c831301de147c0858c150251042e00c83130dbe185471a89f103c61b2c19988f9177103be00c83130dbe040c30a8e35019200e41078e2d0dce1a7c40f88070c460e2c07780dd025103be373881f00320c4c30a8e3511f209c45dc80ef064a0c9c4f241038dbe006408181250006044c17581250006044c085412581561c8483981e70edd044e2d58ceb1181042e34685ab00061554085842f16de1c4c629835f06ba34a487a8f7082171a342d58c95206e06ac38941038c2a00642d5845f00060f9c36f81030b9a1c840f3830d097e10fc741891111ee1b2c2d786e1103e209440e88070efe43640858fd10676017415788d9042238b4127824b0c0e182401f88750e2e1f548af91a10f620f4411283990a2e3154545410b82060064390843f0215040e00c80030206147c4518107875a23ca081c6151d06006418986df239a207c40385ab0006040c1d6892d063604d408981ed05ba02bc26986bb014e0994083811d8ca6107c325410b939e26f40c189f8820f054c11a837b1681040e30a8e8300320c4c8e6881f01de041c0858325153a) (ReplayFast.packedGroup 6 0x5e62cf868d0156114c1d084988253047c09441738da20cf486f404f8b66013a09bc88b0459048e4a58137120e17e208acded024502161bc8ca4807f1b3428e4021800600161878004802302143d540058c1619ac00890f90c660014010803f022a0f6c0b982f905a905ce386828306c6485407e8b9e822b19ac3e1403f8cd6182c00880050c661c245d980210db60b2c32783d909b100461d2800500420edc16482d4800b00fc3358ee70c161b6c32587c3002208ac002841908221bdc6a190f90546189428a88ef14190016335903307b23b9c6f681150826105c00241158cd640b4773860b0c664084386846103162c22002c60b0cd6192c63686f708820edc494800509ee0454113403f8c16017c3358ee707ce185436d864b0f8622ac1ed83d902e635648198069206e104c8108457007e1c148164173883201a481b41038b6a1b442c281031e3e311a0b8c8f10611040657681250201013618a8203009905b61c083870ca5025e5c489b10ced016e5f681e70e42000c04b84c5097a174c30f8364801f24a41d9800f043e085c00087111ece2d8a027c04f00b61fec5eb416b8362000a0b4c35d035102263458f2719e502160b480851c6e1b2c0b44085a19205a4035891502d207d40b4806b103e1e2c48a88770d0205a402f820f010a022413e4143828602720b4c9270406247200fc01f04a614620aed0c9003105461a2823c81b70d2406d414196ae13444d5412d84860504096407180e20c4a0a5d1c706cd05264fd806b13ed051e20d83f6825b339c0a58ea482170bf4352810a82230a7c0888296824f0e4c69a810a820f08cc466836081170c0c01c40698a7601a428f80030116041c1d98c4109c6138402f853311f61362045c08b0cc6144400180690a7614cc33191cd103e201c47d870100d6147c33190c1024e04b44ca8213066e27e2083c5331679022e29d81bd0116051c2c4853315e5022e04581070a7606dc00141478a662cc2083c533020e26542c58b30820f14cc28f8c15132a1654588408b811633b428f8c150269022e09a851f182a151c09a85450a3e14cc5958589020e022a0a2c3770b6a16cc598401f835215a400f413d84360b4a09bc9bb00d626fa074c3350b6a03a409b852d04a104de0ec85cd026e03a422f8c8d095e05fc0e38c0c826f03a422f84af0b9a16d42c88c8f098e0f9c0ec8c110bba04dc3fd849f093a473c6418c8921460dbc2268f1081eb1b142e340e9866a164409e814501d20cd407a820316c105160748b5d066a164409ec131028d03a60748003027a051477382c3066a164459386c7030a05a4531874b046d0516001813d01d23b9c5a98321030a298a09ec0e900063b9c19a80f516c503a609e8149066a16440bf85b5000605143e58841108a04c43fb80e8828b16442da852d03b212545818671146d04f600181490b6a04f41618ae9030a321451c413d829205140a8813d23710546161833d030a28c20a4c33501ea2c220a2c3350b2214840a281478ff601620a2c7db0aea3d5c33d864081eb16442da80f502e104f642287f700b104ee296857080ff05bc03f41318d8a20b2096c5a111be1422093c92d0fe623cc168812c81270c3c04940fb9dce03ea08dc11f0235044e1d981788217164c18040358b5200d2084c587177503266db80c8820b1c840f440f58a560ce2063c0c701e903fe35f816c81f742e4137409b8cfe026a07cc091106d03ae13a816b1cfd039e257826c809f1f6c8e7804e81cb0ee42d38000810f039c54f8087040e2a62043c08701ce2a7c33191cd104a1dfc15f830f01ca272402f820f0562093c8e8803d04462a6c0858c5e810f039c54f805f00062a6c5438ee714ee19ac50c821f01ca272436182b520ca04ac410808712ba06c40d085550cc63be2043c337010d039e1018a9a81cb000c0fa8a9f0cde008a067c3d51f9902661d980dc810f165c343875a805f00bc0b9407f819e0cc2032c66705b901562bc910080a3096c1a2832e809f135c0fb404d8462001a024c20103b9011e62e91090cce15ea022c41516a1006e3408a04800b1a8c00240159652047c4d740099a2601ac3234007809e001c7d78785000e3ebc0758f35001217ac7d98fb1220e3ea410e8435083a3ed47d587950f6e1ebc1298e49008e3d8a004ce491f62001c7d791071f5203ac79a80f9027a13bc75981c3213223cc00a85ab0b3e067478980091f5a18dc39740098012376c2348ae30ace17047d9401581d63cd47d8813d1d6642640048bc3034d00260038faf01d63cd4616801b033e3924022801508be029c23c848b090e3eb47d4836d001234946f290a107ce10747d881ed1f5601243d687b5185211ec1e74009800e3ebc00a84791f5a122c22f804501d63cd400d819b1e263924084819f02fe30b409d8eb301ce02641af8fb31f36159c0728008802b01140038faf098e03ac79a801b033e392400a8d2502763acc02280991f6601341aa80fe809b001c7d78e49002a34940a48fb10862345200ac0eb1e6a006c0cd8f13010e392408480071f5e3794026910707ce10cc21a841d1f523ec47da8fab09de01841b580150d2e3e6a022c0eb1e6a39240038faf0bea3ec40a480508037001c7d780eb1e6a03e42b48d25003607ac2fa80fa803715a40228d24800f001c00d80518ad2349200dc01b00a2)))) (q (q (ReplayFast.packedGroup 6 0xac4504402d8cc6473440e9067005a0abc018831300b61a4402e4031840e2a82016c02d040e0c34018402d840e00b4018c313154100b674180690d96198c103846b164a12a4864891114be0e3c59e402b843e017a014c1cf132900760158709003a0a7c2b4802b0e12007414c91dd00850076384802b056e1bf4014902b005a00746d64029805600340558569050a1e94225856901761e1c3b5802922321d7c09c876880531dac5b981f10df6006437e87291012159c153802908b6219453a8319142e0da403085d50096056c043402d8e161c2437e902b0afe0692015c02b0e16094c2b481a8805702e4015806d005a1c2c1ac9184805b1bec3dc802d1b820ab2016c70b0df61bf40558d291a9e02ba015c351069e00aa006c003001a1a2c04d802d1016017c5b1402d843600360068569156d0036053805d0062074c2d2800303ce0094037812517da00b401c800d0bca125c1558076805b029c01687210b4a0582006c031011216f4001809b0b4a079c053805d004a00340b3872111ee19542d78125108e0cec5b08101018a2ca460988410e362d0a044c0030136079c01880a700ba003404f86ed0ce6074c0928bed0b96036c06b856b055602c408880a50bd207ec08e400d814e017401881d30006079c5f6800d0112027c06080c7019d022601885a50006029c0f3809b00ba009403780b70cc60222006c0a700ba00c42d281e7004a01bc00685e501ed0036001809b014e079c006803100ba0bec06381d317da027c067c5cb01ae0aac0588650801b029c02e803103a6169400181e7004a01bc5f680b70dda027c06080c701ae0aac3268b710019031e02e81e7004a1c8406a83db0c9a450c0a581368183000c01880a7013600b4012805d024a1c840c880c1094e10ec187814d0dba0b0418540c1814e017401881d30b96000c04d8125016200e45b140b78bca04b2018c5a50006029c0f3805d004a01bc12f803105560662018c003014e2fb402e89110b4a072c24b402d80620092015c76b005600b2053c0030136049405386ad0d6a04bc05b80bb1222097c20c864881771bec255817c816f079c13c863c814f16945de8293156d022632a838b0112196c5b0408d818a2d82035c52d0205019600080028067137c3908599000624e407185490bf600cc21681e1020900ce01980c1018d015e00181790101008e532833d154900261d986631866374c2c48018800300042a6809c80034324087805700d6000405b80dd00320eb42d386cb00ca210c110800921c6207c40e91cf20ce023434680a71f6e12a4248844320b2008c52540a7810e1f2c52b408d8d96210c871881d21b2208440f82210d86006446a81230ffe008c7e681b480cb377c3bc8217043e039202bc10f000202dc06e801921920eb42d389a9001e344c05d837d0a5a0df4032867b0d1a015c08f86c516c1019626d80650886124425485d902761fec53089510d522882032c0cf053a07644a84001917e06c42d383ad0a0e138c26985090a3e4324032817f016e037400c85c10012023405780a70156000449681ff01d6206405d80ff149e298451089bf0d8a0ccc0fc40ff903203fc59f8a8d13f61b1419981f281ff161409587251a7e1dc409d8e131d8222c425a8ee08177021c52e80bb167503ae0358bdf103e207441391cf21b21fdc0758b350a7a295a075c58520de3b1c2ed40b781ba03ac07f83ad016e169c3d08d6b01560c4a07fc8bf01d7043c06e90c901fe1a24098806b01d504c607f868d0d1219ec06e8019219226a46898b610d8a032c08f851f03d9047e3ad87ff0fce1fec5ad90f712a214f44cb40ff8b4e047c06e83ad1fa6141c4008c07048e07fc07f411f801e432403580dd04ce03ae3238663028101663fd8059135d03761d680dc80473154544401980060064011809b8a9e0272011c01906220c541018b4114a6006438f85c1025608d401140498cb6049a00ccb55040e2d3c0248b550cc64734410811f00321b0c783809b13fe0ccc3ad8b5300060c347738e9f1631026e5aa8663239a209439d811f13fe2d2404d800316a63b9c57c4049969e047c00c804906262a52024cb55023e00640248a9500be0b04049800316a6087c10b862d12ee3d54075411f83ea2d52024c44519b5008e3d98eda8033006410180230032000c024809d0a3e15342a7813502621fec4ce8b47046a43da011c0190046080c5a6410b823e042a00cc01916a9008e09e83df027a086c00c802300060b3c286866f16c5008e001815d0046054a0aec67f15f1054e09e821b00322c6c33781dc804704f400c8049004619bc4d08229166504f600c8003027a242450089a1001e0ac458d86c716c63b9c17b8afb0ac2083c1058254827b000c33783f080330064024813d1e0e218209ec13d040e054c0018ee716a5054e09e8221084a043c001413d91d604f40248860827b006402486ff0d963bb434089e0803343240fa8019169d009e0138989021e06b2024c13d00922d3a09ec13d02ba2d5209ec13d02a600620aecc3d027b04f419a815d152e080c549415d827a0cd4024815d152104f6024899b027a05744d0413d84062672024c13d030207d410d8185066a01244d0418580922a5a0c0c181126a0cd44e3418186660cdc4ad413d933e04f419b89fe827b0b040fa813d062a2d52027c539009d) (ReplayFast.packedGroup 6 0x3c59480271e0a0092010d0c90042002400f8aa514ca0af400289af000628341998b4302e61e4c3cd87db236622ec0ac8b290e720062002c023000a009e00480031dce2d8a002c0090006008c0078b290d8e00145ad8a0d003e2a941998dd9161203341284023800a00860048a0d16c20844362881916b6000c00f8aa506660ac432d80e716120004594813501e21a7c0668020800b008c004830d16521c8475b8005122216bc5a186d10042164c2c38b090f9a0062002c0091d6e0c3459486c70006283400f8aa5097e2c24163859302aa01d45b1800514c9008e004830d000628345b088190422008c25484bf0cb60ac40468810804700241868b29003e244437685af0a3e2d0c26a90c900122994011812b0ee1008600486c7141a007c5528333107a4324011401f8012007c5ad872100422d8401387bb0b4a055c02d81da804f00244d78a0d00422d8410886c50006007c5ad8929004e00cc000824703de2c22013c0090042032c40c8b29135e00961148b4280430024001801f16b61bf4506800f00822ca458486c7004226bc7f181328043002400f8b5b0006003c594809314ca1c843dd85a500b6244447b8b43025616bc26a877d0ee211fc00c401f8012173418980cb135e08245a1801f16520024001800f16c220640ec852d0d8a37ea00fc009168617341898129135d006e00489af002f2d6c005c0e916850026864802d03ea00b4005816b005a002c00180010d96002400b809901de198c747896d0489005e00b802d0016017c36f801b005e379c73786dd05820dca00dc02d0016000c02f83b30012198c015821701920b0422a82d50a0e058c3878151028a2f140fe4017805a002c001800100be0ecc00486631d4619ac7478069002e02d404c80ef028a03ec2e08dd3208e37fc82984690076134442c81c0802f00b40b5800b805a07d4016800b2192002433186cb0dc6207c3ed800300be01a410b80c9002e006c1898341003e0e2c27b86eb005e006200fc05f06263b9c05a821700d219ac33186df05820c4c61d855502c604548228dfd1d12402c8288469032e0ac4497401b802e00b486480c90016002436f86cb0006017c10b80691dce19ac33186e3103e1f6c4b6801b11c21c444448555003d006e1c584f70ad6155400c85c120ae1bac5854017805a002c004800300d23b9c09a81e48017432400481350cc6002c010874b01b20722005c02d03ea2c9c004802d0cc61b0c18991cd103e002c00b8701135a282c6708b58802f0c4c09a86c30ffe006c6e586fd0006017c0158f85075e00645ed802f0105002e189805f041e1b0c4d68b070266282a004c02d00be0084014802717f218b43188629002e010c37d86cb0012198c001802b004a3a3c12280b5042e1b7c0348039063a0c3c16884e70dba002c407896c8017002c0c781971ba237f412983590bea00f40ca400b80163a240c98e3d04a60d642fa886d007b01ec21d40399be6065c7364029805a300c001402780321b2c0168017004200243318003005600947478245239a009c19b896d058200a2013c0190d9600b400b80210012198c001802b004a3a3c122893d1a1a0d02012c7210d12168c3e683af04fe12fc0568e4b0c0202fc051400980be083c00187210cc64734412877f00121a245b487cd007a3f8401340098dfe1c0c02f82170056000c2fe88dd0a9201a46f38dbb00122162010c1f50059005e01681f5005a00e402f8663239a209439d8e8f002e0ac434e84a9122216bc7e8833b00ba014c55b4017800600e40168e8f00be083c33191cd103a419c01082af004a017419d9143002e43cc2d78a0b19562442010c663239a207486c88250e761dfc125869d0446282c254866b122201a401089f90c9a16bc4de812b079a00fa01cc003005a00e400c80650eee3b9c25f84430242198c8e6881f239e04245934043805a00e402f8bf90c5a18c405a8e8f127a166433191cd104a1cec158869d12fe26b42548021008e26540af894e80732ffc016c00300a2012c021802d000200e4330806100ae0b6a030c2070cc6000471a80a90c89015e33180690086012c000802d00720ca402b85af221a07340bb85f11cde1b2431086e1178e207419d874080af010c016804b000200e419480570f1e05dc3df817a80af023c021802d0096000401c8661065238d402882070cc6116c22b80d302ea00cc738864480a3012c021802d040e1b7c46a809100060004864803901161efc0bb803301c6235c3108bc7067638740a483371325012e864802d040e2c94331820700d222dc370881f0fb6012c4d54043805a198c8e6881f0086081c4d58b250fb6012e10382728087010c00185a1040e245c2a48001007222cc10988dc8087081c33191cd104e1fdc5ab8003000201a459e80ed160900c60b780511ffe037c03886bf0d661af41168beb00f205b47f5810d1f7d00762cf801d0156329c0b48056805b198c8e6881d21b200b40068207006243245508b5714be0b040348b3d0a7a38748008018806300b4006820716ae432433191cd103a419c1038a5f0fa62cf2016c207005a010c018804b062e198c8e6881d20ce1b2c74182070f9611ac5ab80a10b9e1912025c2072192297a021c207005a3a0c33180432192012c19e8a5e8097473440e9067002e43cc28f85af031a2442021c2070063)) (q (ReplayFast.packedGroup 5 0x1c7c19d836100da0034001809d0a9a005c00280150e260d8c26480fd05720a4416c40058002000c04e871f06760d8c00b800d0992080c48f836101fa0b5416c86b3058a1fb447f8005057210ac0a787f4801b00340128008801b000438f833b06c20d8c07e80170046035407c801d03be003416a86bf058a0152006c0170046007400680258002005c011801d0e3e0cec86487b30406041c00c807d14c5008e000871f06760d8c0ef8203123e000c1b080fd01ae008c1eb80810571008e000871f06760d8c1b080fd05720004101891f0006027404082d50d66053c21588fe80430274000401f8542007606890e88037002438940198b722d0200bc143000100562ae85ac801f15ec00c400d8afa0062005c581003100262cf8018800b01140a340018012000400b8b2880030024002800b16b6005400689af00060004552800f003224a40898b4301ea2d8200bc009000a00540008aa5001e006400689af0d8e171c5a1400b801200344d7800100162a92006d0c9001200140068b5b00022a945328725168500560048015141e327200ac00920f50006004800121922992000c009001e006400b8b2909ae00545ad85851a260b0400d8000802f002400a8b5b180e000c0078019000a2d0c00b806b135e075c0dd803480030024603801516b6001410d8b6100061bf400e80011611007600487d9022e2d0a00ac009000a301c10d8b610426086410780030dfa003c00c8929001a1e0483d88dd16122ca426b865b002a049a00dc7eb20ce3464875401780122d6c007801903b201ac5a140018012003c00c80050f0200045ad81351652013c08d89ae801f005c603800e802f002400f820f003a006c5b08017001e24a400180330cb600048648b5b04122d0c0668b0914ca12bc02c80c30275007e004801f001e1bec002800300422c242ce811921150086004801700362d84107802116522d0c26a80488043002400e8014803f003c17a8004803b003c00282f50012003c0028929003a01fc682825d09c900760048005001e05bc05e859f12d600346648929094a174c0188b62803700140d9800916c5005e004800f000a41ec64e816500e5003e0048aa5002e26bc19a800f040a2ca436386fb000a00743cf882f0fae1f8400d87210f0216645848f5f16c2196c085401d8012000c0028c9d059e2d8a00bc009000a24a400e8009000a0034584856b001e04d459489291bb2000c00b801f1eae2d0a00fc00916b61f6c3fd80cd15b9005e004838b07262d8410d82cf0306373c04b400f800a003c00680f2801f002455289af002e1ce400140058012283400f8aa50666000c00289af0042) (q (ReplayFast.packedGroup 4 0x1c7c46d80b9187646dc059834d038a09a42bb826b00ce0a44147842b0862107c0318007001a0024095801b1dae004c2ea89a4800f3b6c09f8d56800b000400780071682000c00280170e3e02741b1851f0a9a075c09a8c48801f00040038b41000a005c52c871f0f6615b2003c0010006002c002866d02e2003c003400b8002005c002800b1972080c001809d0a9a0a9413481d70e3e0f9468a8431026a147c3d98b41189208e452c400fa02e088c11d823f03c63e0c0ea8fe68017000400280d123223b3c38f836307ca0982004c00104060062002c001002e080c38f833b06c6075c864800508860d8407e801f0012002c5a0829d14b1002e00080170e3e0cec1b1836101fa001400f800921921ecc1018107003201f2004c0010406001486a871f0006027486487b3020e0cec1b1800b02fe002416a86bf0d66003c47f819b086e10ac218884f002a01f40df8010802b000410190c914c5004600082030e3e43243d9810706760744026803705be038476880110e862e52005c0010e3e0cec1b0836301fa005c26482b905b2000400b871f06760d8c1b08c311982025463d80010e3e0cec101826b21921ecc083804d0e32002a006cb410b6a2962005c07d010a3f62002c0010e3e0cec1b08363002e00340e38cc1000a234c00540058002) (ReplayFast.packedGroup 0 0x1062a432416c80010406000400580050006005c0108b411066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33243 : (runProg 6 (evenMask 217) (s33243,get4 s33243 0) p33243).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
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
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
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
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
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
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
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
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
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
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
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
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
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
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h20 h28 h55 h56 h63 h64 h74 h76 h84 h90 h94 h96 h107 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33243 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,Z7716,(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z5290,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1831,(R Z6309 u28 28),Z1831,Z1831⟩,⟨Z2504,(R Z7037 u74 74),Z2504,Z2504⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4328,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1102,Z5544,Z1102,Z1102⟩,⟨Z1960,Z6636,Z1960,Z1960⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7161 u74 74),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4628,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1387,(R (R Z5734 u53 53) u117 117),Z1387,Z1387⟩,⟨(R Z2183 u122 122),(R Z6783 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 Z3192 62),(R Z7297 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z653,Z5010,Z653,Z653⟩,⟨(R u65 Z1698 65),Z5984,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2347,Z6876,Z2347,Z2347⟩,⟨Z3519,Z7520,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3860,(R Z7746 u28 28),(R u65 Z24 65)⟩,⟨(R Z913 u84 84),Z5429,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1853,Z6376,Z1853,Z1853⟩,⟨Z2584,(R Z7062 u74 74),Z2584,Z2584⟩⟩,⟨⟨Z288,(R Z4386 u107 107),Z288,Z288⟩,⟨(R u71 Z1158 71),(R (R Z5573 u53 53) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),Z6720,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2940 57),Z7198,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z465 u26 26),(R Z4702 u51 51),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R Z1470 u61 61),(R (R Z5770 u53 53) u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2243,Z6806,Z2243,Z2243⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z7356 u28 28),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z5034,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1739,Z6048,Z1739,Z1739⟩,⟨(R u126 Z2386 126),(R Z6896 u74 74),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3603,Z7584,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,Z7808,(R u1 Z40 1)⟩,⟨(R u20 Z980 20),Z5467,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1870,Z6460,Z1870,Z1870⟩,⟨Z2648,(R Z7084 u74 74),Z2648,Z2648⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4498 u53 53) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5673 u107 107),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2069,(R Z6741 u74 74),Z2069,Z2069⟩,⟨(R (R u121 Z2964 121) u122 122),Z7235,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u12 Z553 12),Z4952,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1574 u23 23) u32 32),(R (R (R (R Z5807 u51 51) u53 53) u107 107) u117 117),(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨Z2259,Z6833,Z2259,Z2259⟩,⟨Z3341,Z7442,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z733 71),Z5224,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1759,(R Z6144 u74 74),Z1759,Z1759⟩,⟨(R (R Z2448 u107 107) u127 127),Z6923,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3653,Z7616,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4096,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,Z5497,Z1070,Z1070⟩,⟨Z1925,(R Z6544 u28 28),Z1925,Z1925⟩,⟨(R u56 Z2683 56),(R (R Z7128 u28 28) u74 74),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 Z338 7),Z4568,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1361,(R Z5708 u107 107),Z1361,Z1361⟩,⟨(R u121 Z2117 121),Z6759,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3092 u64 64),Z7259,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z621,(R Z4974 u51 51),Z621,Z621⟩,⟨(R u96 (R Z1654 u94 94) 96),(R (R Z5858 u53 53) u117 117),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2299,Z6854,Z2299,Z2299⟩,⟨Z3427,Z7490,Z3427,Z3427⟩⟩,⟨⟨(R u96 Z794 96),Z5260,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R Z1815 u107 107),Z6217,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2481,Z6976,Z2481,Z2481⟩,⟨Z3713,Z7673,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3778,Z7727,(R u1 Z11 1)⟩,⟨(R u65 Z853 65),(R (R Z5299 u53 53) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1836,Z6324,Z1836,Z1836⟩,⟨(R u57 Z2516 57),(R Z7042 u74 74),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4340,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R Z5553 u107 107),Z1108,Z1108⟩,⟨Z1965,Z6661,Z1965,Z1965⟩,⟨(R u126 Z2815 126),(R Z7168 u74 74),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4644,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1391,(R (R Z5748 u53 53) u117 117),Z1391,Z1391⟩,⟨(R (R Z2188 u74 74) u122 122),Z6788,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u126 Z3197 126),Z7305,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z657,Z5015,Z657,Z657⟩,⟨Z1706,Z5996,Z1706,Z1706⟩,⟨(R u62 Z2356 62),(R Z6884 u74 74),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3525,(R Z7528 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,(R Z7754 u28 28),(R u65 Z28 65)⟩,⟨Z958,Z5446,Z958,Z958⟩,⟨Z1857,Z6404,Z1857,Z1857⟩,⟨Z2593,(R Z7066 u74 74),Z2593,Z2593⟩⟩,⟨⟨Z292,(R Z4402 u51 51),Z292,Z292⟩,⟨(R u71 Z1169 71),Z5655,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,Z6725,Z2030,Z2030⟩,⟨(R u57 Z2947 57),Z7209,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4716 u53 53) u117 117),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1487,(R (R Z5784 u53 53) u117 117),Z1487,Z1487⟩,⟨Z2247,Z6812,Z2247,Z2247⟩,⟨Z3320,Z7364,Z3320,Z3320⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z5040,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1744,Z6068,Z1744,Z1744⟩,⟨(R u126 Z2393 126),Z6901,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3613,(R Z7589 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4062,Z7823,(R u1 Z44 1)⟩,⟨(R u20 Z989 20),(R Z5474 u107 107),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R Z1894 u39 39) u53 53),Z6476,(R (R Z1894 u39 39) u53 53),(R (R Z1894 u39 39) u53 53)⟩,⟨(R Z2660 u119 119),(R (R Z7097 u28 28) u74 74),(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4518 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),Z5680,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2078,(R Z6745 u74 74),Z2078,Z2078⟩,⟨Z3018,Z7244,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z561 12),Z4958,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u96 Z1584 96),(R (R Z5819 u53 53) u117 117),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2279,Z6837,Z2279,Z2279⟩,⟨Z3376,(R Z7448 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z742 71),Z5228,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1763,Z6176,Z1763,Z1763⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6936 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3666,Z7628,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4108 u53 53) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1075 u117 117),Z5524,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1931,(R Z6556 u28 28),Z1931,Z1931⟩,⟨Z2694,(R (R Z7133 u28 28) u74 74),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4576 u53 53) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1365 u28 28),(R Z5712 u51 51),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2131 u107 107),Z6764,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3105,Z7268,Z3105,Z3105⟩⟩,⟨⟨Z628,(R Z4993 u107 107),Z628,Z628⟩,⟨Z1659,Z5898,Z1659,Z1659⟩,⟨Z2313,Z6859,Z2313,Z2313⟩,⟨Z3443,Z7496,Z3443,Z3443⟩⟩,⟨⟨(R u96 Z804 96),Z5269,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1819,Z6240,Z1819,Z1819⟩,⟨Z2488,Z6988,Z2488,Z2488⟩,⟨Z3722,(R Z7690 u28 28),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3828,(R Z7736 u28 28),(R u1 Z16 1)⟩,⟨(R u20 Z877 20),Z5420,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1845,Z6337,Z1845,Z1845⟩,⟨(R u121 Z2547 121),(R Z7049 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4354 u53 53) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1115,Z5560,Z1115,Z1115⟩,⟨Z1971,Z6680,Z1971,Z1971⟩,⟨(R u56 (R u55 Z2879 55) 56),Z7182,(R u56 (R u55 Z2879 55) 56),(R u56 (R u55 Z2879 55) 56)⟩⟩,⟨⟨(R u65 Z424 65),Z4666,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1424 90),(R (R (R Z5757 u53 53) u107 107) u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2204,Z6793,Z2204,Z2204⟩,⟨(R u126 Z3207 126),Z7320,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z665,(R Z5022 u107 107),Z665,Z665⟩,⟨Z1726,Z6012,Z1726,Z1726⟩,⟨(R u62 Z2364 62),(R Z6888 u74 74),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3572,Z7562,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R Z7760 u28 28),(R u65 Z32 65)⟩,⟨(R Z967 u84 84),Z5454,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1861,Z6420,Z1861,Z1861⟩,⟨Z2605,(R (R Z7072 u28 28) u74 74),Z2605,Z2605⟩⟩,⟨⟨Z296,Z4413,Z296,Z296⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5661,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u56 Z2047 56),(R Z6732 u74 74),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2956 121),Z7216,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4927,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1498 u94 94),(R (R (R Z5792 u53 53) u107 107) u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u12 Z2251 12),Z6816,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3325,Z7409,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z713 7),Z5208,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1751,Z6092,Z1751,Z1751⟩,⟨Z2402,Z6912,Z2402,Z2402⟩,⟨Z3635,(R Z7593 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4074,Z7838,(R u65 Z65 65)⟩,⟨Z1023,Z5482,Z1023,Z1023⟩,⟨Z1899,Z6504,Z1899,Z1899⟩,⟨(R Z2664 u119 119),(R Z7103 u74 74),(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4539 u53 53) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1316 90),(R (R Z5689 u53 53) u117 117),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2082 u120 120),Z6750,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7249 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4964,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R u96 Z1638 96),Z5826,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2289 u107 107),(R Z6842 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3384,Z7455,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z749 71),Z5233,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1788 u39 39) u51 51),Z6192,(R (R Z1788 u39 39) u51 51),(R (R Z1788 u39 39) u51 51)⟩,⟨Z2459,Z6944,Z2459,Z2459⟩,⟨Z3689,Z7641,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4215,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1080,Z5532,Z1080,Z1080⟩,⟨Z1942,Z6576,Z1942,Z1942⟩,⟨(R Z2713 u120 120),(R Z7145 u74 74),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4594 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1372,(R Z5719 u107 107),Z1372,Z1372⟩,⟨Z2154,Z6771,Z2154,Z2154⟩,⟨(R Z3118 u122 122),Z7278,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z641,Z5000,Z641,Z641⟩,⟨(R u1 Z1674 1),(R Z5957 u74 74),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2321 u61 61),Z6864,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3469,Z7501,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z817 1),Z5275,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1823,Z6252,Z1823,Z1823⟩,⟨Z2495,(R Z6998 u28 28),Z2495,Z2495⟩,⟨Z3739,(R Z7695 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R Z7741 u28 28),(R u65 Z20 65)⟩,⟨(R u90 Z907 90),Z5424,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1849,Z6360,Z1849,Z1849⟩,⟨Z2570,(R Z7055 u74 74),Z2570,Z2570⟩⟩,⟨⟨Z268,Z4378,Z268,Z268⟩,⟨(R Z1124 u94 94),Z5566,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1975,Z6714,Z1975,Z1975⟩,⟨(R u56 (R u55 Z2888 55) 56),Z7194,(R u56 (R u55 Z2888 55) 56),(R u56 (R u55 Z2888 55) 56)⟩⟩,⟨⟨(R u65 Z431 65),Z4686,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1455,(R (R Z5764 u53 53) u117 117),Z1455,Z1455⟩,⟨Z2212,Z6801,Z2212,Z2212⟩,⟨(R u63 (R u55 Z3231 55) 63),(R Z7333 u28 28),(R u63 (R u55 Z3231 55) 63),(R u63 (R u55 Z3231 55) 63)⟩⟩,⟨⟨Z670,Z5029,Z670,Z670⟩,⟨Z1734,(R Z6032 u74 74),Z1734,Z1734⟩,⟨(R u126 Z2377 126),(R Z6892 u74 74),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3589,Z7572,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,Z7787,(R u1 Z36 1)⟩,⟨(R u20 Z973 20),(R Z5459 u51 51),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1865,Z6440,Z1865,Z1865⟩,⟨(R Z2611 u122 122),(R Z7078 u74 74),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u23 23) u39 39),(R Z4478 u107 107),(R (R (R u7 Z317 7) u23 23) u39 39),(R (R (R u7 Z317 7) u23 23) u39 39)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5666,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2057,(R Z6737 u74 74),Z2057,Z2057⟩,⟨(R u121 Z2960 121),Z7223,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u12 Z547 12),Z4931,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1521 u26 26) u32 32),(R (R (R Z5798 u53 53) u107 107) u117 117),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R u12 Z2255 12),Z6825,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3333,Z7421,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z720 7),Z5215,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1755,(R Z6120 u74 74),Z1755,Z1755⟩,⟨(R u63 Z2413 63),Z6919,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3645,Z7603,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,Z4080,Z88,Z88⟩,⟨(R (R Z1049 u23 23) u53 53),(R Z5489 u51 51),(R (R Z1049 u23 23) u53 53),(R (R Z1049 u23 23) u53 53)⟩,⟨(R Z1921 u117 117),Z6520,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u56 Z2678 56),(R Z7122 u74 74),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨Z334,(R Z4556 u107 107),Z334,Z334⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5696,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R u57 Z2091 57),Z6755,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3048 121),(R Z7253 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z609,(R Z4970 u107 107),Z609,Z609⟩,⟨(R u96 Z1649 96),(R (R (R Z5843 u51 51) u53 53) u117 117),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6846 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3390,Z7479,Z3390,Z3390⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5254 u53 53) u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1794,Z6204,Z1794,Z1794⟩,⟨(R Z2475 u64 64),Z6960,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3707,(R Z7649 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4240 u53 53) u117 117),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1088,Z5536,Z1088,Z1088⟩,⟨Z1954,Z6592,Z1954,Z1954⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7153 u74 74),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4606 u53 53) u107 107) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1378,(R (R Z5728 u53 53) u117 117),Z1378,Z1378⟩,⟨Z2161,Z6776,Z2161,Z2161⟩,⟨(R Z3123 u122 122),Z7288,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z649,Z5005,Z649,Z649⟩,⟨(R u65 Z1689 65),Z5968,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2342,Z6869,Z2342,Z2342⟩,⟨Z3501,Z7513,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5281 u53 53) u107 107) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1827,Z6296,Z1827,Z1827⟩,⟨Z2500,Z7023,Z2500,Z2500⟩,⟨Z3758,Z7706,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,Z7718,(R u1 Z5 1)⟩,⟨(R u65 Z847 65),Z5292,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1833,(R Z6312 u28 28),Z1833,Z1833⟩,⟨Z2505,(R Z7038 u74 74),Z2505,Z2505⟩⟩,⟨⟨Z194,Z4330,Z194,Z194⟩,⟨Z1103,Z5545,Z1103,Z1103⟩,⟨Z1961,Z6641,Z1961,Z1961⟩,⟨(R u62 Z2789 62),(R Z7163 u74 74),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z386,(R (R Z4633 u53 53) u117 117),Z386,Z386⟩,⟨Z1388,(R Z5738 u51 51),Z1388,Z1388⟩,⟨(R (R Z2185 u74 74) u122 122),Z6785,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u62 Z3193 62),Z7298,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z654,(R Z5012 u107 107),Z654,Z654⟩,⟨(R u65 Z1700 65),Z5988,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2348,Z6878,Z2348,Z2348⟩,⟨Z3521,(R Z7522 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3861,(R Z7749 u28 28),(R u65 Z25 65)⟩,⟨Z917,Z5443,Z917,Z917⟩,⟨Z1854,Z6380,Z1854,Z1854⟩,⟨Z2586,(R Z7063 u74 74),Z2586,Z2586⟩⟩,⟨⟨Z289,Z4392,Z289,Z289⟩,⟨(R u71 Z1161 71),(R (R (R Z5577 u51 51) u53 53) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),(R Z6721 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2941 57),Z7199,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z493,(R Z4704 u51 51),Z493,Z493⟩,⟨(R Z1472 u61 61),Z5772,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2244,Z6807,Z2244,Z2244⟩,⟨Z3317,(R Z7357 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z5036,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1740,Z6052,Z1740,Z1740⟩,⟨(R u126 Z2388 126),(R Z6897 u74 74),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3608,Z7585,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,Z7810,(R u1 Z41 1)⟩,⟨(R u20 Z982 20),(R Z5468 u51 51),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1871,Z6464,Z1871,Z1871⟩,⟨Z2649,(R Z7088 u74 74),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4500 u53 53) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5674 u107 107),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2071,(R Z6742 u74 74),Z2071,Z2071⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7238 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u12 Z555 12),Z4954,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u96 Z1580 96),(R (R (R Z5812 u53 53) u107 107) u117 117),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u12 Z2260 12),Z6834,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3372,(R Z7445 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z736 71),Z5225,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1760,(R Z6149 u74 74),Z1760,Z1760⟩,⟨(R Z2449 u107 107),Z6926,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3656,Z7623,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4102 u51 51),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1072 u117 117),(R (R (R Z5499 u51 51) u53 53) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1926,(R Z6548 u28 28),Z1926,Z1926⟩,⟨(R u56 (R u20 Z2684 20) 56),(R (R Z7130 u28 28) u74 74),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4570 u51 51),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1362 u28 28),Z5709,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2119 121),Z6760,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7265,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z623,(R (R Z4975 u53 53) u117 117),Z623,Z623⟩,⟨(R u96 (R Z1655 u94 94) 96),(R (R (R Z5864 u51 51) u53 53) u117 117),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2304,Z6856,Z2304,Z2304⟩,⟨Z3434,(R Z7491 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u96 Z798 96),Z5261,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R Z1816 u107 107),Z6224,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2482,Z6978,Z2482,Z2482⟩,⟨Z3715,Z7674,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3780,Z7728,(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5303 u51 51) u53 53) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1837,Z6328,Z1837,Z1837⟩,⟨(R u121 Z2535 121),(R (R Z7043 u28 28) u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4342,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1109,(R (R (R Z5555 u53 53) u107 107) u117 117),Z1109,Z1109⟩,⟨Z1966,Z6664,Z1966,Z1966⟩,⟨(R u126 Z2816 126),Z7173,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4654 u51 51),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1392,(R Z5753 u107 107),Z1392,Z1392⟩,⟨Z2194,Z6789,Z2194,Z2194⟩,⟨(R u126 Z3198 126),Z7308,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z661,(R Z5016 u51 51),Z661,Z661⟩,⟨Z1712,Z6000,Z1712,Z1712⟩,⟨(R u62 Z2358 62),(R Z6885 u74 74),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3528,(R Z7529 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R Z7755 u28 28),(R u65 Z29 65)⟩,⟨Z961,Z5448,Z961,Z961⟩,⟨Z1858,Z6408,Z1858,Z1858⟩,⟨Z2598,(R Z7068 u74 74),Z2598,Z2598⟩⟩,⟨⟨Z293,(R (R Z4405 u53 53) u117 117),Z293,Z293⟩,⟨(R u71 Z1172 71),Z5656,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2041,Z6726,Z2041,Z2041⟩,⟨(R (R u57 Z2948 57) u61 61),Z7210,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u12 Z503 12),Z4922,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1495 u94 94),(R Z5789 u107 107),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2248,Z6813,Z2248,Z2248⟩,⟨Z3321,Z7398,Z3321,Z3321⟩⟩,⟨⟨Z705,(R (R Z5043 u53 53) u117 117),Z705,Z705⟩,⟨Z1746,Z6072,Z1746,Z1746⟩,⟨(R u126 Z2394 126),(R Z6907 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3620,(R Z7590 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4064,Z7825,(R u1 Z45 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5475 u107 107),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R (R Z1895 u39 39) u53 53),Z6484,(R (R Z1895 u39 39) u53 53),(R (R Z1895 u39 39) u53 53)⟩,⟨(R Z2661 u119 119),(R Z7100 u74 74),(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R u71 Z327 71),Z4524,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1277 121),Z5681,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2079 u120 120),(R Z6746 u74 74),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7245,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u12 Z564 12),Z4960,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u96 Z1585 96),Z5821,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2280,(R Z6839 u28 28),Z2280,Z2280⟩,⟨Z3378,(R Z7449 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z745 71),Z5229,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1764,Z6180,Z1764,Z1764⟩,⟨(R (R Z2453 u107 107) u127 127),Z6937,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3668,Z7630,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z4114,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨Z1076,Z5526,Z1076,Z1076⟩,⟨Z1933,(R Z6560 u28 28),Z1933,Z1933⟩,⟨Z2695,(R (R Z7134 u28 28) u74 74),Z2695,Z2695⟩⟩,⟨⟨(R u7 Z343 7),Z4582,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1366 u28 28),(R (R Z5713 u53 53) u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2136,Z6767,Z2136,Z2136⟩,⟨Z3107,Z7270,Z3107,Z3107⟩⟩,⟨⟨Z631,Z4994,Z631,Z631⟩,⟨(R u1 Z1663 1),Z5918,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2316 u61 61),Z6860,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3446,Z7497,Z3446,Z3446⟩⟩,⟨⟨(R Z806 u76 76),Z5270,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1820,Z6244,Z1820,Z1820⟩,⟨Z2489,Z6990,Z2489,Z2489⟩,⟨Z3733,(R Z7691 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3829,(R Z7737 u28 28),(R u1 Z17 1)⟩,⟨(R u90 Z895 90),Z5421,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1846,Z6340,Z1846,Z1846⟩,⟨(R u121 Z2548 121),(R Z7050 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4356 u53 53) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,(R Z5561 u51 51),Z1118,Z1118⟩,⟨Z1972,Z6692,Z1972,Z1972⟩,⟨(R u56 (R u55 Z2881 55) 56),Z7183,(R u56 (R u55 Z2881 55) 56),(R u56 (R u55 Z2881 55) 56)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4676 u51 51),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1427 96),(R Z5759 u107 107),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2207,Z6794,Z2207,Z2207⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7322 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z666,(R Z5023 u107 107),Z666,Z666⟩,⟨Z1729,Z6016,Z1729,Z1729⟩,⟨(R u62 Z2365 62),(R Z6889 u74 74),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3574,Z7564,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R Z7761 u28 28),(R u65 Z33 65)⟩,⟨(R Z968 u84 84),Z5456,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1862,Z6424,Z1862,Z1862⟩,⟨(R Z2607 u122 122),(R Z7073 u74 74),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z297,Z4414,Z297,Z297⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5663 u107 107),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u56 Z2049 56),(R Z6733 u74 74),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u121 Z2957 121),(R Z7217 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4928 u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u62 Z1509 62),(R Z5794 u107 107),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u12 Z2252 12),Z6818,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3326,Z7412,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z714 7),Z5210,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1752,(R Z6104 u74 74),Z1752,Z1752⟩,⟨(R u63 Z2404 63),Z6913,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3641,(R Z7594 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4077,Z7840,(R u65 Z67 65)⟩,⟨(R Z1044 u23 23),(R Z5483 u51 51),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1902,Z6508,Z1902,Z1902⟩,⟨(R Z2665 u119 119),(R Z7105 u74 74),(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4540 u53 53) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5691,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2083,Z6751,Z2083,Z2083⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7250 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4967,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u96 Z1639 96),(R (R (R Z5828 u51 51) u53 53) u117 117),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6843 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3385,Z7466,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z751 71),Z5248,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1790 u39 39) u51 51),(R Z6193 u28 28),(R (R Z1790 u39 39) u51 51),(R (R Z1790 u39 39) u51 51)⟩,⟨Z2461,Z6950,Z2461,Z2461⟩,⟨Z3690,(R Z7646 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4218 u107 107),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1081,(R Z5533 u107 107),Z1081,Z1081⟩,⟨Z1950,Z6580,Z1950,Z1950⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7146 u74 74),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4595 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1373,(R (R (R Z5721 u53 53) u107 107) u117 117),Z1373,Z1373⟩,⟨Z2157,Z6772,Z2157,Z2157⟩,⟨(R Z3119 u122 122),Z7283,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z644,Z5002,Z644,Z644⟩,⟨(R u1 Z1675 1),(R Z5960 u74 74),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2325,Z6865,Z2325,Z2325⟩,⟨Z3470,Z7506,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z823 1),(R Z5277 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1824,(R Z6256 u28 28),Z1824,Z1824⟩,⟨Z2497,(R Z6999 u28 28),Z2497,Z2497⟩,⟨Z3752,Z7699,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R Z7743 u28 28),(R u65 Z21 65)⟩,⟨(R u90 Z908 90),Z5425,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1850,(R Z6364 u28 28),Z1850,Z1850⟩,⟨Z2576,(R Z7056 u74 74),Z2576,Z2576⟩⟩,⟨⟨Z269,Z4380,Z269,Z269⟩,⟨(R Z1126 u94 94),(R Z5567 u51 51),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1976,Z6716,Z1976,Z1976⟩,⟨(R u56 Z2894 56),Z7195,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R Z436 u74 74),Z4688,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1461,Z5766,Z1461,Z1461⟩,⟨Z2213,Z6802,Z2213,Z2213⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7337,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z680,Z5030,Z680,Z680⟩,⟨Z1735,Z6036,Z1735,Z1735⟩,⟨(R u126 Z2380 126),(R Z6893 u74 74),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3591,(R Z7578 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,Z7798,(R u1 Z37 1)⟩,⟨(R u20 Z974 20),(R (R Z5460 u53 53) u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1867,Z6444,Z1867,Z1867⟩,⟨(R Z2612 u122 122),(R Z7079 u74 74),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u71 Z318 71),Z4484,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,(R (R Z5668 u53 53) u117 117),Z1235,Z1235⟩,⟨Z2058,(R (R Z6738 u28 28) u74 74),Z2058,Z2058⟩,⟨(R u121 Z2961 121),Z7224,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4932 u51 51),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1553,(R Z5800 u107 107),Z1553,Z1553⟩,⟨Z2256,Z6827,Z2256,Z2256⟩,⟨Z3335,Z7428,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z722 7),Z5216,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1756,(R Z6128 u74 74),Z1756,Z1756⟩,⟨(R Z2423 u39 39),Z6920,(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3647,Z7608,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4083,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1051,(R (R Z5490 u53 53) u117 117),Z1051,Z1051⟩,⟨(R Z1922 u117 117),Z6524,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z7123 u74 74),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R u7 Z335 7),Z4558,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,(R (R (R Z5698 u51 51) u53 53) u117 117),Z1341,Z1341⟩,⟨(R u57 Z2095 57),Z6756,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),(R Z7254 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z615,Z4971,Z615,Z615⟩,⟨(R u96 Z1650 96),(R (R Z5848 u53 53) u117 117),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2294 u76 76),Z6849,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3401,Z7481,Z3401,Z3401⟩⟩,⟨⟨(R u12 Z776 12),Z5256,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1797,Z6208,Z1797,Z1797⟩,⟨(R Z2477 u64 64),(R Z6961 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3708,(R Z7650 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4246,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1098,(R (R Z5538 u53 53) u117 117),Z1098,Z1098⟩,⟨Z1955,Z6596,Z1955,Z1955⟩,⟨Z2772,(R Z7154 u74 74),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4608 u53 53) u107 107) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1379,Z5730,Z1379,Z1379⟩,⟨Z2162,Z6779,Z2162,Z2162⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7290,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z650,Z5006,Z650,Z650⟩,⟨(R u65 Z1692 65),Z5972,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2344,Z6872,Z2344,Z2344⟩,⟨Z3503,Z7515,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z830 1),(R Z5283 u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1828,Z6300,Z1828,Z1828⟩,⟨Z2501,Z7025,Z2501,Z2501⟩,⟨Z3759,Z7708,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,Z7719,(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R (R Z5294 u53 53) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1834,Z6316,Z1834,Z1834⟩,⟨Z2506,(R Z7039 u74 74),Z2506,Z2506⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4332,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R (R Z5547 u53 53) u117 117),Z1105,Z1105⟩,⟨Z1962,Z6644,Z1962,Z1962⟩,⟨(R u62 Z2790 62),(R Z7165 u74 74),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z387,(R (R Z4636 u53 53) u117 117),Z387,Z387⟩,⟨Z1389,(R (R Z5739 u53 53) u117 117),Z1389,Z1389⟩,⟨(R (R Z2186 u74 74) u122 122),Z6786,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7301,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z655,Z5013,Z655,Z655⟩,⟨(R u65 Z1701 65),(R Z5989 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2351 62),Z6879,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3522,(R Z7525 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3862,(R Z7750 u28 28),(R u65 Z26 65)⟩,⟨(R (R Z943 u23 23) u51 51),Z5444,(R (R Z943 u23 23) u51 51),(R (R Z943 u23 23) u51 51)⟩,⟨Z1855,Z6384,Z1855,Z1855⟩,⟨Z2589,(R Z7064 u74 74),Z2589,Z2589⟩⟩,⟨⟨Z290,Z4394,Z290,Z290⟩,⟨(R u71 Z1163 71),(R (R Z5582 u53 53) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),Z6723,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2945 57),Z7200,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z4714 u53 53) u117 117),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R Z1473 u61 61),(R (R Z5775 u53 53) u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2245,(R Z6808 u28 28),Z2245,Z2245⟩,⟨Z3318,(R Z7358 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z702 u94 94),(R Z5037 u51 51),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1741,Z6056,Z1741,Z1741⟩,⟨(R u126 Z2390 126),(R Z6898 u74 74),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3610,Z7586,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,Z7813,(R u1 Z42 1)⟩,⟨(R u20 Z983 20),(R (R Z5469 u53 53) u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1876,Z6468,Z1876,Z1876⟩,⟨Z2655,(R Z7089 u74 74),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z324 71),Z4514,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z5676 u53 53) u107 107) u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2074,(R Z6743 u74 74),Z2074,Z2074⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7242,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u12 Z557 12),Z4955,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u96 Z1581 96),Z5817,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u12 Z2261 12),Z6835,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3373,(R Z7446 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z739 71),(R Z5226 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1761,(R Z6160 u74 74),Z1761,Z1761⟩,⟨(R (R Z2450 u107 107) u127 127),Z6928,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3663,Z7625,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4105 u53 53) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1073 u117 117),(R (R Z5504 u53 53) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1927,(R Z6549 u28 28),Z1927,Z1927⟩,⟨(R u56 (R u20 Z2685 20) 56),(R (R Z7131 u28 28) u74 74),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4573 u53 53) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),Z5710,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2126 121),Z6761,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7266,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z625,Z4977,Z625,Z625⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5878,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2308,Z6857,Z2308,Z2308⟩,⟨Z3437,Z7494,Z3437,Z3437⟩⟩,⟨⟨Z799,(R (R Z5264 u53 53) u117 117),Z799,Z799⟩,⟨(R Z1817 u107 107),Z6228,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2485,Z6983,Z2485,Z2485⟩,⟨Z3716,Z7676,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3782,(R Z7734 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R (R Z5308 u53 53) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1838,Z6329,Z1838,Z1838⟩,⟨(R u121 Z2541 121),(R Z7046 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4348,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1112,(R Z5557 u107 107),Z1112,Z1112⟩,⟨Z1968,Z6668,Z1968,Z1968⟩,⟨(R u126 Z2818 126),(R Z7178 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4658 u53 53) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1393,(R Z5754 u107 107),Z1393,Z1393⟩,⟨Z2196,Z6790,Z2196,Z2196⟩,⟨(R u126 Z3201 126),Z7309,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z663,(R (R Z5017 u53 53) u117 117),Z663,Z663⟩,⟨Z1720,Z6004,Z1720,Z1720⟩,⟨(R u62 Z2360 62),(R Z6886 u74 74),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3530,Z7533,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R Z7757 u28 28),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),(R (R Z5450 u53 53) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1859,(R Z6412 u28 28),Z1859,Z1859⟩,⟨Z2599,(R Z7070 u74 74),Z2599,Z2599⟩⟩,⟨⟨Z294,(R (R Z4406 u53 53) u117 117),Z294,Z294⟩,⟨(R Z1177 u119 119),Z5657,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u56 Z2042 56),Z6729,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2954 121),Z7211,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z519,Z4925,Z519,Z519⟩,⟨(R Z1496 u94 94),(R Z5790 u107 107),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u12 Z2249 12),Z6814,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3322,Z7400,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5047 u51 51) u53 53) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1749,Z6076,Z1749,Z1749⟩,⟨Z2396,Z6909,Z2396,Z2396⟩,⟨Z3632,(R Z7591 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4066,Z7828,(R u65 Z62 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R (R Z5477 u53 53) u107 107) u117 117),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R (R Z1897 u39 39) u53 53),(R Z6496 u28 28),(R (R Z1897 u39 39) u53 53),(R (R Z1897 u39 39) u53 53)⟩,⟨(R Z2662 u119 119),(R Z7101 u74 74),(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨(R u71 Z328 71),Z4526,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1279 121),(R (R Z5683 u53 53) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2080 u120 120),Z6748,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3021 57),Z7246,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4961 u51 51),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1605 u127 127),(R Z5823 u51 51),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2282,(R Z6840 u28 28),Z2282,Z2282⟩,⟨Z3380,(R Z7450 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z746 71),(R Z5230 u51 51),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,Z6184,Z1765,Z1765⟩,⟨Z2454,Z6940,Z2454,Z2454⟩,⟨Z3670,Z7637,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4210,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1077,(R (R Z5528 u53 53) u117 117),Z1077,Z1077⟩,⟨Z1935,(R Z6564 u28 28),Z1935,Z1935⟩,⟨Z2700,(R (R Z7135 u28 28) u74 74),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z344 7),(R Z4590 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1367,Z5715,Z1367,Z1367⟩,⟨Z2145,(R Z6769 u28 28),Z2145,Z2145⟩,⟨Z3116,Z7273,Z3116,Z3116⟩⟩,⟨⟨Z632,Z4996,Z632,Z632⟩,⟨(R u1 Z1666 1),Z5942,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2318 u61 61),Z6861,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3447,Z7498,Z3447,Z3447⟩⟩,⟨⟨Z811,Z5271,Z811,Z811⟩,⟨Z1821,Z6245,Z1821,Z1821⟩,⟨Z2491,(R Z6995 u28 28),Z2491,Z2491⟩,⟨Z3735,(R Z7692 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R Z7738 u28 28),(R u1 Z18 1)⟩,⟨Z897,(R Z5422 u107 107),Z897,Z897⟩,⟨Z1847,Z6352,Z1847,Z1847⟩,⟨Z2560,(R Z7051 u74 74),Z2560,Z2560⟩⟩,⟨⟨Z247,Z4362,Z247,Z247⟩,⟨Z1121,(R (R Z5562 u53 53) u117 117),Z1121,Z1121⟩,⟨Z1973,Z6696,Z1973,Z1973⟩,⟨(R u56 (R u55 Z2884 55) 56),Z7191,(R u56 (R u55 Z2884 55) 56),(R u56 (R u55 Z2884 55) 56)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4679 u53 53) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z5761,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2209,Z6795,Z2209,Z2209⟩,⟨(R u63 (R u55 Z3228 55) 63),Z7326,(R u63 (R u55 Z3228 55) 63),(R u63 (R u55 Z3228 55) 63)⟩⟩,⟨⟨Z667,(R (R (R Z5025 u53 53) u107 107) u117 117),Z667,Z667⟩,⟨Z1731,Z6020,Z1731,Z1731⟩,⟨(R u62 Z2367 62),(R Z6890 u74 74),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3575,Z7567,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,(R Z7763 u28 28),(R u65 Z34 65)⟩,⟨Z969,Z5457,Z969,Z969⟩,⟨Z1863,Z6428,Z1863,Z1863⟩,⟨(R Z2608 u122 122),(R Z7075 u74 74),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z298,Z4471,Z298,Z298⟩,⟨(R u96 Z1210 96),Z5664,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u56 Z2050 56),(R Z6734 u74 74),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u121 Z2958 121),Z7221,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4929,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u62 Z1510 62),(R Z5796 u107 107),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2253,Z6822,Z2253,Z2253⟩,⟨Z3327,(R Z7413 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z716 7),Z5211,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1753,(R Z6108 u74 74),Z1753,Z1753⟩,⟨(R u63 Z2407 63),Z6915,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3642,(R Z7595 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4078,Z7844,(R u65 Z68 65)⟩,⟨(R (R Z1046 u23 23) u53 53),(R (R Z5484 u53 53) u117 117),(R (R Z1046 u23 23) u53 53),(R (R Z1046 u23 23) u53 53)⟩,⟨Z1919,Z6512,Z1919,Z1919⟩,⟨Z2666,(R Z7112 u74 74),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z332 71),Z4546,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z5693 u51 51),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R u57 Z2086 57),Z6753,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),(R Z7251 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z599,Z4968,Z599,Z599⟩,⟨(R u96 Z1640 96),(R (R Z5833 u53 53) u117 117),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6844 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3386,Z7470,Z3386,Z3386⟩⟩,⟨⟨Z754,(R Z5249 u107 107),Z754,Z754⟩,⟨(R (R Z1791 u39 39) u51 51),(R Z6196 u28 28),(R (R Z1791 u39 39) u51 51),(R (R Z1791 u39 39) u51 51)⟩,⟨Z2463,Z6953,Z2463,Z2463⟩,⟨Z3691,(R Z7647 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4226,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1082,Z5534,Z1082,Z1082⟩,⟨Z1951,Z6584,Z1951,Z1951⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7148 u74 74),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4598 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1375,Z5725,Z1375,Z1375⟩,⟨Z2159,Z6773,Z2159,Z2159⟩,⟨(R Z3120 u122 122),Z7285,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z646,(R Z5003 u107 107),Z646,Z646⟩,⟨(R u1 Z1677 1),Z5961,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2334,Z6866,Z2334,Z2334⟩,⟨Z3471,Z7508,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z825 1),(R Z5278 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1825,Z6260,Z1825,Z1825⟩,⟨Z2498,Z7003,Z2498,Z2498⟩,⟨Z3753,Z7701,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R Z7744 u28 28),(R u65 Z22 65)⟩,⟨Z909,(R Z5426 u51 51),Z909,Z909⟩,⟨Z1851,Z6368,Z1851,Z1851⟩,⟨Z2581,(R Z7059 u74 74),Z2581,Z2581⟩⟩,⟨⟨Z270,Z4382,Z270,Z270⟩,⟨(R Z1127 u94 94),(R (R Z5568 u53 53) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2007 71),Z6717,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7196,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u12 Z444 12),(R (R (R Z4695 u51 51) u53 53) u117 117),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1464,Z5768,Z1464,Z1464⟩,⟨Z2214,Z6803,Z2214,Z2214⟩,⟨(R u126 Z3302 126),(R Z7343 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z682,(R Z5031 u51 51),Z682,Z682⟩,⟨Z1736,Z6040,Z1736,Z1736⟩,⟨(R u126 Z2382 126),(R Z6894 u74 74),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3596,Z7581,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,Z7799,(R u1 Z38 1)⟩,⟨(R u20 Z976 20),(R Z5464 u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1868,Z6452,Z1868,Z1868⟩,⟨Z2643,(R Z7080 u74 74),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z319 71),Z4486,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),Z5670,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2061,(R Z6739 u74 74),Z2061,Z2061⟩,⟨(R u121 Z2962 121),Z7225,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4933 u53 53) u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u63 Z1566 63),(R (R (R Z5803 u53 53) u107 107) u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u12 Z2257 12),(R Z6829 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3337,(R Z7434 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5218 u53 53) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,(R (R Z6132 u28 28) u74 74),Z1757,Z1757⟩,⟨Z2429,Z6921,Z2429,Z2429⟩,⟨Z3649,Z7613,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4086 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1054,Z5492,Z1054,Z1054⟩,⟨(R Z1923 u117 117),Z6528,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u20 Z2681 20),(R Z7124 u74 74),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z336 7),Z4560,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1355,(R Z5700 u51 51),Z1355,Z1355⟩,⟨(R u57 Z2097 57),Z6757,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7255 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z618,Z4972,Z618,Z618⟩,⟨(R u96 Z1651 96),(R (R (R Z5853 u51 51) u53 53) u117 117),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2295,Z6850,Z2295,Z2295⟩,⟨Z3415,Z7484,Z3415,Z3415⟩⟩,⟨⟨(R Z782 u32 32),Z5258,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1813 u107 107),Z6212,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2478 u64 64),Z6965,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3710,Z7654,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4321,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1099,(R Z5542 u107 107),Z1099,Z1099⟩,⟨Z1956,Z6604,Z1956,Z1956⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7155 u74 74),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4614 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1384,Z5732,Z1384,Z1384⟩,⟨Z2164,Z6780,Z2164,Z2164⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7294,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z651,(R Z5007 u51 51),Z651,Z651⟩,⟨(R u65 Z1694 65),Z5976,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2345,Z6874,Z2345,Z2345⟩,⟨Z3505,Z7516,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z840 65),Z5285,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1829,Z6304,Z1829,Z1829⟩,⟨Z2502,Z7032,Z2502,Z2502⟩,⟨Z3760,Z7713,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3776,Z7723,(R u1 Z7 1)⟩,⟨(R u65 Z851 65),Z5296,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1835,Z6320,Z1835,Z1835⟩,⟨(R u57 Z2515 57),(R Z7040 u74 74),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4334 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1106,(R Z5552 u107 107),Z1106,Z1106⟩,⟨Z1963,Z6656,Z1963,Z1963⟩,⟨(R u62 Z2792 62),(R Z7167 u74 74),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4642,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1390,(R (R (R Z5743 u51 51) u53 53) u117 117),Z1390,Z1390⟩,⟨(R (R Z2187 u74 74) u122 122),Z6787,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u126 Z3195 126),Z7303,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z656,Z5014,Z656,Z656⟩,⟨(R u65 Z1704 65),(R Z5992 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2354 62),Z6881,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3524,(R Z7526 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3863,(R Z7751 u28 28),(R u65 Z27 65)⟩,⟨Z956,(R Z5445 u107 107),Z956,Z956⟩,⟨Z1856,Z6392,Z1856,Z1856⟩,⟨Z2590,(R Z7065 u74 74),Z2590,Z2590⟩⟩,⟨⟨Z291,Z4398,Z291,Z291⟩,⟨(R u71 Z1167 71),Z5653,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),Z6724,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2946 57),(R Z7205 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4715 u53 53) u117 117),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1485,(R (R (R Z5779 u51 51) u53 53) u117 117),Z1485,Z1485⟩,⟨(R u12 Z2246 12),Z6811,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3319,(R Z7359 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R Z5038 u53 53) u117 117),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1743,Z6060,Z1743,Z1743⟩,⟨(R u126 Z2391 126),(R Z6899 u74 74),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3611,(R Z7588 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3939 u107 107),Z7815,(R u1 Z43 1)⟩,⟨(R u20 Z986 20),Z5471,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1893 u39 39),Z6472,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2659,(R Z7096 u74 74),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z325 71),Z4515,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1274 121),(R Z5678 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2077 u120 120),(R Z6744 u74 74),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7243,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u12 Z559 12),Z4956,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u96 Z1582 96),(R Z5818 u51 51),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u12 Z2262 12),Z6836,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3375,(R Z7447 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z740 71),Z5227,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1762,Z6172,Z1762,Z1762⟩,⟨(R Z2451 u127 127),Z6934,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3665,Z7627,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4107 u53 53) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1074 u117 117),Z5522,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1928,(R Z6552 u28 28),Z1928,Z1928⟩,⟨(R u20 Z2686 20),(R (R Z7132 u28 28) u74 74),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4575 u53 53) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1364 u28 28),Z5711,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2128 121),Z6762,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7267,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z626,Z4992,Z626,Z626⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5886,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2310,Z6858,Z2310,Z2310⟩,⟨Z3439,Z7495,Z3439,Z3439⟩⟩,⟨⟨(R u96 Z800 96),(R Z5268 u107 107),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1818,Z6236,Z1818,Z1818⟩,⟨Z2487,Z6986,Z2487,Z2487⟩,⟨Z3719,(R Z7688 u28 28),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R Z7735 u28 28),(R u1 Z15 1)⟩,⟨Z864,Z5419,Z864,Z864⟩,⟨Z1844,Z6332,Z1844,Z1844⟩,⟨(R u121 Z2542 121),(R Z7048 u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4350 u51 51),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,Z5559,Z1114,Z1114⟩,⟨Z1969,Z6677,Z1969,Z1969⟩,⟨(R (R Z2821 u117 117) u120 120),Z7180,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z410,(R (R Z4660 u53 53) u117 117),Z410,Z410⟩,⟨(R u96 (R u90 Z1421 90) 96),(R Z5755 u107 107),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2198,Z6791,Z2198,Z2198⟩,⟨(R u126 Z3202 126),Z7314,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z664,Z5019,Z664,Z664⟩,⟨Z1723,Z6008,Z1723,Z1723⟩,⟨(R u62 Z2362 62),(R Z6887 u74 74),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3531,Z7559,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R Z7759 u28 28),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),Z5452,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1860,Z6416,Z1860,Z1860⟩,⟨Z2602,(R Z7071 u74 74),Z2602,Z2602⟩⟩,⟨⟨Z295,(R (R Z4408 u53 53) u117 117),Z295,Z295⟩,⟨Z1182,(R (R Z5659 u53 53) u117 117),Z1182,Z1182⟩,⟨(R u56 Z2044 56),(R Z6731 u74 74),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2955 121),Z7213,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z540 u76 76),Z4926,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1497 u94 94),(R (R Z5791 u51 51) u107 107),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2250,Z6815,Z2250,Z2250⟩,⟨Z3324,(R Z7401 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5052 u53 53) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1750,Z6084,Z1750,Z1750⟩,⟨Z2401,Z6911,Z2401,Z2401⟩,⟨Z3633,(R Z7592 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4073,Z7830,(R u65 Z64 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5479 u107 107),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1898,Z6500,Z1898,Z1898⟩,⟨Z2663,(R Z7102 u74 74),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z329 71),(R Z4534 u51 51),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1280 121),Z5685,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2081 u120 120),Z6749,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3022 57),(R Z7248 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z4962 u53 53) u117 117),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u96 Z1637 96),(R (R Z5824 u53 53) u117 117),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2285,(R Z6841 u28 28),Z2285,Z2285⟩,⟨Z3382,(R Z7451 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5231 u53 53) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1787 u39 39),Z6188,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2456,Z6942,Z2456,Z2456⟩,⟨Z3675,Z7639,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4213,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1079,Z5530,Z1079,Z1079⟩,⟨Z1937,Z6572,Z1937,Z1937⟩,⟨Z2706,(R Z7139 u74 74),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z361 71),(R Z4592 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1369,(R Z5718 u107 107),Z1369,Z1369⟩,⟨Z2151,Z6770,Z2151,Z2151⟩,⟨Z3117,Z7274,Z3117,Z3117⟩⟩,⟨⟨Z635,(R (R Z4998 u53 53) u117 117),Z635,Z635⟩,⟨(R u1 Z1672 1),Z5956,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2320 u61 61),Z6863,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3449,Z7499,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5273 u53 53) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,Z6248,Z1822,Z1822⟩,⟨Z2493,(R Z6996 u28 28),Z2493,Z2493⟩,⟨Z3737,(R Z7693 u28 28),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R Z7739 u28 28),(R u65 Z19 65)⟩,⟨(R u90 Z899 90),Z5423,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1848,Z6356,Z1848,Z1848⟩,⟨Z2566,(R Z7053 u74 74),Z2566,Z2566⟩⟩,⟨⟨Z267,Z4374,Z267,Z267⟩,⟨(R Z1123 u94 94),Z5564,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1974,(R Z6713 u74 74),Z1974,Z1974⟩,⟨(R u56 (R u55 Z2885 55) 56),(R Z7192 u28 28),(R u56 (R u55 Z2885 55) 56),(R u56 (R u55 Z2885 55) 56)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4680 u53 53) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,Z5762,Z1447,Z1447⟩,⟨Z2210,(R Z6796 u28 28),Z2210,Z2210⟩,⟨(R u63 (R u55 Z3229 55) 63),Z7332,(R u63 (R u55 Z3229 55) 63),(R u63 (R u55 Z3229 55) 63)⟩⟩,⟨⟨Z669,(R Z5027 u107 107),Z669,Z669⟩,⟨Z1732,Z6024,Z1732,Z1732⟩,⟨(R u62 Z2368 62),(R (R Z6891 u28 28) u74 74),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3579,(R Z7568 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3877,(R Z7764 u28 28),Z35⟩,⟨(R u20 Z971 20),Z5458,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1864,Z6432,Z1864,Z1864⟩,⟨(R Z2610 u122 122),(R Z7076 u74 74),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u7 Z304 7),Z4474,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u96 Z1222 96),Z5665,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2052 u39 39),(R Z6735 u74 74),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u121 Z2959 121),Z7222,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z545 u107 107),Z4930,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u62 Z1520 62),(R (R Z5797 u51 51) u107 107),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2254,Z6823,Z2254,Z2254⟩,⟨Z3328,Z7417,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z719 7),Z5212,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1754,(R Z6112 u74 74),Z1754,Z1754⟩,⟨(R u63 Z2411 63),Z6918,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3644,Z7599,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4079,Z7849,(R u65 Z71 65)⟩,⟨(R (R Z1047 u23 23) u53 53),Z5488,(R (R Z1047 u23 23) u53 53),(R (R Z1047 u23 23) u53 53)⟩,⟨(R Z1920 u117 117),Z6516,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u56 Z2677 56),(R Z7121 u74 74),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4554 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R Z5694 u53 53) u117 117),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R u57 Z2089 57),(R Z6754 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),(R Z7252 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z606,Z4969,Z606,Z606⟩,⟨(R u96 Z1642 96),(R (R Z5839 u53 53) u117 117),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6845 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3388,Z7474,Z3388,Z3388⟩⟩,⟨⟨Z758,Z5252,Z758,Z758⟩,⟨Z1792,Z6200,Z1792,Z1792⟩,⟨Z2472,Z6955,Z2472,Z2472⟩,⟨Z3696,(R Z7648 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4239 u53 53) u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1086,Z5535,Z1086,Z1086⟩,⟨Z1953,Z6588,Z1953,Z1953⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7152 u74 74),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4602 u51 51) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1376,Z5726,Z1376,Z1376⟩,⟨Z2160,Z6774,Z2160,Z2160⟩,⟨(R Z3121 u122 122),Z7287,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z647,Z5004,Z647,Z647⟩,⟨(R u1 Z1678 1),Z5964,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2336,Z6867,Z2336,Z2336⟩,⟨Z3500,(R Z7512 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z827 1),(R Z5279 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1826,Z6284,Z1826,Z1826⟩,⟨Z2499,Z7022,Z2499,Z2499⟩,⟨Z3756,Z7703,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R Z7745 u28 28),(R u65 Z23 65)⟩,⟨(R u90 Z910 90),(R (R Z5427 u53 53) u117 117),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1852,Z6372,Z1852,Z1852⟩,⟨Z2582,(R Z7061 u74 74),Z2582,Z2582⟩⟩,⟨⟨Z287,Z4383,Z287,Z287⟩,⟨(R Z1128 u94 94),Z5570,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2010 71),Z6718,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2939 57),Z7197,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z453 12),(R (R (R Z4696 u51 51) u53 53) u117 117),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1469 u61 61),(R Z5769 u51 51),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2242,Z6804,Z2242,Z2242⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7347,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z693,(R (R Z5032 u53 53) u117 117),Z693,Z693⟩,⟨Z1738,Z6044,Z1738,Z1738⟩,⟨(R u126 Z2384 126),(R Z6895 u74 74),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3602,Z7582,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,Z7801,(R u1 Z39 1)⟩,⟨(R u20 Z977 20),Z5466,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1869,(R Z6456 u28 28),Z1869,Z1869⟩,⟨Z2647,(R Z7082 u74 74),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z320 71),(R Z4494 u51 51),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5672 u107 107),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2067,(R Z6740 u74 74),Z2067,Z2067⟩,⟨(R u121 Z2963 121),Z7232,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z551 12),Z4935,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u63 Z1572 63),(R Z5805 u107 107),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u12 Z2258 12),Z6832,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3339,Z7438,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z725 7),Z5220,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,(R Z6136 u74 74),Z1758,Z1758⟩,⟨Z2431,(R Z6922 u28 28),Z2431,Z2431⟩,⟨Z3651,Z7614,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4094,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1060,(R (R Z5495 u53 53) u117 117),Z1060,Z1060⟩,⟨Z1924,(R Z6536 u28 28),Z1924,Z1924⟩,⟨(R u20 Z2682 20),(R Z7126 u74 74),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z337 7),Z4564,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,(R (R Z5703 u53 53) u117 117),Z1358,Z1358⟩,⟨(R u121 Z2115 121),Z6758,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,Z7258,Z3071,Z3071⟩⟩,⟨⟨Z620,Z4973,Z620,Z620⟩,⟨(R u96 Z1652 96),(R Z5855 u51 51),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2297,Z6852,Z2297,Z2297⟩,⟨Z3425,Z7489,Z3425,Z3425⟩⟩,⟨⟨(R u96 Z787 96),(R Z5259 u107 107),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1814,Z6216,Z1814,Z1814⟩,⟨(R Z2480 u64 64),Z6969,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3712,Z7661,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4322,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1101,Z5543,Z1101,Z1101⟩,⟨Z1957,Z6632,Z1957,Z1957⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7156 u74 74),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z369 71),Z4624,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1386,(R Z5733 u51 51),Z1386,Z1386⟩,⟨Z2173,Z6782,Z2173,Z2173⟩,⟨(R u62 Z3191 62),Z7295,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z652,(R (R Z5008 u53 53) u117 117),Z652,Z652⟩,⟨(R u65 Z1695 65),Z5980,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2346,Z6875,Z2346,Z2346⟩,⟨Z3512,Z7518,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5288 u53 53) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1830,Z6308,Z1830,Z1830⟩,⟨Z2503,Z7034,Z2503,Z2503⟩,⟨Z3762,Z7714,Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33243 ok33243)
