import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s37406 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227973) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 7379517370382741323804) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 8412724223781565628506) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9445746397716005126304) (lf 972865490508840982) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 221195) (lf 3457393) (lf 221195) (lf 221195)) (node (lf 90673421238057828838834188) (lf 7822257251347178405932) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132458639373) (lf 7231799291609604079624) (lf 51132458639373) (lf 51132458639373)) (node (lf 9076870068535266164902) (lf 8560027928508030550048) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7674638256168252833928) (lf 1008900883591462956) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512784544503480342) (lf 8265096208204882935862) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1008921229187940496) (lf 972891877848776712) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974931) (lf 7674737338654227218470) (lf 974931) (lf 974931))) (node (node (lf 51129505521685) (lf 981896878281670732) (lf 51129505521685) (lf 51129505521685)) (node (lf 140750240546976) (lf 8265096218100487585864) (lf 140750240546976) (lf 140750240546976)) (node (lf 6510321755) (lf 747680004065902612) (lf 6510321755) (lf 6510321755)) (node (lf 3547567) (lf 1044957171689521246) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597573) (lf 3457357) (lf 1597573) (lf 1597573)) (node (lf 6912598055) (lf 9150422815860589019164) (lf 6912598055) (lf 6912598055)) (node (lf 114912455614661) (lf 101164465954828) (lf 114912455614661) (lf 114912455614661)) (node (lf 15504007331) (lf 972874286601994262) (lf 15504007331) (lf 15504007331))) (node (node (lf 95118293049477) (lf 3375485) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243499) (lf 8043699245025388494892) (lf 4228243499) (lf 4228243499)) (node (lf 990906280989769924) (lf 972865489569316872) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 860233) (lf 972891879459389472) (lf 860233) (lf 860233))) (node (node (lf 1237015) (lf 954863182198259723) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 8486529194683838267446) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544308438262509879364) (lf 891789696731086860) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023543) (lf 1044936280029069354) (lf 2023543) (lf 2023543))) (node (node (lf 2214846491) (lf 119855827861590) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 9150611991234194735176) (lf 15235342531) (lf 15235342531)) (node (lf 15101304989) (lf 891800691847462932) (lf 15101304989) (lf 15101304989)) (node (lf 3293463) (lf 972891882009526342) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 4630618117) (lf 4630618117)) (node (lf 7046750217) (lf 8043735265026314502172) (lf 7046750217) (lf 7046750217)) (node (lf 128107668971721) (lf 1071978764957499486) (lf 128107668971721) (lf 128107668971721)) (node (lf 127558718603428) (lf 972885281718435862) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 1695889) (lf 9060401163) (lf 1695889) (lf 1695889)) (node (lf 3288719405) (lf 8265123224305089069100) (lf 3288719405) (lf 3288719405)) (node (lf 14027448523) (lf 8191102041038283653128) (lf 14027448523) (lf 14027448523)) (node (lf 15973564586) (lf 8191147092427720228900) (lf 15973564586) (lf 15973564586))) (node (node (lf 2214780937) (lf 1116992771199516683) (lf 2214780937) (lf 2214780937)) (node (lf 105015911211163) (lf 8486421110491804434490) (lf 105015911211163) (lf 105015911211163)) (node (lf 12618104422856248672326) (lf 6125012663782550487052) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1693419988264583272) (lf 972891880533131312) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14966579355) (lf 1117012563415990362) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853827) (lf 9150566957436944203852) (lf 117111478853827) (lf 117111478853827)) (node (lf 105784551419033653416149022) (lf 118759067353108) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211559) (lf 8781695136252470034526) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1368199) (lf 3195235) (lf 1368199) (lf 1368199)) (node (lf 12550774955) (lf 9150593952646429409308) (lf 12550774955) (lf 12550774955)) (node (lf 13893214411) (lf 792708304429285384) (lf 13893214411) (lf 13893214411)) (node (lf 131407277777095) (lf 6493974574551758274586) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 2214731785) (lf 1026906486276390940) (lf 2214731785) (lf 2214731785)) (node (lf 12550824099) (lf 9150422830154240180278) (lf 12550824099) (lf 12550824099)) (node (lf 6510223433) (lf 999900281473581064) (lf 6510223433) (lf 6510223433)) (node (lf 7449976937) (lf 7305703377987562766374) (lf 7449976937) (lf 7449976937))) (node (node (lf 102815008776339) (lf 1116994971498381370) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325111) (lf 9150566947541339553850) (lf 12819325111) (lf 12819325111)) (node (lf 52232909840411) (lf 7231916387398939181068) (lf 52232909840411) (lf 52232909840411)) (node (lf 2097372) (lf 936856486981271620) (lf 2097372) (lf 2097372))) (node (node (lf 1008894837821505680) (lf 1117018061242564708) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7822338331541218279556) (lf 8412724220483030745172) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123710025212113) (lf 1044949469739221012) (lf 123710025212113) (lf 123710025212113)) (lf 3359031)))) (node (node (node (node (lf 548871) (lf 3227975) (lf 548871) (lf 548871)) (node (lf 11611185315) (lf 8264961085922410414108) (lf 11611185315) (lf 11611185315)) (node (lf 1646665) (lf 9150612001129799385178) (lf 1646665) (lf 1646665)) (node (lf 6913040483) (lf 7674584207470803320854) (lf 6913040483) (lf 6913040483))) (node (node (lf 1269899) (lf 3359091) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 8412553061706957799468) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 8191029983444245594120) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66527500755045) (lf 828759099197227040) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1812127763) (lf 1116987274648551468) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091751) (lf 981884780365398070) (lf 105015777091751) (lf 105015777091751)) (node (lf 5704933443) (lf 1071975467697684488) (lf 5704933443) (lf 5704933443)) (node (lf 679987) (lf 972888581327110182) (lf 679987) (lf 679987))) (node (node (lf 85837127663781805736280076) (lf 1035940071326973963) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4765294659) (lf 981894675970048072) (lf 4765294659) (lf 4765294659)) (node (lf 6510321749) (lf 118757322309652) (lf 6510321749) (lf 6510321749)) (node (lf 3244301) (lf 972891881472655422) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204363) (lf 3244369) (lf 1204363) (lf 1204363)) (node (lf 127005875298467) (lf 8265042150715703230492) (lf 127005875298467) (lf 127005875298467)) (node (lf 119311039013063) (lf 999883787524096026) (lf 119311039013063) (lf 119311039013063)) (node (lf 59930162520133) (lf 882806692101259286) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 6346382602072256233604) (lf 3473789) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 9150503889449974857772) (lf 7449600047) (lf 7449600047)) (node (lf 990906280989720716) (lf 6493992579054663139336) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 136904835915977) (lf 6494001601647080685604) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5838725143) (lf 981884783385329718) (lf 5838725143) (lf 5838725143)) (node (lf 16711622839) (lf 7822320309438543102010) (lf 16711622839) (lf 16711622839)) (node (lf 12544308438262509764628) (lf 999876089398591500) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8121147447) (lf 855785096081817648) (lf 8121147447) (lf 8121147447))) (node (node (lf 2080595991) (lf 126450683002887) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 8265096220299510841420) (lf 1613893) (lf 1613893)) (node (lf 8265136760400524181660) (lf 999887084514967572) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3162395) (lf 8781650087062056714310) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 13221568645) (lf 13221568645)) (node (lf 7046832137) (lf 9150539909450900865052) (lf 7046832137) (lf 7046832137)) (node (lf 8560262142083443769540) (lf 6124949611188743929864) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892455) (lf 8560181045397803286550) (lf 1892455) (lf 1892455))) (node (node (lf 1302663) (lf 819740903416971292) (lf 1302663) (lf 1302663)) (node (lf 11879702701) (lf 8412724198492798189612) (lf 11879702701) (lf 11879702701)) (node (lf 13893198023) (lf 7010555456314998652936) (lf 13893198023) (lf 13893198023)) (node (lf 893005) (lf 999900283352629284) (lf 893005) (lf 893005))) (node (node (lf 153933775536136) (lf 954865384644313146) (lf 153933775536136) (lf 153933775536136)) (node (lf 104466155389082) (lf 8265096210403906191418) (lf 104466155389082) (lf 104466155389082)) (node (lf 136904298930389) (lf 828750301761896460) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905775325369) (lf 1071975470382039088) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1318945) (lf 1026943867054456843) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 8486529206778466173004) (lf 125908377182403) (lf 125908377182403)) (node (lf 1008928926708908190) (lf 114361557975060) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3375401))) (node (node (node (lf 139273) (lf 3457381) (lf 139273) (lf 139273)) (node (lf 12550758563) (lf 6863008545114027376684) (lf 12550758563) (lf 12550758563)) (node (lf 13893198019) (lf 891787497707831304) (lf 13893198019) (lf 13893198019)) (node (lf 128108608413863) (lf 7010501423015074758682) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436088337) (lf 1116978477548142603) (lf 5436088337) (lf 5436088337)) (node (lf 1507506) (lf 8043681236124437119030) (lf 1507506) (lf 1507506)) (node (lf 114912858317001) (lf 972881982243979272) (lf 114912858317001) (lf 114912858317001)) (node (lf 7449747505) (lf 855785095410728998) (lf 7449747505) (lf 7449747505))) (node (node (lf 6862900449933387776138) (lf 954873081494143048) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819308721) (lf 8486529196882861523002) (lf 12819308721) (lf 12819308721)) (node (lf 12765561280206010400794) (lf 936849886958714892) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 210014640521278) (lf 118760544862278) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 2886000675) (lf 6715389547731715719196) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167501956) (lf 9150611997831264501844) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 141302345490641) (lf 6051225692985136201750) (lf 141302345490641) (lf 141302345490641)) (lf 3359035)))) (node (node (node (node (lf 286739) (lf 3457353) (lf 286739) (lf 286739)) (node (lf 15369347237) (lf 7379535384781250838556) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874311) (lf 9150621011627589025888) (lf 57729796874311) (lf 57729796874311)) (node (lf 6913024035) (lf 7674593214670058078230) (lf 6913024035) (lf 6913024035))) (node (node (lf 42334217805837) (lf 3408249) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119165653132) (lf 7822320301741961707564) (lf 95119165653132) (lf 95119165653132)) (node (lf 121510062301387) (lf 7010456377123196321800) (lf 121510062301387) (lf 121510062301387)) (node (lf 860263) (lf 936849888300892192) (lf 860263) (lf 860263))) (node (node (lf 12013723795) (lf 837769595577647158) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 1116992771199778870) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295916739) (lf 720652908340871180) (lf 14295916739) (lf 14295916739)) (node (lf 2023603) (lf 1044953871946678310) (lf 2023603) (lf 2023603))) (node (node (lf 121506840682651) (lf 116557292945492) (lf 121506840682651) (lf 121506840682651)) (node (lf 5570617411) (lf 8265123239698251857992) (lf 5570617411) (lf 5570617411)) (node (lf 6241820701) (lf 765696601867108372) (lf 6241820701) (lf 6241820701)) (node (lf 3162383) (lf 972886384317087812) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 7822338307344378200092) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502125705) (lf 1044926380867649574) (lf 119310502125705) (lf 119310502125705)) (node (lf 107598678076773038304280612) (lf 999900282413105174) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 7527046286980775231620) (lf 3383707) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040468655) (lf 8412670155297269645356) (lf 16040468655) (lf 16040468655)) (node (lf 6376005711) (lf 8191093033839028895752) (lf 6376005711) (lf 6376005711)) (node (lf 128108541542600) (lf 972868789983297572) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 100615985488019) (lf 1008906378532012043) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638710399003) (lf 8412616119798322495546) (lf 34638710399003) (lf 34638710399003)) (node (lf 990910679573217476) (lf 5903633720499123699724) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7986798679) (lf 999900284157935664) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375596055) (lf 136348502523990) (lf 6375596055) (lf 6375596055)) (node (lf 55531042054213) (lf 981896874993303628) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510338135) (lf 891802890870751252) (lf 6510338135) (lf 6510338135)) (node (lf 3326235) (lf 8781695125257353756746) (lf 3326235) (lf 3326235)))) (node (node (node (lf 882795696314450053) (lf 3318163) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1400875) (lf 1035913683047989276) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769480) (lf 7674476113383164837896) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 56631493189671) (lf 8560226081394077073430) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1695903) (lf 918820090991050759) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 9150611975841031946284) (lf 3959873587) (lf 3959873587)) (node (lf 16040714439) (lf 8191147077034557440008) (lf 16040714439) (lf 16040714439)) (node (lf 7315497005) (lf 8560226089090658467876) (lf 7315497005) (lf 7315497005))) (node (node (lf 85232590831888008332066826) (lf 1008908580172857402) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094009373) (lf 981886979388653626) (lf 4094009373) (lf 4094009373)) (node (lf 123159866671304) (lf 972867688861040652) (lf 123159866671304) (lf 123159866671304)) (node (lf 1153058410315186360) (lf 909831590682116158) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10625756950164884652048) (lf 1117015861950873696) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125908377215173) (lf 1008922871206690900) (lf 125908377215173) (lf 125908377215173)) (node (lf 122610177917086) (lf 891820483057057812) (lf 122610177917086) (lf 122610177917086)) (lf 3195179))) (node (node (node (lf 79174032212100) (lf 3408231) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055131661) (lf 819749695953223724) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 999873890375335944) (lf 1679437) (lf 1679437)) (node (lf 135805726941383) (lf 8191147086930162090010) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11879456909) (lf 900814488306286599) (lf 11879456909) (lf 11879456909)) (node (lf 34638307680295) (lf 9150485880549023481910) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912724066449) (lf 7674728314962298044424) (lf 114912724066449) (lf 114912724066449)) (node (lf 1657385143260479568) (lf 936849888703545382) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 8043618172539877081226) (lf 1026930675263766600) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17248542897) (lf 918844280918343752) (lf 17248542897) (lf 17248542897)) (node (lf 122610245066955) (lf 7674737324360576057356) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162371) (lf 999910180299456586) (lf 3162371) (lf 3162371))) (node (node (lf 11476967587) (lf 7822194192156302082076) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 1035947767908483158) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709890896033) (lf 7231817313704694988822) (lf 123709890896033) (lf 123709890896033)) (lf 3522875)))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 8043618171436002656284) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 999873891919446024) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369789635) (lf 8191120063133374562326) (lf 15369789635) (lf 15369789635))) (node (node (lf 112709673787525) (lf 3506553) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288719399) (lf 8486403088396713525292) (lf 3288719399) (lf 3288719399)) (node (lf 121509793849485) (lf 828750301493461000) (lf 121509793849485) (lf 121509793849485)) (node (lf 860261) (lf 1071957877122252832) (lf 860261) (lf 860261))) (node (node (lf 945853788618670227) (lf 900819990360948790) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 135802505322647) (lf 9150566945342316298294) (lf 135802505322647) (lf 135802505322647)) (node (lf 981901281160872082) (lf 792710503452540940) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 135255098540210) (lf 972874287944171562) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 990879889489084556) (lf 1035944469373550603) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161584323) (lf 8412724213885960978504) (lf 14161584323) (lf 14161584323)) (node (lf 14832853197) (lf 765699900402040852) (lf 14832853197) (lf 14832853197)) (node (lf 3293455) (lf 1044953873959944260) (lf 3293455) (lf 3293455)))) (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (node (lf 2617548809) (lf 8412634117704157593628) (lf 2617548809) (lf 2617548809)) (node (lf 114912455598217) (lf 999910175803162698) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108474425509) (lf 972881983183503382) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1187979) (lf 3506559) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 1008900880974135340) (lf 12819226791) (lf 12819226791)) (node (lf 7449731147) (lf 7010510420318724866056) (lf 7449731147) (lf 7449731147)) (node (lf 16040681643) (lf 8560054952304818077732) (lf 16040681643) (lf 16040681643))) (node (node (lf 100066162565254) (lf 1026920779927552054) (lf 100066162565254) (lf 100066162565254)) (node (lf 11584825526706189451290) (lf 918836584336949306) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 120960776315076) (lf 7674521151578461880332) (lf 120960776315076) (lf 120960776315076)) (node (lf 16712130743) (lf 8560145030894435418160) (lf 16712130743) (lf 16712130743))) (node (node (lf 12819112095) (lf 1026940568519524359) (lf 12819112095) (lf 12819112095)) (node (lf 55531042021381) (lf 1117004865827684428) (lf 55531042021381) (lf 55531042021381)) (node (lf 6376087639) (lf 936839987327189012) (lf 6376087639) (lf 6376087639)) (node (lf 3522845) (lf 8560289163674697580624) (lf 3522845) (lf 3522845)))) (node (node (node (lf 319495) (lf 3473761) (lf 319495) (lf 319495)) (node (lf 10994520702000933650442) (lf 8486484144393913319452) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12175202411205714526218) (lf 693629111150739464) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407277777123) (lf 8560289131788860375062) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1140957193) (lf 954848888546885643) (lf 1140957193) (lf 1140957193)) (node (lf 1466515) (lf 7822257256844736544822) (lf 1466515) (lf 1466515)) (node (lf 53331750395977) (lf 891813890416492552) (lf 53331750395977) (lf 53331750395977)) (node (lf 909359) (lf 8560289139485441769508) (lf 909359) (lf 909359))) (node (node (lf 120407194837147) (lf 1035930175722176523) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341815) (lf 1116994970223034426) (lf 4228341815) (lf 4228341815)) (node (lf 1117015867454554312) (lf 7674593209172499939340) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 892989) (lf 1044939579503476798) (lf 892989) (lf 892989))) (node (node (lf 10805813393) (lf 1035953265466703883) (lf 10805813393) (lf 10805813393)) (node (lf 117111747289221) (lf 8265123246295321624660) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457348640) (lf 118760543928340) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3391789))) (node (node (node (lf 109960827576454) (lf 3285391) (lf 109960827576454) (lf 109960827576454)) (node (lf 33538393350157) (lf 8486322023603420708908) (lf 33538393350157) (lf 33538393350157)) (node (lf 42336231399437) (lf 6051207670890045292552) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266394310) (lf 8191210137324945391642) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14026940553) (lf 954857684640038919) (lf 14026940553) (lf 14026940553)) (node (lf 11437260579116744491030) (lf 8412634131997808754742) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8265082710607389065360) (lf 972886380290555912) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 958563) (lf 1071957877524906022) (lf 958563) (lf 958563))) (node (node (lf 33537319477275) (lf 1117002667811340360) (lf 33537319477275) (lf 33537319477275)) (node (lf 17248493729) (lf 8486421118188385828936) (lf 17248493729) (lf 17248493729)) (node (lf 999920078253801626) (lf 1044953870201847820) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3350935) (lf 1071971072872398928) (lf 3350935) (lf 3350935))) (node (node (lf 12013854883) (lf 8412490002516081475612) (lf 12013854883) (lf 12013854883)) (node (lf 113812943986883) (lf 1117015860944044118) (lf 113812943986883) (lf 113812943986883)) (node (lf 141302345375905) (lf 828750302432985110) (lf 141302345375905) (lf 141302345375905)) (lf 3350935))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 7527091322972686172188) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 8486511200076538052698) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9445746397715736690848) (lf 8191075027137100775446) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 352267) (lf 3482023) (lf 352267) (lf 352267)) (node (lf 90673421238059478307602444) (lf 837764094462738476) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947140) (lf 7305586267904576503816) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076870067985174806694) (lf 6494001599448057430048) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1204243) (lf 1008900880973791243) (lf 1204243) (lf 1204243)) (node (lf 93696104730988573316399126) (lf 8412670160794827784246) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728595) (lf 8560226073697495678984) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 972886382303821862) (lf 974899) (lf 974899))) (node (node (lf 33537319477261) (lf 1008918475777507404) (lf 33537319477261) (lf 33537319477261)) (node (lf 140750240481440) (lf 8412670170690432434248) (lf 140750240481440) (lf 140750240481440)) (node (lf 6241869909) (lf 792716001010696212) (lf 6241869909) (lf 6241869909)) (node (lf 3383707) (lf 1071978769453793374) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204359) (lf 3490125) (lf 1204359) (lf 1204359)) (node (lf 6912663591) (lf 7527172387765978988572) (lf 6912663591) (lf 6912663591)) (node (lf 119310502125765) (lf 118756651999244) (lf 119310502125765) (lf 119310502125765)) (node (lf 1859779) (lf 8191147084731138834454) (lf 1859779) (lf 1859779))) (node (node (lf 112710479093893) (lf 3391869) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468971) (lf 8265060173910305767468) (lf 7449468971) (lf 7449468971)) (node (lf 936861435992506508) (lf 8191075019440519381000) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121032777) (lf 999917875270238240) (lf 8121032777) (lf 8121032777))) (node (node (lf 3691175955) (lf 954863185889493046) (lf 3691175955) (lf 3691175955)) (node (lf 9076626847213796245654) (lf 9150611981338590085174) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308438262509879316) (lf 909804095509004300) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 991351) (lf 8560199070791429079082) (lf 991351) (lf 991351))) (node (node (lf 2214846487) (lf 123154362794070) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 9150620998433449492552) (lf 14161633475) (lf 14161633475)) (node (lf 14832804045) (lf 909815090625380372) (lf 14832804045) (lf 14832804045)) (node (lf 3326231) (lf 8560226107782356140102) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 4630683653) (lf 4630683653)) (node (lf 3288637449) (lf 8265096193911231774748) (lf 3288637449) (lf 3288637449)) (node (lf 119311039013001) (lf 630578715964833800) (lf 119311039013001) (lf 119311039013001)) (node (lf 1044961022799544484) (lf 8560172038198548529174) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1302667) (lf 123154362793995) (lf 1302667) (lf 1302667)) (node (lf 401455) (lf 8412697176895033917484) (lf 401455) (lf 401455)) (node (lf 14027448519) (lf 8560036922513145774088) (lf 14027448519) (lf 14027448519)) (node (lf 15168258218) (lf 8560081973902582349860) (lf 15168258218) (lf 15168258218))) (node (node (lf 2214764553) (lf 1116992772475125814) (lf 2214764553) (lf 2214764553)) (node (lf 102816351084699) (lf 9150503897146556252218) (lf 102816351084699) (lf 102816351084699)) (node (lf 12618104422856248672278) (lf 6272586616372495335436) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1693419988264583272) (lf 8191291214212866113584) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12819095703) (lf 1117012562409111563) (lf 12819095703) (lf 12819095703)) (node (lf 125907571876035) (lf 8412724216084984234060) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025195727) (lf 1044931877552914452) (lf 123710025195727) (lf 123710025195727)) (lf 3227943))) (node (node (node (lf 1630343) (lf 3375461) (lf 1630343) (lf 1630343)) (node (lf 102816082649251) (lf 8486529180390187106332) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410282221763) (lf 101164196724744) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407277777063) (lf 7010483408616565243930) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288473609) (lf 1035913685262712860) (lf 3288473609) (lf 3288473609)) (node (lf 12550824083) (lf 7527172402059630149686) (lf 12550824083) (lf 12550824083)) (node (lf 5436416017) (lf 1044936277747367944) (lf 5436416017) (lf 5436416017)) (node (lf 7449976913) (lf 972874287675736102) (lf 7449976913) (lf 7449976913))) (node (node (lf 120407194820755) (lf 918844284206678088) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325103) (lf 8412724206189379584058) (lf 12819325103) (lf 12819325103)) (node (lf 12765570287955625001034) (lf 7674638245168773726220) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 7449862207) (lf 999906881764573252) (lf 7449862207) (lf 7449862207))) (node (node (lf 1335331) (lf 1117019160485757030) (lf 1335331) (lf 1335331)) (node (lf 8412634141899923931268) (lf 8486511196778003169364) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025212065) (lf 122060286967828) (lf 123710025212065) (lf 123710025212065)) (lf 3408183)))) (node (node (node (node (lf 155659) (lf 3260743) (lf 155659) (lf 155659)) (node (lf 125905692565667) (lf 8412535038512355262492) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453701) (lf 9150621008329054142554) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778806339) (lf 6494001593950499291158) (lf 6778806339) (lf 6778806339))) (node (node (lf 1400971) (lf 3391859) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 8486340038001930223660) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939107644646129676) (lf 8559964864919107715080) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7047274597) (lf 8560081971703559094304) (lf 7047274597) (lf 7047274597))) (node (node (lf 3422740499) (lf 1116987273641295883) (lf 3422740499) (lf 3422740499)) (node (lf 105015777091735) (lf 1008906378532274230) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107619411) (lf 8560289124092278980616) (lf 6107619411) (lf 6107619411)) (node (lf 13651122103079349665842) (lf 972891879862042662) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 85837127663780156267462668) (lf 1117004866834595916) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5033730115) (lf 1008916274136924232) (lf 5033730115) (lf 5033730115)) (node (lf 6510321741) (lf 999881586956746772) (lf 6510321741) (lf 6510321741)) (node (lf 3260685) (lf 999917877283504190) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335435) (lf 3342673) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 8412616103305648078876) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035271) (lf 792721503199559712) (lf 128107132035271) (lf 128107132035271)) (node (lf 55531981545509) (lf 891813891356016662) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 7526974222789667537028) (lf 3506557) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702699) (lf 954857684774584364) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 828752500516749320) (lf 1695823) (lf 1695823)) (node (lf 136904835899593) (lf 828753601907441700) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5838921751) (lf 981884780365135883) (lf 5838921751) (lf 5838921751)) (node (lf 16711622839) (lf 900822185827434554) (lf 16711622839) (lf 16711622839)) (node (lf 121510599237843) (lf 1044912086343385100) (lf 121510599237843) (lf 121510599237843)) (node (lf 974951) (lf 891813893100847152) (lf 974951) (lf 974951))) (node (node (lf 4228112411) (lf 126452897726550) (lf 4228112411) (lf 4228112411)) (node (lf 46734412128323) (lf 8412670172889455689804) (lf 46734412128323) (lf 46734412128323)) (node (lf 1826911) (lf 1044923081459761172) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 8781695123058330501190) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074117765) (lf 3539291) (lf 11074117765) (lf 11074117765)) (node (lf 1333122667527847972) (lf 981870486714236956) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 7969930299079227113608) (lf 6493884492663606050824) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 61029942616135) (lf 7674755344256643710998) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433735) (lf 837755301658050588) (lf 1433735) (lf 1433735)) (node (lf 11879686289) (lf 8486511174787770613804) (lf 11879686289) (lf 11879686289)) (node (lf 14966972619) (lf 7305703361494888349704) (lf 14966972619) (lf 14966972619)) (node (lf 892973) (lf 1044936279626416164) (lf 892973) (lf 892973))) (node (node (lf 1269787) (lf 954865381221548043) (lf 1269787) (lf 1269787)) (node (lf 102816283967642) (lf 8412670162993851039802) (lf 102816283967642) (lf 102816283967642)) (node (lf 136903762026697) (lf 7010483400919983849484) (lf 136903762026697) (lf 136903762026697)) (node (lf 141303956054201) (lf 8560289146082511536176) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6509830175) (lf 1035951068658057312) (lf 6509830175) (lf 6509830175)) (node (lf 117111747322053) (lf 9150611993433217990732) (lf 117111747322053) (lf 117111747322053)) (node (lf 123160269373598) (lf 14497021972) (lf 123160269373598) (lf 123160269373598)) (lf 3424553))) (node (node (node (lf 4899086345) (lf 3506533) (lf 4899086345) (lf 4899086345)) (node (lf 6862972516324592599178) (lf 7379517379178834346028) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698537163) (lf 909801896485748744) (lf 14698537163) (lf 14698537163)) (node (lf 131407143526599) (lf 828753601236353050) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5436219409) (lf 1116978478823964700) (lf 5436219409) (lf 5436219409)) (node (lf 1458340) (lf 8265042165009354391606) (lf 1458340) (lf 1458340)) (node (lf 123709085573325) (lf 8560145008904202862600) (lf 123709085573325) (lf 123709085573325)) (node (lf 7315726417) (lf 882806693175001126) (lf 7315726417) (lf 7315726417))) (node (node (lf 8043492070650799079562) (lf 109960223178824) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819308705) (lf 9150611983537613340730) (lf 12819308705) (lf 12819308705)) (node (lf 12765570287405265141786) (lf 999900281742016524) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17249018081) (lf 999907981276201030) (lf 17249018081) (lf 17249018081))) (node (node (lf 3422871587) (lf 6862963500321660567580) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 9150621005030519259220) (lf 1630279) (lf 1630279)) (node (lf 123710025113761) (lf 6493947550754970746902) (lf 123710025113761) (lf 123710025113761)) (lf 3391803)))) (node (node (node (node (lf 548883) (lf 3162443) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 7527109337371195686940) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453641) (lf 9150621013826612281444) (lf 44535120453641) (lf 44535120453641)) (node (lf 13060754226330580041762) (lf 972868789043773462) (lf 13060754226330580041762) (lf 13060754226330580041762))) (node (node (lf 80999653353768227677749252) (lf 3424633) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96768634421388) (lf 8043681230626878980140) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912724082829) (lf 6051252706886319079432) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121032807) (lf 118759605141536) (lf 8121032807) (lf 8121032807))) (node (node (lf 14161207443) (lf 900819985864507399) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841239) (lf 8265123229802647207990) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295916691) (lf 738667307118788620) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 1071975469710950438) (lf 1859795) (lf 1859795))) (node (node (lf 121506840682637) (lf 981901276059746388) (lf 121506840682637) (lf 121506840682637)) (node (lf 6644359235) (lf 8412697192288196706376) (lf 6644359235) (lf 6644359235)) (node (lf 6241755165) (lf 855768595756695572) (lf 6241755165) (lf 6241755165)) (node (lf 3211535) (lf 8560181070686570725444) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597603) (lf 3473749) (lf 1597603) (lf 1597603)) (node (lf 1035927981531652230) (lf 918820091662532636) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128106595147913) (lf 999895882152001584) (lf 128106595147913) (lf 128106595147913)) (node (lf 107598678058756990325784612) (lf 1044936278686892054) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 253969) (lf 3408255) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 8486457131592242069548) (lf 11745452199) (lf 11745452199)) (node (lf 7449747535) (lf 8560027915313891016712) (lf 7449747535) (lf 7449747535)) (node (lf 136355080093896) (lf 8191102056431446442020) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 819742003734659206) (lf 1008906381418037302) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576050203) (lf 8486403096093294919738) (lf 34638576050203) (lf 34638576050203)) (node (lf 120960776315090) (lf 828744804203675660) (lf 120960776315090) (lf 120960776315090)) (node (lf 7986798647) (lf 1044936280431722544) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375858207) (lf 136347495612427) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 1008918473160179788) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690001951) (lf 792724797103849492) (lf 53332690001951) (lf 53332690001951)) (node (lf 3391773) (lf 999917878491463760) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3375457) (lf 1105927) (lf 1105927)) (node (lf 32438613270563) (lf 1116978477548617756) (lf 32438613270563) (lf 32438613270563)) (node (lf 8560262142083443753096) (lf 972854494452875272) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 61029808136231) (lf 999917874599149590) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695919) (lf 918820094950866972) (lf 1695919) (lf 1695919)) (node (lf 1499315) (lf 9150620983040286703660) (lf 1499315) (lf 1499315)) (node (lf 16040845519) (lf 8560081958509419560968) (lf 16040845519) (lf 16040845519)) (node (lf 1957999) (lf 999917875538673700) (lf 1957999) (lf 1957999))) (node (node (lf 85232590957989897410068490) (lf 1008908577555300363) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1423171021246398492) (lf 1008908577555529786) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 136354476007636) (lf 8560027917512914272268) (lf 136354476007636) (lf 136354476007636)) (node (lf 1153058410315055288) (lf 936853188446388286) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10805829789) (lf 1117015860944044043) (lf 10805829789) (lf 10805829789)) (node (lf 117111478853765) (lf 1026937269984608340) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843297) (lf 118760409694228) (lf 1843297) (lf 1843297)) (lf 3244331))) (node (node (node (lf 900799099506311300) (lf 3424615) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 33538124898341) (lf 8043600165833586163756) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535388921925) (lf 1044909887320129544) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805726941351) (lf 882806692369694746) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14026940557) (lf 900814492534374444) (lf 14026940557) (lf 14026940557)) (node (lf 30239992635415) (lf 7822338321638029361206) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709085556881) (lf 972885280778911752) (lf 123709085556881) (lf 123709085556881)) (node (lf 1657385143260479536) (lf 118759605190694) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1286173) (lf 1026930675532202056) (lf 1286173) (lf 1286173)) (node (lf 17248542881) (lf 8043699260418551283784) (lf 17248542881) (lf 17248542881)) (node (lf 122610245001371) (lf 972891878117212172) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 118761215950928) (lf 3195139) (lf 3195139))) (node (node (lf 12013838499) (lf 774704903586414620) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 1117012562409111638) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345441489) (lf 7674539171474529533974) (lf 141302345441489) (lf 141302345441489)) (lf 3178813)))) (node (node (node (node (lf 1138821) (lf 3375437) (lf 1138821) (lf 1138821)) (node (lf 3691307043) (lf 8264979100320919928860) (lf 3691307043) (lf 3691307043)) (node (lf 57729259970569) (lf 675616917771436044) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369789603) (lf 828759098526138390) (lf 15369789603) (lf 15369789603))) (node (node (lf 95118293082253) (lf 3539321) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228259887) (lf 9150485875051465343020) (lf 4228259887) (lf 4228259887)) (node (lf 121510062301381) (lf 7231844327605877866504) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121032805) (lf 8191210140623480274976) (lf 8121032805) (lf 8121032805))) (node (node (lf 5704425491) (lf 918834388602028086) (lf 5704425491) (lf 5704425491)) (node (lf 135801968320663) (lf 8412724203990356328502) (lf 135801968320663) (lf 135801968320663)) (node (lf 1744981) (lf 101164465160204) (lf 1744981) (lf 1744981)) (node (lf 991349) (lf 8560081977201117233194) (lf 991349) (lf 991349))) (node (node (lf 120956816408716) (lf 1117009264881107028) (lf 120956816408716) (lf 120956816408716)) (node (lf 15235326147) (lf 8486511190180933402696) (lf 15235326147) (lf 15235326147)) (node (lf 14832853149) (lf 792721498568917012) (lf 14832853149) (lf 14832853149)) (node (lf 3326223) (lf 7674755370644922777670) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 1409359877) (lf 1409359877)) (node (lf 7046750245) (lf 8486421093999130017820) (lf 7046750245) (lf 7046750245)) (node (lf 128107668906181) (lf 999913474338046032) (lf 128107668906181) (lf 128107668906181)) (node (lf 125909316706469) (lf 8191210135125922136086) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1187975) (lf 3539327) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 1026915279752052780) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 7305658325498614562824) (lf 6375989319) (lf 6375989319)) (node (lf 15235375275) (lf 828759099465662500) (lf 15235375275) (lf 15235375275))) (node (node (lf 819742003734659206) (lf 1035927978913873974) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11584834533905444192282) (lf 8043699252721969889338) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 47834326425623) (lf 8191029985643268849676) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781943) (lf 972886382974910512) (lf 16577781943) (lf 16577781943))) (node (node (lf 14966595743) (lf 1026940568519524363) (lf 14966595743) (lf 14966595743)) (node (lf 97926090784102505085681668) (lf 8265123241897275113548) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6376087631) (lf 118758396182548) (lf 6376087631) (lf 6376087631)) (node (lf 3178785) (lf 1044957173837004894) (lf 3178785) (lf 3178785)))) (node (node (node (lf 581639) (lf 3490145) (lf 581639) (lf 581639)) (node (lf 11745468587) (lf 9150566931048665137180) (lf 11745468587) (lf 11745468587)) (node (lf 12175256455500821782538) (lf 720650709317615624) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 128108608643271) (lf 8781695096670051434518) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 2214731789) (lf 85770967367708) (lf 2214731789) (lf 2214731789)) (node (lf 12550856883) (lf 8043618185729653817398) (lf 12550856883) (lf 12550856883)) (node (lf 5436448841) (lf 909828288926007304) (lf 5436448841) (lf 5436448841)) (node (lf 16040911055) (lf 828755801064947750) (lf 16040911055) (lf 16040911055))) (node (node (lf 102814874558611) (lf 1116994970222804999) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228309039) (lf 8265123232001670463546) (lf 4228309039) (lf 4228309039)) (node (lf 1794139) (lf 8560036924712169029644) (lf 1794139) (lf 1794139)) (node (lf 761917) (lf 1071961177267748926) (lf 761917) (lf 761917))) (node (node (lf 123705863938193) (lf 1035953267949748324) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840311429) (lf 8412697198885266473044) (lf 125907840311429) (lf 125907840311429)) (node (lf 12986944728738600452128) (lf 1044943972181000212) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3457325))) (node (node (node (lf 109960827576452) (lf 3375473) (lf 109960827576452) (lf 109960827576452)) (node (lf 90673421238059478307651620) (lf 9150404810258172526636) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132727140421) (lf 6124994647185017716744) (lf 51132727140421) (lf 51132727140421)) (node (lf 9076870068535266394278) (lf 6125057710773940551712) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879587985) (lf 954857684640038923) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578662) (lf 8486421108292781178934) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 941365585509941392) (lf 8560181037701221892104) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958547) (lf 972881984257245222) (lf 958547) (lf 958547))) (node (node (lf 15944730714125) (lf 954875280248963148) (lf 15944730714125) (lf 15944730714125)) (node (lf 17248428193) (lf 9150503904843137646664) (lf 17248428193) (lf 17248428193)) (node (lf 990912328639266970) (lf 693636807732150292) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3449251) (lf 122060287705182) (lf 3449251) (lf 3449251))) (node (node (lf 15235080355) (lf 8486276978811053899804) (lf 15235080355) (lf 15235080355)) (node (lf 127007083520195) (lf 1035953265466703958) (lf 127007083520195) (lf 127007083520195)) (node (lf 9445746397716005191888) (lf 7231844335302459260950) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3547567))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 286725) (lf 286725)) (node (lf 6778363941) (lf 7822239228152575868956) (lf 6778363941) (lf 6778363941)) (node (lf 1035941177416278150) (lf 9150593986731289870426) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9445746396616225063072) (lf 8560009908611962896406) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 614411) (lf 3506545) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 8043618180232095678508) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344237589254090412032012) (lf 7674521149379438624776) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1908841) (lf 828753601639006240) (lf 1908841) (lf 1908841))) (node (node (lf 1543675923) (lf 1026915279751708683) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 8486457137089800208438) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839167571) (lf 999917873659625480) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 8191246172719034187814) (lf 811091) (lf 811091))) (node (node (lf 33537050976269) (lf 1008918476045942860) (lf 33537050976269) (lf 33537050976269)) (node (lf 140749837828256) (lf 8486457146985404858440) (lf 140749837828256) (lf 140749837828256)) (node (lf 6241869901) (lf 101165136265236) (lf 6241869901) (lf 6241869901)) (node (lf 3178765) (lf 1071984267011932264) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335431) (lf 3178833) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 7822320292945868685340) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147973) (lf 114357061681172) (lf 128106595147973) (lf 128106595147973)) (node (lf 1859747) (lf 8560081966206000955414) (lf 1859747) (lf 1859747))) (node (node (lf 112711552835717) (lf 3416479) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243495) (lf 8412634126500250615852) (lf 4228243495) (lf 4228243495)) (node (lf 990906280989769868) (lf 8560009900915381501960) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136904835916005) (lf 1044953871544025120) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5838659603) (lf 100064618528822) (lf 5838659603) (lf 5838659603)) (node (lf 9076653869361651826838) (lf 9150620988537844842550) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544308434414017740820) (lf 936825693675880460) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121147495) (lf 999917875941326890) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228128799) (lf 123154631229526) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 954875276960628812) (lf 15235375299) (lf 15235375299)) (node (lf 14832803997) (lf 936836688792256532) (lf 14832803997) (lf 14832803997)) (node (lf 3490073) (lf 1044953874094161990) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9463472261) (lf 3440987) (lf 9463472261) (lf 9463472261)) (node (lf 7046832165) (lf 8412670146501176623132) (lf 7046832165) (lf 7046832165)) (node (lf 128107132035209) (lf 5534653800828964536328) (lf 128107132035209) (lf 128107132035209)) (node (lf 125909249589412) (lf 972886381230080022) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1433739) (lf 126452897726475) (lf 1433739) (lf 1433739)) (node (lf 401453) (lf 8486484153190006341676) (lf 401453) (lf 401453)) (node (lf 14966989007) (lf 972870987127537672) (lf 14966989007) (lf 14966989007)) (node (lf 130857051963562) (lf 855785095276511268) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 153933775552532) (lf 900822189384204346) (lf 153933775552532) (lf 153933775552532)) (node (lf 104466155454634) (lf 954865381355978810) (lf 104466155454634) (lf 104466155454634)) (node (lf 12618104419007622332438) (lf 7010456379322219577356) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 206716307161204) (lf 999917876343980080) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14966579351) (lf 1117012563684425818) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289283) (lf 8486511192379956658252) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025195679) (lf 104465953177620) (lf 123710025195679) (lf 123710025195679)) (lf 3260711))) (node (node (node (lf 1122313) (lf 3391845) (lf 1122313) (lf 1122313)) (node (lf 11745452195) (lf 9150611967044938924060) (lf 11745452195) (lf 11745452195)) (node (lf 13758980291) (lf 855758700151996424) (lf 13758980291) (lf 13758980291)) (node (lf 135805324288199) (lf 8191075029336124031002) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5435957257) (lf 1035913683047514123) (lf 5435957257) (lf 5435957257)) (node (lf 12416606373) (lf 7822320307239519846454) (lf 12416606373) (lf 12416606373)) (node (lf 6510223377) (lf 1071957875511640072) (lf 6510223377) (lf 6510223377)) (node (lf 7449944145) (lf 8191147093527231856678) (lf 7449944145) (lf 7449944145))) (node (node (lf 120409073901723) (lf 918844280247222283) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325087) (lf 8486511182484352008250) (lf 12819325087) (lf 12819325087)) (node (lf 12765570287955625000986) (lf 972874285930905612) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 210014640652382) (lf 1071964475802632260) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 2617548835) (lf 1117019159478976523) (lf 2617548835) (lf 2617548835)) (node (lf 8412670170696942895236) (lf 9150593983432754987092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123710025179345) (lf 127557845188628) (lf 123710025179345) (lf 123710025179345)) (lf 3424567)))) (node (node (node (node (lf 286731) (lf 3293511) (lf 286731) (lf 286731)) (node (lf 15369281699) (lf 8486322014807327686684) (lf 15369281699) (lf 15369281699)) (node (lf 57729259987013) (lf 8486529217773582450784) (lf 57729259987013) (lf 57729259987013)) (node (lf 6778806307) (lf 828753600967917590) (lf 6778806307) (lf 6778806307))) (node (node (lf 1663115) (lf 3252619) (lf 1663115) (lf 1663115)) (node (lf 96768634470564) (lf 9150422824656682041388) (lf 96768634470564) (lf 96768634470564)) (node (lf 100344827939109294114897932) (lf 6051225685288554807304) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8121032807) (lf 882806692772347936) (lf 8121032807) (lf 8121032807))) (node (node (lf 5570224147) (lf 1116987274916986924) (lf 5570224147) (lf 5570224147)) (node (lf 101717107859607) (lf 1026920777310191670) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839151123) (lf 675616911396077580) (lf 5839151123) (lf 5839151123)) (node (lf 2023651) (lf 8560226090190170095654) (lf 2023651) (lf 2023651))) (node (node (lf 85837127663781805736230924) (lf 1117004865827602443) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5570601027) (lf 1026930672914841672) (lf 5570601027) (lf 5570601027)) (node (lf 6510321693) (lf 1044917583901540372) (lf 6510321693) (lf 6510321693)) (node (lf 3293453) (lf 1044953873557291070) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3375445) (lf 1597579) (lf 1597579)) (node (lf 819750800901554310) (lf 8486403079600620503068) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912455614601) (lf 936836691275677728) (lf 114912455614601) (lf 114912455614601)) (node (lf 57731139018789) (lf 936849887629803542) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7527046280383705464964) (lf 3539325) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 8043735273822407524396) (lf 11879702695) (lf 11879702695)) (node (lf 5436465227) (lf 7674584199774221926408) (lf 5436465227) (lf 5436465227)) (node (lf 1117020816129425608) (lf 7305658340891777351716) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 47832446984211) (lf 981884783653765174) (lf 47832446984211) (lf 47832446984211)) (node (lf 2039993) (lf 8043681238323460374586) (lf 2039993) (lf 2039993)) (node (lf 119311307530437) (lf 1071933684510261260) (lf 119311307530437) (lf 119311307530437)) (node (lf 974935) (lf 936849889374634032) (lf 974935) (lf 974935))) (node (node (lf 6375596059) (lf 126450683002891) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021443) (lf 8486457149184428113996) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690034775) (lf 747687700647411732) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277083) (lf 8191291228506517274698) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221601413) (lf 3211615) (lf 13221601413) (lf 13221601413)) (node (lf 1333122666856742920) (lf 1008892084881113116) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 8560226109437932765320) (lf 7231754255613330292744) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 61029942616103) (lf 972891878788300822) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695879) (lf 837755301926486044) (lf 1695879) (lf 1695879)) (node (lf 97318457409680) (lf 9150593961442522431532) (lf 97318457409680) (lf 97318457409680)) (node (lf 16040714443) (lf 7674638242969750470664) (lf 16040714443) (lf 16040714443)) (node (lf 7315693645) (lf 972881984123027492) (lf 7315693645) (lf 7315693645))) (node (node (lf 50031738724379) (lf 102263641784378) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124077) (lf 8486457139288823463994) (lf 4094124077) (lf 4094124077)) (node (lf 136904298930377) (lf 7453205258689818394636) (lf 136904298930377) (lf 136904298930377)) (node (lf 136904835801273) (lf 882809992917844030) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6509830173) (lf 1035951066443415563) (lf 6509830173) (lf 6509830173)) (node (lf 125907840344261) (lf 9150621000632472748108) (lf 125907840344261) (lf 125907840344261)) (node (lf 1008928926708908190) (lf 122058139484180) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3457321))) (node (node (node (lf 598025) (lf 3539301) (lf 598025) (lf 598025)) (node (lf 1417261) (lf 7527091331768779194412) (lf 1417261) (lf 1417261)) (node (lf 14698504387) (lf 936823494652624904) (lf 14698504387) (lf 14698504387)) (node (lf 131407143526567) (lf 8560036932408750424090) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9731940489) (lf 819749699241558060) (lf 9731940489) (lf 9731940489)) (node (lf 1507492) (lf 8412616117599299239990) (lf 1507492) (lf 1507492)) (node (lf 123709085573321) (lf 7305793433487435923464) (lf 123709085573321) (lf 123709085573321)) (node (lf 7315529777) (lf 891813892429758502) (lf 7315529777) (lf 7315529777))) (node (node (lf 8043618172539944263818) (lf 981894675969933323) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17248542905) (lf 9150620990736868098106) (lf 17248542905) (lf 17248542905)) (node (lf 122610379350171) (lf 1044936278015803404) (lf 122610379350171) (lf 122610379350171)) (node (lf 2105593) (lf 1071965575314260038) (lf 2105593) (lf 2105593))) (node (node (lf 6644097059) (lf 7379472334386467536924) (lf 6644097059) (lf 6644097059)) (node (lf 56630687899719) (lf 1008926169741606998) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709890961617) (lf 828747003898052630) (lf 123709890961617) (lf 123709890961617)) (lf 3440955)))) (node (node (node (node (lf 548899) (lf 3195211) (lf 548899) (lf 548899)) (node (lf 15369281669) (lf 7822257242551085383708) (lf 15369281669) (lf 15369281669)) (node (lf 57729259986953) (lf 74774642589704) (lf 57729259986953) (lf 57729259986953)) (node (lf 15504023779) (lf 8191102048734865047574) (lf 15504023779) (lf 15504023779))) (node (node (lf 81000833945388945089052676) (lf 3449251) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 8265042159511796252716) (lf 1433647) (lf 1433647)) (node (lf 121509793849541) (lf 6125039683181291503624) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121032805) (lf 999900283084193824) (lf 8121032805) (lf 8121032805))) (node (node (lf 12013756563) (lf 900819990092513334) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 8412697182392592056374) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698569923) (lf 747674506507747340) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 8560289140584953397286) (lf 1859763) (lf 1859763))) (node (node (lf 87971467575436) (lf 1026937272601968724) (lf 87971467575436) (lf 87971467575436)) (node (lf 13356277955) (lf 8486484168583169130568) (lf 13356277955) (lf 13356277955)) (node (lf 15101305051) (lf 738678302235164692) (lf 15101305051) (lf 15101305051)) (node (lf 3244303) (lf 972891881875308612) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 8043699236229295472668) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311039013061) (lf 122058139672670) (lf 119311039013061) (lf 119311039013061)) (node (lf 107598678076771388835266596) (lf 1071957876451164182) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 647215) (lf 3441023) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 9150539918246993887276) (lf 12819226795) (lf 12819226795)) (node (lf 5302214727) (lf 6494001586253917896712) (lf 5302214727) (lf 5302214727)) (node (lf 136355080077512) (lf 8560036937906308562980) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 86871553228934) (lf 1026920779659116598) (lf 86871553228934) (lf 86871553228934)) (node (lf 11584834534455804051498) (lf 9150485882748046737466) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 118761551708356) (lf 7231799293808627335180) (lf 118761551708356) (lf 118761551708356)) (node (lf 7986667575) (lf 1071957878195994672) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805829787) (lf 136348770959446) (lf 10805829787) (lf 10805829787)) (node (lf 46734412128261) (lf 1026932871938097228) (lf 46734412128261) (lf 46734412128261)) (node (lf 6510338127) (lf 101166210138132) (lf 6510338127) (lf 6510338127)) (node (lf 3440925) (lf 1044953874765250640) (lf 3440925) (lf 3440925)))) (node (node (node (lf 73735) (lf 3408225) (lf 73735) (lf 73735)) (node (lf 90067113590792198824411146) (lf 8265123215508996046876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663051) (lf 8559919828922833928200) (lf 1663051) (lf 1663051)) (node (lf 65427854647335) (lf 1044953870872936470) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 7600842271574581133446) (lf 918820090991050763) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1532083) (lf 7379535399074901999670) (lf 1532083) (lf 1532083)) (node (lf 1712209) (lf 855785093397463048) (lf 1712209) (lf 1712209)) (node (lf 909415) (lf 1044953871812460580) (lf 909415) (lf 909415))) (node (node (lf 87421711769747) (lf 1026922976333217799) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564735) (lf 1026922976333447226) (lf 1564735) (lf 1564735)) (node (lf 136354006204616) (lf 6494001588452941152268) (lf 136354006204616) (lf 136354006204616)) (node (lf 1121531562716496056) (lf 118760007991358) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 123705863954589) (lf 1117015862219309152) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907571875973) (lf 1035944469373567060) (lf 125907571875973) (lf 125907571875973)) (node (lf 53332689952801) (lf 1044942872669356052) (lf 53332689952801) (lf 53332689952801)) (lf 3309867))) (node (node (node (lf 900799099506311300) (lf 3457383) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 24741897609229) (lf 8264961094718503436332) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 1071931485487005704) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407143297191) (lf 936849887898239002) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805715081) (lf 900814488306286603) (lf 10805715081) (lf 10805715081)) (node (lf 34638307581975) (lf 8043699250522946633782) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085524113) (lf 8560172030501967134728) (lf 123709085524113) (lf 123709085524113)) (node (lf 1657385143260282928) (lf 999900283486847014) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 18143888236565) (lf 1035937874518523976) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416589985) (lf 8265060189303468556360) (lf 12416589985) (lf 12416589985)) (node (lf 999920078253867210) (lf 8560226075896518934540) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227907) (lf 999913478834339920) (lf 3227907) (lf 3227907))) (node (node (lf 15235063971) (lf 8043555121041219354652) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768226848774) (lf 1026943867054456918) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123709622460577) (lf 8191048005539336503318) (lf 123709622460577) (lf 123709622460577)) (lf 3309885)))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 1204357) (lf 1204357)) (node (lf 6912532515) (lf 8412553052910864777244) (lf 6912532515) (lf 6912532515)) (node (lf 57729796874249) (lf 720652914045222924) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892579) (lf 7231916392896497319958) (lf 1892579) (lf 1892579))) (node (node (lf 112710479126669) (lf 3187075) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449485359) (lf 7822338316140471222316) (lf 7449485359) (lf 7449485359)) (node (lf 121510062301325) (lf 7305631303900850290696) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121032777) (lf 972886381901168672) (lf 8121032777) (lf 8121032777))) (node (node (lf 5704491029) (lf 918834388870463542) (lf 5704491029) (lf 5704491029)) (node (lf 7010591510958326464662) (lf 8486511180285328752694) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 46734814781461) (lf 855760899175251980) (lf 46734814781461) (lf 46734814781461)) (node (lf 958565) (lf 936849888971980842) (lf 958565) (lf 958565))) (node (node (lf 120957017759884) (lf 1117009263874179083) (lf 120957017759884) (lf 120957017759884)) (node (lf 13624729795) (lf 9150593976835685220424) (lf 13624729795) (lf 13624729795)) (node (lf 15101305045) (lf 101165807435796) (lf 15101305045) (lf 15101305045)) (node (lf 3227927) (lf 8191264204709729747014) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630585349) (lf 3473751) (lf 4630585349) (lf 4630585349)) (node (lf 3288653833) (lf 9150503880653881835548) (lf 3288653833) (lf 3288653833)) (node (lf 119310502109321) (lf 1071971068376105040) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108474179749) (lf 7453367393773962166294) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1302673) (lf 100064618266635) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 1035922479141011500) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 7674593206973476683784) (lf 7449731143) (lf 7449731143)) (node (lf 15973761226) (lf 7305703376888051138596) (lf 15973761226) (lf 15973761226))) (node (node (lf 2214780949) (lf 1035927976698888203) (lf 2214780949) (lf 2214780949)) (node (lf 105015911276715) (lf 8265060181606887161914) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232641372183) (lf 8559964867118130970636) (lf 52232641372183) (lf 52232641372183)) (node (lf 136356019617974) (lf 8560181059691454447664) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 10671579287) (lf 1026940571136852058) (lf 10671579287) (lf 10671579287)) (node (lf 97926681079912863791333380) (lf 8412697194487219961932) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6376054863) (lf 1044926379994693652) (lf 6376054863) (lf 6376054863)) (node (lf 3293473) (lf 1071978771601277022) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1122439) (lf 3514795) (lf 1122439) (lf 1122439)) (node (lf 102815948431523) (lf 8412724189696705167388) (lf 102815948431523) (lf 102815948431523)) (node (lf 12175256455500754599946) (lf 738665108095533064) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 128108608643239) (lf 6125039693076896153626) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 3288473613) (lf 1008892087498440732) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 8264979114614571089974) (lf 12282388643) (lf 12282388643)) (node (lf 6510223437) (lf 936849886690279432) (lf 6510223437) (lf 6510223437)) (node (lf 16040911023) (lf 828759099599880230) (lf 16040911023) (lf 16040911023))) (node (node (lf 120407060603027) (lf 1116994971229945914) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228309023) (lf 8412697184591615311930) (lf 4228309023) (lf 4228309023)) (node (lf 52233044189211) (lf 972870987395973132) (lf 52233044189211) (lf 52233044189211)) (node (lf 1711431637323710524) (lf 891820490707484740) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 15100813469) (lf 1117018060974129252) (lf 15100813469) (lf 15100813469)) (node (lf 125908377182341) (lf 8486484175180238897236) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585320401323032608) (lf 936859778536783892) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3506477))) (node (node (node (lf 1138699) (lf 3408241) (lf 1138699) (lf 1138699)) (node (lf 90673421184014633310388236) (lf 7379535393577343860780) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388872717) (lf 6493929528659879837704) (lf 44535388872717) (lf 44535388872717)) (node (lf 8781695141208057757862) (lf 6493992592248802672672) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14027071633) (lf 94567060389932) (lf 14027071633) (lf 14027071633)) (node (lf 11437512784544503578646) (lf 9150503894947532996662) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1008921229322190992) (lf 7674755336560062316552) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958515) (lf 8560145025396877279270) (lf 958515) (lf 958515))) (node (node (lf 18143888187405) (lf 954875276826345483) (lf 18143888187405) (lf 18143888187405)) (node (lf 104465954111648) (lf 954873077937373256) (lf 104465954111648) (lf 104465954111648)) (node (lf 999919527894007962) (lf 720658405899026452) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3482023) (lf 127557845844072) (lf 3482023) (lf 3482023))) (node (node (lf 12013887651) (lf 9150359765465805717532) (lf 12013887651) (lf 12013887651)) (node (lf 127007486189767) (lf 1117018059967332438) (lf 127007486189767) (lf 127007486189767)) (node (lf 8302034753247350751392) (lf 7305631311597431685142) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3178821))))) (node (node (node (node (node (lf 548869) (lf 3211591) (lf 548869) (lf 548869)) (node (lf 6778298373) (lf 8043600157037493141532) (lf 6778298373) (lf 6778298373)) (node (lf 1035941177349128326) (lf 8486529214475047567450) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859683) (lf 828752501456273430) (lf 1859683) (lf 1859683))) (node (node (lf 1155211) (lf 3539313) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 8264979109117012951084) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827885064449117683724) (lf 972859992011096072) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7047274597) (lf 8560036935707285307424) (lf 7047274597) (lf 7047274597))) (node (node (lf 1812111379) (lf 1035922479140667403) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957911) (lf 9150539923744552026166) (lf 101717107957911) (lf 101717107957911)) (node (lf 6107603027) (lf 1044953869933412360) (lf 6107603027) (lf 6107603027)) (node (lf 811059) (lf 8560181054193896308774) (lf 811059) (lf 811059))) (node (node (lf 85837127663781805736280084) (lf 1035940073541779532) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1597507) (lf 9150539933640156676168) (lf 1597507) (lf 1597507)) (node (lf 6241869853) (lf 936831191234035732) (lf 6241869853) (lf 6241869853)) (node (lf 3195149) (lf 972886383914434622) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597575) (lf 3211601) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 8043681221830785957916) (lf 127005338427555) (lf 127005338427555)) (node (lf 110514274869385) (lf 936833392740794394) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876069) (lf 855785094336987158) (lf 1876069) (lf 1876069))) (node (node (lf 112711552966797) (lf 3441021) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468967) (lf 8486421102795223040044) (lf 7449468967) (lf 7449468967)) (node (lf 990904631520952460) (lf 6125057697579801018376) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 128108608659657) (lf 1071975469308297248) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 3691241495) (lf 100061329932299) (lf 3691241495) (lf 3691241495)) (node (lf 1515703) (lf 7527172404258653405242) (lf 1515703) (lf 1515703)) (node (lf 102762974726246480931749908) (lf 118756651204620) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147479) (lf 1044953872215113770) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375612447) (lf 125353654517846) (lf 6375612447) (lf 6375612447)) (node (lf 8338874188302428700867) (lf 8043735291414593568844) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832738461) (lf 118757993480212) (lf 14832738461) (lf 14832738461)) (node (lf 3522841) (lf 8560289158177139441734) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074084997) (lf 3473755) (lf 11074084997) (lf 11074084997)) (node (lf 7046733833) (lf 8486457122796149047324) (lf 7046733833) (lf 7046733833)) (node (lf 128107668906121) (lf 5903588682303826657288) (lf 128107668906121) (lf 128107668906121)) (node (lf 127558718357668) (lf 8191246163922941165590) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 1695883) (lf 819740903148535836) (lf 1695883) (lf 1695883)) (node (lf 401425) (lf 9150566939844758159404) (lf 401425) (lf 401425)) (node (lf 16040730831) (lf 828759097586614280) (lf 16040730831) (lf 16040730831)) (node (lf 893029) (lf 936849888569327652) (lf 893029) (lf 893029))) (node (node (lf 153933104447496) (lf 918836587893719098) (lf 153933104447496) (lf 153933104447496)) (node (lf 104466155454618) (lf 8043735281518988918842) (lf 104466155454618) (lf 104466155454618)) (node (lf 123709622493385) (lf 6272613637970259607564) (lf 123709622493385) (lf 123709622493385)) (node (lf 136905775456473) (lf 1044953872617766960) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14966841503) (lf 1026943869403299936) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311491) (lf 9150593979034708475980) (lf 125907840311491) (lf 125907840311491)) (node (lf 123160269373646) (lf 108863999754260) (lf 123160269373646) (lf 123160269373646)) (lf 3309863))) (node (node (node (lf 73733) (lf 3424613) (lf 73733) (lf 73733)) (node (lf 12550791339) (lf 9150620974244193681436) (lf 12550791339) (lf 12550791339)) (node (lf 14698520779) (lf 882780298318872584) (lf 14698520779) (lf 14698520779)) (node (lf 135805324288167) (lf 6272631660065350516762) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3288604689) (lf 1116978478555529244) (lf 3288604689) (lf 3288604689)) (node (lf 12349489316) (lf 900819986804178998) (lf 12349489316) (lf 12349489316)) (node (lf 101553310987325458780586000) (lf 7305766411889671651336) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449944113) (lf 8560081975002093977638) (lf 7449944113) (lf 7449944113))) (node (node (lf 120409073868947) (lf 954873081225707592) (lf 120409073868947) (lf 120409073868947)) (node (lf 860289795624386718) (lf 9150593969139103825978) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 12765570287955624935450) (lf 8560081960708442816524) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 210014640652350) (lf 936857586492899398) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 2885984291) (lf 1117019160754192486) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 8486529211176512684116) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025179297) (lf 5903651740395191353366) (lf 123710025179297) (lf 123710025179297)) (lf 3522871)))) (node (node (node (node (lf 548875) (lf 3342663) (lf 548875) (lf 548875)) (node (lf 11611185285) (lf 9150404801462079504412) (lf 11611185285) (lf 11611185285)) (node (lf 40136939708425) (lf 9150612004428334268512) (lf 40136939708425) (lf 40136939708425)) (node (lf 6913024067) (lf 7231871356900223533078) (lf 6913024067) (lf 6913024067))) (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 96768634470540) (lf 7527172396562072010796) (lf 96768634470540) (lf 96768634470540)) (node (lf 114912724082885) (lf 828747002958528520) (lf 114912724082885) (lf 114912724082885)) (node (lf 7047274569) (lf 891813892027105312) (lf 7047274569) (lf 7047274569))) (node (node (lf 10403111059) (lf 837769595309211702) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669479) (lf 1035927976699150390) (lf 135802102669479) (lf 135802102669479)) (node (lf 14698586323) (lf 693631310173995020) (lf 14698586323) (lf 14698586323)) (node (lf 2023635) (lf 999917875672891430) (lf 2023635) (lf 2023635))) (node (node (lf 88521223397517) (lf 1117004867103031372) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 1117002666804428872) (lf 5033746499) (lf 5033746499)) (node (lf 6241820749) (lf 747682203089190932) (lf 6241820749) (lf 6241820749)) (node (lf 3326221) (lf 7674737355146901635140) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3391829) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 9150485866255372320796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107668906183) (lf 999887086058979360) (lf 128107668906183) (lf 128107668906183)) (node (lf 107598678076773038304280644) (lf 118759605059606) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 7527046286980976582794) (lf 3359103) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819243183) (lf 8265096202707324796972) (lf 12819243183) (lf 12819243183)) (node (lf 5436465223) (lf 972867688592605192) (lf 5436465223) (lf 5436465223)) (node (lf 136355080093924) (lf 7674593222366639472676) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 84023517546408279781031942) (lf 1008906381149601846) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1531963) (lf 8265042167208377647162) (lf 1531963) (lf 1531963)) (node (lf 121510599237829) (lf 5682272791614206427148) (lf 121510599237829) (lf 121510599237829)) (node (lf 974903) (lf 118759605272624) (lf 974903) (lf 974903))) (node (node (lf 4228112407) (lf 126453166162006) (lf 4228112407) (lf 4228112407)) (node (lf 46734412161093) (lf 9150539935839179931724) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338139) (lf 792723697592205332) (lf 6510338139) (lf 6510338139)) (node (lf 3293467) (lf 999917878088810570) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221798021) (lf 3244383) (lf 13221798021) (lf 13221798021)) (node (lf 1333122667527831560) (lf 1026906483659030556) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 8560262138234951729288) (lf 7453115184498247565320) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 57731273252903) (lf 8191291199919214952470) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1433759) (lf 900805696441352220) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 8486529189186280128556) (lf 1466419) (lf 1466419)) (node (lf 14966972615) (lf 972874285662470152) (lf 14966972615) (lf 14966972615)) (node (lf 7315693613) (lf 972891879727824932) (lf 7315693613) (lf 7315693613))) (node (node (lf 85231410240267290920763402) (lf 1008908577555300359) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094124061) (lf 9150539925943575281722) (lf 4094124061) (lf 4094124061)) (node (lf 1117015867454554312) (lf 8191075021639542636556) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1153058410315186392) (lf 891817192172601406) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 6509830161) (lf 1117015860944044039) (lf 6509830161) (lf 6509830161)) (node (lf 112713432342661) (lf 981901273039814740) (lf 112713432342661) (lf 112713432342661)) (node (lf 123160269275294) (lf 118760006991892) (lf 123160269275294) (lf 123160269275294)) (lf 3522857))) (node (node (node (lf 110510650499205) (lf 3359079) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941055131685) (lf 7822239236948668891180) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043708269824413548682) (lf 118756382769160) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 127008828350631) (lf 7305703371390492999706) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10805715085) (lf 837764098019508268) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 8486403093894271664182) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 7453367386077380771848) (lf 123709085556937) (lf 123709085556937)) (node (lf 7047094321) (lf 909828290939273254) (lf 7047094321) (lf 7047094321))) (node (node (lf 8043618171440365453450) (lf 1008916276754251848) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819243169) (lf 7822338331533634011208) (lf 12819243169) (lf 12819243169)) (node (lf 121510733373595) (lf 1071957875780075532) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105569) (lf 936859785516154954) (lf 2105569) (lf 2105569))) (node (node (lf 11208532131) (lf 7527046286976412385308) (lf 11208532131) (lf 11208532131)) (node (lf 56630687883331) (lf 1026940568519524438) (lf 56630687883331) (lf 56630687883331)) (node (lf 123709890961569) (lf 7010456384819777716246) (lf 123709890961569) (lf 123709890961569)) (lf 3506491)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 837755298369716252) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874309) (lf 675614718748180488) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876195) (lf 8560036930209727168534) (lf 1876195) (lf 1876195))) (node (node (lf 81000834017446539126980612) (lf 3473785) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 8412616112101741101100) (lf 3288719403) (lf 3288719403)) (node (lf 112713566560397) (lf 6493974564656153624584) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047258185) (lf 1044936279357980704) (lf 7047258185) (lf 7047258185))) (node (node (lf 14161240211) (lf 900819985864507403) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322663) (lf 8486484158687564480566) (lf 135802505322663) (lf 135802505322663)) (node (lf 14698569875) (lf 765688905285664780) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 8781650069469870669862) (lf 1728691) (lf 1728691))) (node (node (lf 120957017759898) (lf 1035944471588290644) (lf 120957017759898) (lf 120957017759898)) (node (lf 13624713411) (lf 9150566955237920948296) (lf 13624713411) (lf 13624713411)) (node (lf 14832853205) (lf 747685501624123412) (lf 14832853205) (lf 14832853205)) (node (lf 3260687) (lf 8560226106682844512324) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1089541) (lf 3539285) (lf 1089541) (lf 1089541)) (node (lf 3288653861) (lf 8265060165114212745244) (lf 3288653861) (lf 3288653861)) (node (lf 128107132035269) (lf 999907976779907142) (lf 128107132035269) (lf 128107132035269)) (node (lf 107598678076773038304034852) (lf 7305766419586253045782) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 81605370723245044590002182) (lf 3473791) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 981879282807259180) (lf 16040452267) (lf 16040452267)) (node (lf 6375989323) (lf 828753600028393480) (lf 6375989323) (lf 6375989323)) (node (lf 16040878251) (lf 972870989006585892) (lf 16040878251) (lf 16040878251))) (node (node (lf 100065692762246) (lf 1026920777309929483) (lf 100065692762246) (lf 100065692762246)) (node (lf 11584834534455804051482) (lf 7822338323837052616762) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 120960574963908) (lf 7453160222693544607756) (lf 120960574963908) (lf 120960574963908)) (node (lf 16712130791) (lf 972881984928333872) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805829783) (lf 1008926172627337306) (lf 10805829783) (lf 10805829783)) (node (lf 55530505150469) (lf 1035940071327055948) (lf 55530505150469) (lf 55530505150469)) (node (lf 6510338079) (lf 891803990382395412) (lf 6510338079) (lf 6510338079)) (node (lf 3490077) (lf 1071975472529522768) (lf 3490077) (lf 3490077)))) (node (node (node (lf 188423) (lf 3440993) (lf 188423) (lf 188423)) (node (lf 10994466657705893576714) (lf 8412697168098940895260) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 99739700883462732043010058) (lf 675614712372822024) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108203214782563847118798886) (lf 1071975468637208598) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1187857) (lf 918820095219302428) (lf 1187857) (lf 1187857)) (node (lf 1466531) (lf 7527109351664846848054) (lf 1466531) (lf 1466531)) (node (lf 6510223439) (lf 882806691161735176) (lf 6510223439) (lf 6510223439)) (node (lf 909391) (lf 1071975469576732708) (lf 909391) (lf 909391))) (node (node (lf 102815008792731) (lf 1026922976333217803) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576148527) (lf 1035930175722405946) (lf 34638576148527) (lf 34638576148527)) (node (lf 136354476007624) (lf 828753600296828940) (lf 136354476007624) (lf 136354476007624)) (node (lf 893021) (lf 999903583229689918) (lf 893021) (lf 893021))) (node (node (lf 15100813471) (lf 1035953267681312868) (lf 15100813471) (lf 15100813471)) (node (lf 125908377247941) (lf 1117009263874195540) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457348688) (lf 936857579513495572) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3326251))) (node (node (node (lf 109960357789828) (lf 3539303) (lf 109960357789828) (lf 109960357789828)) (node (lf 26941055082509) (lf 8412535047308448284716) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551710789) (lf 5903633718300100444168) (lf 59928551710789) (lf 59928551710789)) (node (lf 135805189808295) (lf 999900282681540634) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879456905) (lf 918828887084204043) (lf 11879456905) (lf 11879456905)) (node (lf 65424633159703) (lf 8265060179407863906358) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008921229322191048) (lf 7674737322161552801800) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1657384043480219696) (lf 1044936279760633894) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 18143888236557) (lf 1035937872303685643) (lf 18143888236557) (lf 18143888236557)) (node (lf 17248493745) (lf 8412634141893413404744) (lf 17248493745) (lf 17248493745)) (node (lf 999920078253867162) (lf 999917873928060940) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3318163) (lf 1044949475108126800) (lf 3318163) (lf 3318163))) (node (node (lf 11476983971) (lf 8264916049926136627228) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 1035951066443415638) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 141302345441441) (lf 6493974572352735019030) (lf 141302345441441) (lf 141302345441441)) (lf 3309887)))) (node (node (node (node (lf 1335429) (lf 3440973) (lf 1335429) (lf 1335429)) (node (lf 3691372583) (lf 8486340029205837201436) (lf 3691372583) (lf 3691372583)) (node (lf 12101532530700077006856) (lf 792710508083281932) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15504007363) (lf 7674638250666331865110) (lf 15504007363) (lf 15504007363))) (node (node (lf 112711552868493) (lf 3219847) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 918828887755554860) (lf 3154468903) (lf 3154468903)) (node (lf 121509793800333) (lf 7674566185375712411656) (lf 121509793800333) (lf 121509793800333)) (node (lf 991337) (lf 8560181050895361425440) (lf 991337) (lf 991337))) (node (node (lf 5704425477) (lf 954863185621057590) (lf 5704425477) (lf 5704425477)) (node (lf 9076653869361651925158) (lf 9150593966940080570422) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51132995510293) (lf 882782497342128140) (lf 51132995510293) (lf 51132995510293)) (node (lf 958549) (lf 999900283755282474) (lf 958549) (lf 958549))) (node (node (lf 1302559) (lf 1117009265149542484) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 8486529204579442917448) (lf 14161600707) (lf 14161600707)) (node (lf 15101305037) (lf 855771894291628052) (lf 15101305037) (lf 15101305037)) (node (lf 3277079) (lf 8781560015069509140550) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3490135) (lf 1409392645) (lf 1409392645)) (node (lf 7046832167) (lf 954848888681562140) (lf 7046832167) (lf 7046832167)) (node (lf 128106595131529) (lf 122060287156318) (lf 128106595131529) (lf 128106595131529)) (node (lf 127558718603460) (lf 7674728322658879438870) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 1433745) (lf 109960223064075) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 1116987273641639980) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 972868788104249352) (lf 7449862223) (lf 7449862223)) (node (lf 15973761194) (lf 972874287541518372) (lf 15973761194) (lf 15973761194))) (node (node (lf 1543675913) (lf 1116992772206690358) (lf 1543675913) (lf 1543675913)) (node (lf 105015911276699) (lf 8412634134196832010298) (lf 105015911276699) (lf 105015911276699)) (node (lf 65426780905495) (lf 6051225687487578062860) (lf 65426780905495) (lf 65426780905495)) (node (lf 2039929) (lf 972888581998198832) (lf 2039929) (lf 2039929))) (node (node (lf 12819095707) (lf 1035947767908483083) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342723) (lf 8486484170782192386124) (lf 112713432342723) (lf 112713432342723)) (node (lf 6376054815) (lf 936845484885409812) (lf 6376054815) (lf 6376054815)) (node (lf 3326241) (lf 1071984269159415912) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1237127) (lf 3539297) (lf 1237127) (lf 1237127)) (node (lf 11611234467) (lf 8486511165991677591580) (lf 11611234467) (lf 11611234467)) (node (lf 120410416455883) (lf 747672307484491784) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805726957799) (lf 6272613645666841002010) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 5435957261) (lf 1008892087766876188) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 8412553067204515938358) (lf 12282388627) (lf 12282388627)) (node (lf 5436448785) (lf 118759604944904) (lf 5436448785) (lf 5436448785)) (node (lf 131407076245678) (lf 7010555472807673069606) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 120409073885339) (lf 1116994970222805003) (lf 120409073885339) (lf 120409073885339)) (node (lf 11732412989545260630046) (lf 8486484160886587736122) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 52232909905947) (lf 8560054939110678544396) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105565) (lf 909834889216999492) (lf 2105565) (lf 2105565))) (node (node (lf 15100813457) (lf 1117018059967332363) (lf 15100813457) (lf 15100813457)) (node (lf 8412670172896167502018) (lf 9150566961834990714964) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123710025212121) (lf 118761215098900) (lf 123710025212121) (lf 123710025212121)) (lf 3522861))) (node (node (node (lf 106507) (lf 3441009) (lf 106507) (lf 106507)) (node (lf 90673421238059478307651596) (lf 7527109346167288709164) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51132727140365) (lf 828744803935240200) (lf 51132727140365) (lf 51132727140365)) (node (lf 9076843046387410583718) (lf 828752502127362080) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14027202705) (lf 981879282806915083) (lf 14027202705) (lf 14027202705)) (node (lf 11437512780695877238806) (lf 8043735279319965663286) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008921229322158224) (lf 972888579313844232) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974947) (lf 972885282792177702) (lf 974947) (lf 974947))) (node (node (lf 33537319477269) (lf 112159246434380) (lf 33537319477269) (lf 33537319477269)) (node (lf 140750240546992) (lf 8043735289215570313288) (lf 140750240546992) (lf 140750240546992)) (node (lf 1810525) (lf 738672804676943892) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 130856380727406) (lf 3514795) (lf 3514795))) (node (node (lf 15235113123) (lf 6863008536317934354460) (lf 15235113123) (lf 15235113123)) (node (lf 927851487757353094) (lf 1117019159478976598) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9445746397716005191840) (lf 7674566193072293806102) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p37406 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8d2118c061046108be030822e84670184119426b811609aa7f6c08b1fd9100603184008277017c09d407980ba01e2055c087015502a604380a8815f021c057413580be04d203ac05d00e93f460448fd082d702240b54169811205a20b7c08902dd100e0318402880b018c2025015873a4052801c0472005401607c900480e70124039413780be04da6d1c623006935366a6817702ea348a6a6cd4d02f6368a099c05f036e04ca88ac76f1fc9444e2f791118bee1d82203c063080d443e0dd85d08fef21443fb510d9582442e2d88ab690331fe440c47a9913a1ea2884c089038243f2883c1b701a944160f782168f2f02f406085d0816f1e5c05b50a5808a01748525103808e402a880c047205943fe07f84c301a943f607f9095898a0352038c025003e01c2837d095012d04ce099801d20dd01ee024807aa1f7020c3ce477980aa02143bc90dca1f301842158669080943de1c7845ca1eb03fc87850f3900e205644f8814a1e3022c15580d4a1df03ec0f050ed80c20ab406a50eb8832139a871c1ab0102438a874c0c121cf034c16650e591661d92871c10905ea1e72870c039012d43762568055071e437286fc05521bb104c1f9479b8f3602da86dc0bd019e0b3286cc3c70c891e463c880b691172294445870aa1af0abc85947c5802e02dc3e287728fab21443ea50d580be071409a50d3835602048694801911a2002407c7f9101d434e1af814f0fee21443d75095a12a02da3c9c793016d421619980b7210a053a7ffc0b709ce3ffc3c8487983de21e212ac33304a943462c0850b0b5a159283ac06120e9433e0418254a19b42f4865c24b21931f3444b50bd8e3642f23f5c8a50fd5431e41587f90f1d1e363ea88510f19427e04380f10516427a862c20305d5430e156822c8e871d0c860c75d1122229445147cd91061f323a2c71b0a0e160c3a2477f8efe20d283ac2ad20e942fe28085d8a17b1c8c3a150bb9166210e45288429127225444947998f3202da85cc83f10ba22e2417c8a5105d42de0ee8382a16b1cb42d88768a16706fc1b350b18d123faa857c2d106b20cda856c4c701a9420e02f81c321051f4612b80b70f8a1f42855c6b50cf540ae023902aa15307a432982248f8722343e150a783860c2c09cc05f0271429607680708f3b015c05b879d025d1fa645887e8a14703441b34787913e1e1a7f7c769115f1d747f788aea1433f54431509f809602a284ec7c12137227c3e8509983ba0e1284bc1a102ee02dc04a90958f2222743c25093808a066a3bcc80f016e1de43cd47958f2a02da848c0b707e61e54404c88d10111f1e3e388511019423e1c7853d07ed40160239004a11b0234845c4c101a91e763ce888d0f2921e615c8061061208b23d6c8790f59422640287ba8f57227c3d5508789961742402c89d100942163d587c5913e1e4a0b6c08902d91e7e3cf88790f891dde3bb87c6a1070c2c099508181e20b3283fc7c7016e1ddc3cc507d887a01da0b8c089021e05c283dc0bd20f302fc1b3507780c20ae483ac1ef045901de02e8076a0e7018415c81ef045d220645b86f30efb1df444050718e461d9c7eb87408873012421c506f81ea01c2836c08902e13f6e3918fda8fcf0f2c2d185308f031e043f341fb83f207ec38c506b84320bea3a2c523106a1d143bfc77f113141a62c681cd0bb1419e04e84a8a0cb05340c34783911e1e0c45790638e461da2830c2d305d1417e39c876d06561d4a82ec1f10096085a82dc72f0ed11f8645887e0a0b3034c2e7505784463c2a82ac5d720a720bc4528854a0a31c6c3a2504f89c2175a826c5990ec1412e2829040a09304ac17e47b58f6a20c644a88308f4b1dfc3d25047909221743f7484191622102822c1dd0c091dee3bd87e505f9410e4168839916220e2820c735207f04ac2a1503d856a09aa81dc5a307ae128281cc59908ce128281bc7650de222bc458887aa06b1d04819c5d70a03224c44a885689ef13dc0608500a0631c7c2828520a05f007401883e083e707cc0f8834aa05b017407b8070a057017422380768bf30e742fc50299a02104467c5027817a03042e65025818203440f043ff80c60ffa811c80b204321e43cf465b8cb6199438c501f85aa0b9a80ec0c7019a00d280dc71d0c6e40663ae8867112a229a80bc1f303ea1c6280ac06309920ffa809c74d0ab1404626980d4a01f167c252500d837617223aac7370ea9402e07a900980ba01c2039c0f500ba10f403950078b3e12a2802c05d088a01d22f5c5eb098a13fa801c05d01ee01d2800c05d087e01d27ffc89d10493ff615886de8bf30234264846e8bd317e42f887608bc317a42f087609ff306ec0f0876f0bc61d822e5c08d072e3fe22e3c5cb01a2171a7fdc05d098610b4200443980ba03e421c80729ff3123c260846e9fef085410680349feb169c3b04ff38ac63fc63ae88411fdf22c44504fed83ee09aa7f5c71b0e8618c47f4c89110cb22944324fe784f61f6e3ae87db110622a27f2c59f0ec13f8e2c085649fc3045c0cb4fdf89da13d406a4fdd8e361c8c33f86830d0a1b4c7edc7431fb31d9c7ebc88f1fab22c44574fd38e361c9c3a24fd1822e05aa7e7c7130e1e19fc33c82bb04593f3638d87290e893f2e288851300693f262c085ad1f8f142c2b14fc58d92162c2414fc38446092a3a0c71b0e81) (ReplayFast.packedGroup 6 0x47d429b83a90c5e26b430387050ad626fc23386c30d7a15d415b85c30dbd47d604080850a06143c4df89ad0ad716e42b551f3810a210c04081db239a26fa8f8c3a92071479e2878536a36746ac4488843236627348cb9182a3c7084417551b3a35622444218813236626648f189890d9216248c551e3a3c60ea404291ab1122210c0408813236626640ed89bf0b12226442d859923ce47ac483919d11ca0d3c4ac91ef842247b616a82eaa33b029c8ce51eb86a20d34472895905aa057c174819706d60d1a8f3d1ab1122210c40991b31332162438d881d23ce1b2c48351e7810a46ac44888430102204c8d9899903b626fc2cc85891132216c41787eb0f66020c8f588e5014e479c8cf89590e120ce28f5c58923d3020403f81cd0311478e04291ab1122210c0408813236626640ed89bf0b12223c7ea882f0a42140c8f191db1311479e2cc80a723cb057c0cd51db8b321c8c30b84670aea476c35e51e3a3562244409808510dd47861088640a3670204042807f23c246cc8da89bf0b2e14dc1d483d107ae25dc4c484d9090947862bf85810b1626fc4c4850f07ae14da8efc3d10a7147763b785faa3b71b4c2d58764a3b30f5c32251d785aa4756130834aa3a716ac2bb51d18d2a1d028e7c6170d7947362ca9182a3971dbc0ee8380a3930d541a351c78b32119c2ba51bf8b3646fa8e2c7b71141470e2818523135a20bc2d891c190aa175a8dfc15f0aed46f61e8863ea377186c01a51b98dca1d928dbc9bf236b16bc2b351b381020214281850f0ad226fa8d8c081010a076c28391af908a46b64188522a3571c8c82851a9879a12a28d3c4dd234b1b2424451a38c36186401a51a189aa175a8cfc521075246760ce84a9039213542ee517f8a1e15d20edc58322fd07560ed81d501a9466e4498fcca32f0204042857f0b2a16748cb5199810202142d2859b232f26fc8bf8998a32b098435f51938b32462c4c4519184c20d128c7c261231b0b541a2518b810a01fc26e8488a31343448c3c845230b224c82851838ede1d828c0c2d106b20cea8bfc5070ad145f604380ef01a945ee2cc857aa2f30e5421183fea2ef01340554df59bea06a48bb4df59bea37bc0d88e789beb06bc0d581b31be945de0d681ab1c7545d63c38806a12b06ec07e9094a2e7015c29e8889204604ba8b8c17d012545be30e86bc86bf0a6c3cc87f706bd45b62d0819ca2d701140554603837a043c0b445fd8c061d7c2fe5169822a0b540b4516781ee40060249000a2cb18f41f183e70876165c2995163842e0b5c1745129872a44a2458c29f03d222c28b0c0df008211f404b515f82d205b408b8574a2bb0a2c056515b8be61d828acc44300f13eb60e181349f37071c2e74da38c4a368a338c671096212ec7cd46719f5a12bc7ce466b8cd619c438c51578ab617428aac5a50ec10e861d0839f0e31421604182a12109454e1bd8760a2a3141c2b1514f85a60b9a8a6c4cf080d452e2588790a2930ddc3b05147a106451600e9008a287185c31f514185620b32883c05f220d0dc61b88760a27f168c3b0513d86ca035289dc2af038e43f289cc1c7202144de36f91358c3a1b0a899c38907e144c61cd83e4a25f134c87b5011857a4042896c4cf080944ae30b86c2a253133c1ff512581ce05f401f9124a24f11f404a512584e222c2891c4c307fd448631e874d0d69447e3f48860a23b00cc1f1511b8e9a155a88cd017042d43fe29e812ea1ef0af436f50eb85aa0d2a871c649080d43860239008a1bf193c854c38907e5425e363881ca11f18f41f2506f838604e27e2c39507c522c6049878d04ad22b607e81e087370e6c1cc8718915706b43c848a99142216c2eb48a790462282192c74d0d650c7618e871106491f1e3e383f2914b01fc83748a381b6425a3bcc4b50ef109560418254913f0394875489d810a43da44ac2a521c5223602d90a8911312dc847488380c643fa43ac4af21bd21ce03f90e08c671c7431946358e3a18d20a7c081029d025e03f809684af020c12b4151810205420a9c08102a50fce02d83f2812701fc0494459810a11621f8c05b07e10fde02d83f687eb016c1fa422580b20892097c057025d115e042845688b7021422d409580fe0252437c4dd1f89149638f85248a531c7c29445278e3e149a291c71f0a450966041825888bb021422e45218e3e148231bc71d0c6d18be38e862e8c631c743184867912a21ca41dc89510751f9644a87e48f9722543e5485d912a219a40ec8a51111204e452881c8fb322943ec47b3914a1eca00bc88d002d1e4644e87908ee322743b847fb913a204a3f8c7fb0fe11f7e3fd87de8f9f1fec3e747b98ff61ee23d3c7fb0f4d216e42e885a90932174424483f90ba20fa41ac85d1069208e42e88228f6f21743db4869910621d2410c88310412046441881090a3220c434470b91621c2a415c8b110dd1fe63fc882a90071fe4401477590a21dd2309c89f0c251dce44f87728fff227c3ff475d915a1d72450c8ab0eb92226451875c90c322843ae47f591521d723f9c8a70eb91c2e444870a8c27218430943538fe60d4a3bac7f506a5005e3ba80168ee71dcc00b47718ee2005a88bc33303560a841af50f9898643e2861c061218540f6045903c8bd703f42f5446f811a11ba058c087016102b604380ac845b0184116423580c2)) (q (ReplayFast.packedGroup 6 0x5047304d41811a022c102912b13c132464a1890d06b23242697cd4105ea35ec6f3817d1a5d324605c80870036022c044828f06d20dd46f790091cc605046484d8f8cb21c626a0c087011239746c7817d1a81494e3fa92518efa1bc272fc359128536463fa88510c5d350e043808b0112350c72f817d1b21493e108829091370bf444d8740a49b031c062808d011644dc36048af915e1d9a925d12b0d86085c91fc71505d5352e04380891a8b352c6a24d9f8e52492a6a5d23f1b3e05ec6a5477b8ef622d26a2cd451cc5492e17e905111371e0444d511f829a447c19b524989fe1292923c5af0ac949163bf8522a48700a4061813aa4831df43fa51ada35a1fca6c9c4d90a411d0e38d87429a8b364c0be8d44a47f05d40bb8d1ca47b0acc0fb822ea4770ab491b41fd83fa07fc38c5239908621542ec523783de08ba91ac5cf017a13f2879d0f308b948ce2f385ce8ee301640f28770a463092477b522f854a06cc3ca522d862604ea915c72b0ecd48a607d81b901a9489e07d922583760352911c4d1080948861558285243f07c4135521d8d8e241a90dc6950c6e3fa43a05219a4120354044834aa42f11d42398d1ea42b1bcc909c77d112d484685d8564a41f08f468a520d847a36ea381c23d1c250c0607e80ef1a490be617c87030601433e2b084568f1b09c4049878d219d482e42d88a0a413022c15a80d4a40f04140848d0ea40b013c01a52038c3e480639d8718a3f30b2c04f828ea3ef0a5c0f3826f04ad47ae25e864b07e547a60de810f027525de2648976a3bf0d0481e519781e202b24f2c36105b60d124ecc3591f9a3f5c3b449cd8b4e029c0ce49bf855e0d9a4acc959070926b62698ffc93331b5434886f293133f543b24959a2761812483c6090c61239628285228fcf195c41588628fbb16c485a876b8bb21bf642d88b8890f20c445a44858b3a460a1f4c48713ca1bf48ef83e90ed625644e643e98dfa26243f387b700fe0fa447280810312072442487dd090a25644e691970c0a13bc48347dd8fce1edc03f83e911ca02040c4818b0fba07344e649898dfa212441187b70fce0fa44728081010a01fc0c481c9133212144ac89cd232e181426a84ef091226224acc7b712b126663f386fd0f6e01fc1f488e50102062c042884910461f744e691b5231626fc82689888fbb0fa4472848713ca152408e89988dfb1f9c37e89990e3e1f748ef88a08fbb1bf43ee899892b31f9c1f491e911c91f763ac87e707d22394040807f135a0474282818b0f6a148a37ec7e707d2239424389e5010201fc37e87590fba15244e689ad0b62073483481890f6621523eec6fd0fba168c483c6c913111f7690086c713b11bf63f391df11421f743f786fc8fcf0fa4472848713ca16442c9858d0b0e26644c489cd137e152428787e709091bf68ef808100fe020c38e86fd13b20ce44ac82d505d6080c1088281120d477e1f488e5090e27941a78959127b0cb4462c2d505d10fa68ef89cd0b42121c4f2876b127a231403e83e8a3bf24f424291f9137e121c4f28081010a16048da88471042477c4ec86ab0c2e18fc1d483cd10de26228efd1f9137e16040428081236a211c41091df133201fc8f585a713121b348fb51df810a02048fc89bf0b0246d44238821127a16948ef5201890a121c4f283d10d5647fe29887130c7d477e242808500fe14e48ef83a9079627644c486cd091524f68fc89bf090e279404080850eda47fc4e685810b5e46d44228849108620ec45c88550bb207244d6850b216a41041aa893d06560e028ffc48713ca47e44df876d010202140ee8549135a266439685b903b6212445c8769065a0d541c051fd8a1e1f9a8fdc50f0a6147e62cd91ea9aef03cc27e4977873a10021f4c1dd065a18142ff838522760e021efc3df00420fa2242c9771aee266424291eaa3eb1fd43be86f6a3d7121c4f291c38eda1d828dbc0f301594696026849723330e5c1f04faf8e2a191226cc835114112162bf8485139a465c2cf85950b4221144c489bf11ca20c41d78507023a149a242c57f0102021403f8faf03b646644df88e50b32262426c83af090a207c418904f823a14a27d7c57f010a01fc42388211f5e26fc2cc898909b20ebc2424faf908621542bf85af209d35de040808500fe464c4df8d770afe168c2ce8989139a13648da8847104246926bbd193137e021403f85390a66140c8fa89ad108a210c39685b9107621542a191b7139a171c2c085d71f5e35dc26c8497131146de387848713ca1dac3a9848713ca04ac194893ca36716bc8cec5810bb1464e2cb850f0a65121e2438891217a46cc34d89d89aeb057c87544879086204c8d989d90102021436384870afe465c4e69193236d121e8d989d90d2a1b1c421881310ca1c8c39f808500fe121c4e6919d133247d429b83a910de18bc3a089890c0e225c1e5877d12ee1ab427086f10da61af424b848f1ae946768d989d90d2a1b1c42188130e461c6c04080850b12076c40e918b0e8226fc8f589891132119c483885b23e60ea481c919d09aa23942eb85dd0b5605fc8e18574a3e720bc432862f0e0a1482243d1b313b21b1c409808500fe47cc4c484871332163c8fbc3b30915121e4218813010a01fc8fa85370a660ea42a3848709b625da8f9d1b313b21a54363884310ca020404291f31332) (q (ReplayFast.packedGroup 6 0x4b54342876d0aa21aa496b92db25b2137428289d7047a08e436388e312761cc490e886310ca20e443e85410ca61bca471c5051922088c4718ff5130d3f0609381230f893d7620984191eb93e9e8ba80949cb34b543a8874d00c2017472c8cb69ed71b1c6f34e59a5aa1d44030874d00be38340308975827e36d23a8c76d25aa3c5c26a806300ba391c4ba854b089a0ea419687510e421cdc96592c31f4e39643278f809cb324ec4cb89cb13561624282812b2565391e39c832b24c125d64ba8f1700c60cb49658fc108263daa4bac76d00c6018402f891525be0cb43a88737259625d470a8e470c9e396296fc12b12d53916031805f082639140a08e9ca5ab0cb496a52a98e720ca49534ead8d4a4aa427092d89977018c030805d19763ab41218ee0a5531a9435592a893af24d411189d6a5bb08dc11c8ccea5b7265c111891e9e2f0cb478b52d9925e088c4e54f179e2e4b5296bc9ab0446249296ac0cd0192173c7bd4f17a5963c5a6cecd851b3a318c02f805d25a704f463f4d9d80be361402e8c989b0b36740a081431b0936766ce813f1bf14b46112879f025d4b3e7fa88e2a59b321409e8c6ca597033406485cea58f04fc71652c182823a5278bcf17065a4b2a7e0c05d19c1328e02f805d1912328c09e8c709e2f032406685cf259a017c78b832d25824b1c49d924b13553e9e030832d1de93c5e06680cb00c6018432486df1e0b3e9c78a8f050c963c5a7d3cfc11f4e19347d44fc18c9e194c7e052cd8e9a11047ba52cba5323dd2964cf6b0ca63e0a963c06300c24b1639b861d0cfd4b0e0318f6aa5831ce4930529ba536410295fc1410286361a95ec7610b4a169c1f04f0180c6018420a82411e014aee64a823f192d4ae612082491d054ade2cd8760a56b370c63082411b654ace2a190430a414ac6030805d25624acc757ceaf048232b2959c06100ba08ec1238cbca563018402e8d031e1a08e476852af819202ec8aa81e0a55b018c02f805d1c5633640a08e8ea55708f411c8ebaa553245411189749f5f08447d782e6a54f018402f82d306454a9602f805d1c5a33740a08e90a54708e468152a180c6018430a867ea53f018c02e8cd9253b08f4795529b9072214a94cc0cd017613fa94bc44700f14a5635c86bb0cf14a4e0de8134a507166c0ce507d808a4a0a40bc04920f9200640088169d17134420047af8cd248da3c6ce8b047a3a1a12ac497029f0e5c237400583f608b2001c33304e200140a7800300221e32002c7af0f5a1f543c58255000a024a948c56102a51e3614b878ca51f06a4084812ea51b015c0d88798a5170dac1a2528981de063c05443a5874a1c62943c29f04494a160d7812ea50703b403a528180be04d401480d4a4ff0184117802b01a949f644888650c5d49ee2d08600a41306e490452798d8e162434b83b123e549de23384a6a4b7185492d5275904621aa8ccc6410c7e013c8cc527385b20baa938c5810b5e158a453c58b114e21ba937c0a7051d49b61e183d5006949ae02680b0a26b02340459134a4d30dfc933c2bf0de5499642e887ea4c71cdc930c76d0ea1497e41c8542a4bb164408e88e4a4b71a9c31f52598c821c541735257840a18da92ac08d0112166c2bc524fa49e34e42398d34a49f11d423c8e3ea49704ac7184de989ba22a26f3d20b0bb135f616683849a971c5c1744d439faa1d9a69fc8350a4134be2d384a492731b7c362492d8da61d9a491c81d119b224485e48c991223f3226cd243065a136446688c91af923863ae87f1215d2326043808b11c2493c49c86c71bd223241a788ef0b22161c4918d4d125923be3918d4691c3269c062802b045a0dd41b48d311bd21ca4046808701160a4410188ef1122219469788e10d2a1b1c31886070d8534c6043808b249d34be6a18d4b066634ba4d3c08701160a3a488c5470a6123be3a086951fa6269a466cde711de490c19684d9122237a44668729018a021c045802b011208b434f9051112e1f3469f8203051e0afc1b483750496352c69782f5191a05d40bd8d309bd3021c04580891bd1430604380890b4a066a72ec08701123972734c5950ec1399e046808b2255398e38d83591fb534be04380891a5e352a730c3790ec1397e06380c3011a02242e785789b331c5c1754d478e36397a6a1c08b1a86351c0bb817b1b31351e6a180870116345c0ba8d469cbf43048284e5d8b4207740cc4def8b4e066a6f3c26d1af9365e44991aa9afb023400d808b0056492a6bdc5070a45353604680890b2e379a646cd7b1a1a05dc6be49d58e6a412226cd243018a030c05c808d010e006c0158961191a1364475814d138a37bc2ca85970b3227544cf898f20120784116811d039a35346d38d971a22316c23a8559048236942208daa9bdf25849218c8d09b223ac0a689c51286023404485790af626d42d585030a1e267c648c5910e6a04ac08e85432086148a26cc4d9010e022c0448c91121a37a614783750329136669f890d1a8215fc2d285a70b36267c4c789c50e3e141c26c82eb0a421c541d483b30c8a278226cc6d1069a13626f3c50f0af535060438089033534fe043808b05213246136808d0036022c0158d3e991b023400d808b005632441368c8d1a7f44ac10b4c8d9cbe324405c80870036022c04490091a8234fc7348de91cce3234138836906d6) (ReplayFast.packedGroup 6 0x138c03184091b0e39146e98da09b0f3204271840900c636b46c3874d0aae138c0318c811b5a444c6c34dad881233326d0cda10832106c7d14da19f1e10747c94d879f2210647d04ccd819a02ec2f484fe9903138c6408da0997714bc1f04c9d8b321292641c4e111b931966328063197608e475e4c8189c6050c0354c5182fa3142636c289015131ae04181e90ee5314606d809489c7017403184e319f1305601380190b3a3142271c05d00c6138c035805f190604f48898c9c918317bc3b048bd8e2614da271c05d00c6336402e8063081233e4196855680d7102406680bb09c613fc03541ed839e1e52035c06d00d607b2451c0cd01961b7a340c06300ba326c64f840b193919461798cf50816340a271cc1500d601b48c185ed03d90e4602f805d1902102c64242f388224bb20f6c05d117a31b2085c299114501ae60a810b0812033405d805f03da0e4403582f3082610546c68de109f217d40a08daa85e70174204802700320f8406680bb00be315c6e88c730a7a31b427c85491d4101ae60a8ccd0e9a1a142048391021607b425d80cd0176018402f805309c6104c27d8d871b7230940d8853d12fe23044d890bd00d61b2444b82f324a1138e1c8805d03da042c02f8c570a7a25fc20480cd0176017427d84db18d90e4608581ed182a0e44271859f0ca21a04635841522b63782635c4710976018402e805318da317c639848f0c9e31ac444838f100e205422c4681821607b460a8ccd0722138c328853d07521a143a68681083e204444b90bd13611a0660a8ccd0d02138a63acd1518d308f468c46818b3e1d348a484090d6a18f43408061047a090c6d6468180c236cc11c8dae8ca3167c02f915b1b0d138e1c881ed199a102460a84e3082a194420492990d0236fc8a4852f20251a06030823d1b71194606680bb0d01138e02e80cd017613fc6364391821607b425d8ccd00ba104c2088c7318d20174328863d18ba138c1c8465180fe0214621849718d50e4602e806118be0794328805f18ae06c402987950f8631d4112823705ea0e4263ac0cd0196017432486d50dbe31d2634c1ed08263334208805d18e630543a683ec83db333460a80631bbe375c031805d18d210746ed874d00c236dc20481ed0d693dce3bf90bc9bbf30549778dd98bda456a6e3c7610e961562666cdc70812333460a80cd0176456c27f4dd38bea4a626e3c06300ba318c6e384131b9133360318dd3199a371a6e9c05d18c5333620480270032305429783e10ebe166495984950936042c02f84131c5a3dbc73a853d0ac2268260acc150812009c00c8dd30b3e16741f08ccc9ba7377c60a8409019a02ec27c849b199b018c02e8c6f1bb2103c6e94c15982a33347b9823d1b813dce0308dba9e5f08f47974f69999e08fc6834ddf80c633346ec84131bbd333602e8c6e982b01746668cdf182a102406680bb09fe305402f85e9211d30560318c151ed2104c7b94ccd82160ddc6664ea18d3a26c2722cf9108363e9267ec40f082a3e62666c5ab06ea17fc2049299199a33f402f805d1942340464385d51b6314f44d14cfd80be104c75081411c993336204929900c633347228fa0999b018c02e8cf898e3104c20a8fb498cb0afc11e8cba98b708dc6664c598f0642f2628c59f07c1305602e8cde931333f423c8c508cab160c6bd453f8812155a29dc7411312223a1f6c4090d690bde03180611e0509567d0841d1f49042e085806300ba01b463441ed8c7a08e46d8410b80da01746388409021604942ab8c6e821701740308c5f00be315c63180cd00a64bc462d81a318de179463688bd1ba212bc208840b01d21d3408583ed0a7614fc0f6865105ee01fc0428081188631ac62c857304a9194602e806118be0a9414c839198ca0da463042f783461e643bb82f683db01746378c630e9a018462f8c1503ca07b40f58c5d10c6223c31e86330e82277217bc12b044907ae0f681eb0e15042e02e806118be017c62b8c1500a623044d882f305ee0a9417a87950f3a2024009810b021a0fdc32a865125e50bde02e8c151fb50bce32982a70f2a20241fb801307260e443ce82f705e64bce3a0870b111d4bc62f38c6ea5df102494c52ed881a33c2975c6150c814ba635a86b30c2a1912973c8150f814b96304862e8d0313fc6f0467d8d021c3433e52e39c520504746508f9c5e05047494f61881e3d826fec0270032423a6d0c06300be37f409f8da0a5c31c8c3b252df88ce1af296dc5730b994b5605384a8a59714b42a752c38b4a14da959c0c900463fd40b552af8b2e1d8292bcf5d19b13c5e270892e9d5b088c7064e5980c6017466c841119c53746031805d18e610446344d9d80c6017c02e8c8b0822320a633c06300ba32942088c9c93af1b3c92b4125a55204924c3c05d19ad22f603188bd082610646e848bd80c60174634840b18cd1d4602f805d1b3908862c08fee824b088496a81250ea21d343b688bc91c707346fc48bd80be4abc6c24221a5aa04942a587510442245445e896a84434b543a8874d1e2e138411048bd82564b543a6805f00ba31fa110c92f130e268a092c7511cb2238c96a85511e2e3ab496a874d0d5210ec96b92db25b2139426b89d7130e22f449d8221043a017c02e805318fe335c094812507720eb43e2498780be01740958c7e91c73c5c3a88e591d5a)))) (q (q (ReplayFast.packedGroup 6 0x17da79dc2b31fd93cae0af85789e2f057c2bb871706953c1e2698f01856e035275ec4cf22f13a8626e85d69d17151c2fd4e5983ba49ea71fc1ef045909fe3ed827e9c3f1a2c10286cf120d383e15682329c130c141184e0183de08c26fec6c70c5d37ee38a867e9be7185c3204df18dee484c85e4de185aa0d1a6efc0f3015d375e26981c70b99374e0f492868a8b14142a24dd18b3a14ca347c6970d1e1a746094dc7882636826dcc69f0d222e8a12ac255205131c6683825598e20952350c6a10d3e2e826d7cbeb07662f326cec6870d2e1a545d14d3597421a345cf4ccd8d8e18dc659d2650de532b602e80ed2021326e076916a990727bc4fc83b313e131e6142863d18ef07c410b4c5b8a1e15da622c58720c914ee391853a982f0e2c2398456982b1984745499789964b6a4c3c10f2105237631184650d790c6e33e8679063604ea3f3c26105191dc636a8767116a1f9443382fb0e0e195a340c609243a1b543f345f78e1a1c4c0fd85ed855a08ba27cc04d0151127e8c181e0893b03dc94b43ed80f201dc060839180420ffa17bc6cd0c5d0606392860924fa1d02085c6cd1fd501ae06680bb00be102417b83ed021606042098e4d09fe042c1f682f700d6017c0c083910937050c70043918302017c20985e91c99060602f805d190d042e02f805d07da261c17b840900c21a04085818118f631dc6e98391190a0dd46ce8c7d2242265a0c0c05f0812033405d80270032104c0c084f9072237fc1f0837918290606204840f0826060406480bb00be169c24d81e11bfd126e02f8dd3093637ea0c0c409019a02ec27f8409082a104c02f80610722384472891212292382411b8e1e82171a0402f83ed130e0bdc035840900c2060401d840f082610542fb849d02164a6446e410b88e2102402f806100a61d7c2cc92b3093e126c2488e0f1a6a37c471e85ed00fe12d40858e1c893f168c238840900c2017c1c88e111ca234e46f984951bfa01fc62881071c961dc4704449d8bee102460b849f093a0e4260bc409019a02ec27f841300be018446ece11229208f470f45f788121054209805f019a02ec0308027003213e41c88e111ca20f8c31e85f68303072434083ed05ee01ac20480cd0176017c02e802700320604622817d11ba13e41c88c8507c2320c297819c91bb01ac1f6805f00ba0604622817d03921a0420480cd01761d2c64184ff19091d2e2d3819c830301741f6805f182e1a044c382f700d610249778391190a127c2088d9d09c21d348a489d118fa316c3a588dd02fe060485e88910dda207262dcd9d00ba017c0308c7b0812009c00c83e30c7a265e11b8c788e9701741f6805f0812261c17b868125de32141c8849f229231f427080a7058a2402340cdd905ee0fb41c88409199917de11c8e088723017c1c8840f082638fa29fc5a30a6d0fb6035813f05ee0fb4656806b130e04f429f85f7081215542ce915b22221a02328c18f015514fe29f85f7881201743a6865109aa374c6d7840d19350fb6035813d07d917ce281852087db32b403583ed0bee01ac09f8409130e17cc65691211ba60fb4030805d18b632f23a4c5830a0e14822fbc409019a02ec02e813f1902327a2f9c3ed195a261c17b806b196604fc20485f7019a02ec02e85f306f213fc64f45f7827e102460a805d004e00641f283e10bee265c95087490aa917de3a585590be717cc2fb8c9e932f018402e8daf132e193c65e8dd31929265e4cb811d259d36be02e8d031ba63292659c13d00d5319e3b28fd720a10fb6035813d05ee104c2048cad130e0fb4659911b18cd32ce06480bb004e00640f083791fea0f8460ac52f0ec10fb61f682f7195a261c60a8c4783ba36ba60ac409182a104c030805d004e006464a8c672292325c62383e30c7a08dc6494c4780ba104c62384970812319c3a684d50d6a40ec2aa49839986334c11b8cb287db32b417b89871b7214bc4c183d70ec21d2c1bc841307da319a4c1c983195a0bdc4c38db91b7f14bc8c14db9811e104c204806100ba009c00c83e11b7212546df8dd11bfa371c64a8c93229208dc64b4dd18812104c013808f1b7200641f084951b7e319c6e3c5f71fc936fe2048dc69b731024013801907c2135406480bb1b72403c2d3855903c21d3463347718f0a0e3c3b84db9804e006425283e09b6f482c2ee4dad8bca361e2ad85c89307136c27089828bdb033405d84ff0bda4522666cc15230532b6035813f1999316e656837518b5333602e82f700d6102409e8ca11b0e33cc2058ccd1a01361e02e806b027a32844c38409019202ec01380191b0e07841bc92bc9b0f1024035898700ba04f46508c151cc1261e035805d130e361c09f8cde9b0f261c02f8e2e930f01ac3a8805d05ee102402f898718fe104c6e992c6930f01ac09f8d8700ba1d4417b8409130e102c6e98cdc9b0f0174035813f08121d446e98cdd05da1024035813f1cb237f429787512222018402e806b027e32dc3a8805f0ec20dcc18e8cd505ea3c5a65dc35518b1127e0138019093e32ea640cdd909fd138e24784fa85ef0bdc271806b00be018c09f8e2a98cb0dbc79542f79902018c1ba8c651e763194271823d05ed31962048d8709c632041ba8dd31b5a44846324daf819202ec88981e09b5b0dd403180611b5a3c1c11e8f3c9b5b10747804d879902) (ReplayFast.packedGroup 6 0x16e49088768a81b1f2c127540b81461d2aa04c14b032d1dae3b58768a80f182444554058b0248e47e454038e023f8aa00c2c50d321bca9ffc13f1c414ff62c49332a21716bc88553fb8fbe21b2950c5890b022f6a3d3c7a710bd49e693c92a0a78f088c32b5351a6a2150a97dc4e925f5244e9e3939c860701641818912a7f30e6c1f153538a1616b49a990d0a7ef0e8420353f587661d24978d2f10c6d4fce15d8004a7e34fc46f04fd99fb241429f8c59b27df0db43b051898e4e46229f6c35523194fae0898136a7d34f042eb529ba536175a423c77d108d4f9e06884fca7cb4d447e4538f8d964e3a9f1c69f0de54e3e34686d5271d4f8609e85d891031b544409292a7bf0b1437b53dd84a209f29edc2c50de54f662d88bf2a7af13749eac69f27a70b146f851858b5e16243919185108a22d4923906327a3052c9e7c3551bc14f36449933486530ca483053cb908215929e4c21505d536de26e8db6a0ab41543a453c7908a4f164188748a78716c494953c190b622129dfd39b277b01340cd53bb8a1616b482053b987521d229dbd26d0c7d4ed61848344a7670f5432153b183de19fa872c81d21c94ebe353867aa75b0ebc81853ab89aa16ac2eb535b82964d6a9d4c2bb04594e9e30a8642a74b0aa486953a38b564b829cbd327272d4e864108832a73f052c0ca5033a06641429cec5071fc54e6e0cb819b01de02b29ccc01f00660f829cbd3970b1616045d35397975216145ec52018c2a48029cacb6f0b162e02923c507248d4e4e3658742960b1ca43928b04a7231cbc3b3538f858a4d9a9c6c2c504f51dc639787709ee73dcc292538b8b12160c602445f898a117c25053898996173a924c087011a02e40639248a70f162429453859f6a3a942ea8fbaa7074dcc1a253818b022f7a9bfc0fd20cd3cbe7798f2f19bd4df609a831ca6f7155c2985379a51606729bbc3470692022c9b953758112022c1a4537385c20b8c01a53718c3608029b7c4a701e613fa9b6c7270e522c2a6f4c58b1bd14dae2d8930125c14da60ec8382a6cf485485e53658daa1a3437853638cfe19ec9b0c4d107fd393e26e8e4ea6bf16c429d4569829615a29aec50b26094d6e0e48196a6b313740488488a6af16c48345355839a379a9a9c845107641029a8c83b1089061e0e68186a5ff16bc97f534f8b1616045de534da69a16142c08bc6a69b30142c58bc08c431cec3108718a69730242c08c0ea69316e42d78bf8a68f4d1c602858714c14d1e2c0858d14b54d162d180a307b212a29a1cbc30b0a30029a0c5b917e94cfe38a8344a67b42fc828533ba67628f42c58a60a677164c2c68bc6a6734ce42c5858d14714ce65e1859314b94cde2cb850f009e14da99ac5af108a22d480991c9a0c6052c8e45333955a16045574a41948216042c38a4294832f642c68a40a66340cc85e532f8d9e207269fcd3f10d54cb62c8932ca0cf169c833532d8b06162452a532b8a0e20da994c3b323e54c9e2c1858f0b122eea992c2371a2946ee2d88764a1631624504482b9056223a6c9c6090e4a42c2323c6470c820f6c8dd45f3875217ca41bc71f1b25052641b87a702914c8e09588370f4e051231ac48b24ea18d2990c04b01613c5e2cd8f16874b0e8c1d2531f85b60d841a342818fb60a0298ed31d263e28c42c58a42a63f16342c98ba8a63b163c2c48591146d4c6e02580aaa63329242c98bae8bf713042fd5317857e0a3a7f4cfe9217923368f988cca62b145c0b38576a62716c46f35311868a06fc0b5530f80d625ba80cd0190c614c36052828ea61705345155309811a4c1e7e58532a60b16e42b153038e5a16e47f753018dfa175a97fc5b117dd4bf62d183d90a6d25e60358978a5731b1c95c52fb89e2035297cc3550ed14bde0a5819aa33f169c4488899105e216c8cf52f587523fb2979c52725e320d443552ef9fe2076a8c3c723230e4a1a8d8c68d252646c445a52ed879a496a96dc6d50d1a41c296ac321259f06f4087816aa58f03f427f52bd8d2a1bca95cc69512454ace0a58346a38b47140c652a190fa1bc294cc5af250e42ec949c72b0daa1d92948cfa50de608dc32b4bcf8b5e16c45e752878a0e49c212ac25518e149f62dc8bf6a4f716bc62c52779082214a928c11d0e8948d60da8382a4670b2c14945018a0242f23c1c78320a148be341867b0d520ffa915c3cd0c8948a602784a8a43b13c4905c3cf095146d61ed8213842619128d8c8932179462e36a922aa2e706d406a51718d8e1d728b5c8910e81233e03588ce92cf01ac4b35165888210a433e40038536000a4ecc72f13b1421602791648d1306ac84246818d0e1a020c0c68903011e3695c878ca2b701649175147898a48d2892c1b122e5391614b91248ef303943bc45458e4e15126e3c4d51b8d32b60438cac988b0d3c6224c6b80b231aa179c41505e533f667e8e44a24f06b4948511b8b3249da847c0df224d4196157922899231414648503b837648ca814c03f22e115ae285856aa02716048da50118d92462a807c4b908b9227625a889c911b0a8c446488980b62222488c59d12213cae2cd8f2a9c1307e47044c79809e31e260bc4ad182d265e0e0899698a300fc6284fed8b4e4b527edc1b702693f5e08792929f4b1a1c90e4f938b1223927c7c58323613cf607b914690e7036443945f78cba)) (q (ReplayFast.packedGroup 6 0x2546451806b12de1aa44e889019396271c34c86c7025a1b4c3949051112e1df437982c51202398c83889511b630d548c74ccb9f820bfa4e5c8a313961a9c98749cb9146272c4e88615025a1b4c46191e11201272e30a806300c25192451c8a3025b01ac4b7812d13a2332c4e58691024a01ac4b78ccb13961b54031805f1dc2271c3558e5b1b623eaa770c06b12de332c4e5872b0daa0184760918b06aa3b8496c832d1df13b86030805f06560c72760c6090d8e22cc45a88b710ca219c3be92909997018c03086a90cf904b609689cb0e4a41444478fd500c2017c36a918b06aa230c6658359125e339e193831c999724044a889a3a32a098499f48c38d3e0b143659366825b1a7c035896f019a032c06480bb00c6018400c80250cfa1a9c4e386c7217a1c8c4478fd50fc2187434189a30b9e1cec4978ce726ce04b43b1835912a24654166821712020814760412d80d625bc03080630cfa1a9c4e386c70d3e1c8c85e888f1faa1f8430e89a30d061cec029892f19ce4d9c36b86d9112e1df437b88c3019602ec02f805d0ed216fc8248951232a0b346658ee104361b1c34f823901ca3fac90d87930e0e182c01e82fd025a1dca824c92f05a24122673c92f01960324031805d058a240435f826106ce2544168835905f61da417e823d0a7a339aa5ec3d124b5518633a94888d031cac340544f8b3652f2996c0a728c140a62cd944e9cb31dbc72c4a41a65a2902656c1c71959036e06d9028a023162c808545b8b36516a8fdc59723f53f0602b8fc09ed71c747b5435f834a0d7a997c71d265d536e2eb86fd0ed153662c287f2a9af151c2ff53ad8b1e4eb2a6ac2d905d1311610186368f6b161c283811d0a461ed462252278562489a6e5cdcb19be04fc71754d38b5e416a919c09b2465534635f8f3b0d05533ea5c82cca937021c04684a699fb33f4679949b1a0d533638787110231532e07680ac80070374001532b8b064caaa5fc143027a31f2a3fc6730e3145b60ee916ca72b4e542c4858f16e93b5e1ee947e9d9b3b34a5f8ed6a993186c1058640a98f06d483653d9a6924f6460254c59e52335411e8ee8a98700d40ad9376a5a73b5468382391e21480e10a94989b0b0b4c9014c639b0a32649698c62a9830f242888536a9570224045834a9ecb3d945f2858b175d3d962c4858f178d3c667a68f630ec63d9275bc08d295535960e383469abb056c0cd4d519aa23c646b282751d7d35466a8826f04ee35726a8cd5104e23adaa5fc7631da552f60ae819aa977405433e545b82ba516aa5cc2ab05621afaa5bc2ab04d552d60248076a9670d5483854b1809e18fa847c041211d52be46294ad86d6378279fc1bf20d93c26787823d1e8933fe7848cff047a3cfaa55c3970069369e24d8da718de05046c454a984462f8aa53c2bd06cd126e650849b190d328609e813f194152961d1846e9f5b0c8c7d6831e8abf1fac445855f066d528e15c822ea9434e242bd415582aa065c0db8118a93f1c6c491549d869a42baa4dc40d19f13dfe7aa8f7b0ec63dfaa39c1590aed373ea398dcea933523417454978e763ce438c549596ce16c45ac5493872a5232955c1070d11331e6638cab25563aaaa48c323291f044c38c5481a9023dd2a46c2d705b200d2a3fc3c929053ce616e8f38998f51fc663548b9f7e3e343b18fba9e730b7c01a4ee19dc214f47054efd9e7233ac11e8efc9997332c29e8c7c9dcb322c29e8cfa99a3334477282491981334611f824119a1522615d822e9fb31c8c7ec4c678e46319aa43c7010a4151d69398034979f2f3ca3a548582ba15eaa41d27305d60b5c01a54819ef21d8c7a9547f848608dc65b547d99c63ccc11e8ef6a60f1694983547b8b5614eaa3cc2110525244e2d78912a8ef029c6975473a8e638e2a3acbd10b722f62a39c13f19d1331e76e92ab198d51c639e8718a8df064c3b0546d8b3605642bd546b968a16e45a354698e72518aa33c14b26a5510e3919442a8cb1a9439b867ea353169c8d4546385be0c7aa2cd4591dba090466354618b4e129aa2fc9510b622532a2ec22318214c0e2c29302a8b7145c2bb5459847e092465b54578d92351a89ec363227951560ab8348a8a716848c1545181360b2c14748f380d623caa27c15f0af551361ca8402a8973c447a3823d1a0d51262dc850b207d50e61d99438a88f214431b54459e8a3c3c11e8d049df73cdc674823d1df54f2e9e58860a82b1cb485c8764a813160c28294092829510e396872f162151061968380a87f16e4a1ec50b2829484639685b90a1648443b2543ba876160c2c28baea8772f7c2c78bc0a8730ec45bd543787660ec45b944f38a0e142c5eb44eb89e613ac06a54358b4a14caa19cb2326a62ff2a18cb010b062c4a959c35525661592310c621006950be0af8346a85b16e455c542b8b06141ca14c5b92391509e1e28536a84b0f8c0198216a17342e42a154238a0e4726448888f10863f548e48564a843502486847838e461e0a7f4cfe90c61507e85a8d971169497e92f888ea83b441433d47358a161cd2a0dc20323d95066162824ea17716242d792472176416aa0bd0c709cd4d4692290bc84f7094413d47358e6a04ac9a854158e6a50529a8c5ad26a150560959350a827142c9a8d3510ac93f0e43687cf1f85350e6a1887aa8230d54a07c72d0a16) (q (ReplayFast.packedGroup 6 0x34ac6898c430dd2401469255a78cea198468a95a5847e34aaabecc43246e3cf61218d129ae3067c09c4133826634ac3e3c23b2202344a099d5970812459c68f8433088a34846b8865307121f1c8b38d1f01ee020c15380590ca6223425e838905de04cc6888d1b1e7a347403c8409088a0fccabe8d24ab471d8c6944d8f8cbe363aad0c6a725d1567e2128c14ab3b567467984131f295676205840f1a0154c612482431da951ce2cd9472a8fb169c25052e3a5c6335a6eed47d1bba11e4692547d88fa11cc69143e7809e0f9a95dc2ef11193b2e34d8bfe9aab48f491d82908027004c1f84cab99563b2c77b823919c532ae6aa8241047632aa6aaceab048e32da62ace851c1a050465b4c4b869606fc1a24c4998aa3554625823f1891355612082491aa931566b3953118a94ad6a2c947c8f1b1e3495d8ca4a35f39ec1208c929d53091c11d8c949b67080c3f34cb58a0e46bc2b14ca98b9a397c06a4c5fa56a317c639823d1b79329e08a816898bf36cc11f8c5e9307260c65a8ea9194e260c65a8ea9195132d64c18245048e08ec65a4ca7847e329aacdc4870e915666209840b19e9565e07b8078ab2b46641ef55938b22164c5d64421884218fa6dbc58b1b6d564626e85dcab1f141c08e8522ab1b168c1eb949aab17151c6e84db3848209246d94dc58e221c5433c4da1827e371220ac685082a3682754c2410492091c75455898a161592ac3d249079a526a6fdc7111bf55616689862d1a3d560e2e795818b2a15ea49cc0c7018a02340458938aaff20241f9557d901e3cca875c08b011243aaaa7c71105cd476630a954e917b168c1eb88bd23b155eeabd8a1b0b122852abdc58d0b222d22a6fc0310a2a45eca6f8574aaf329242c48a60aaef16342c48a44aaeb55d45ad858d143155d62c38581143555ce9bb825d27054dde01a816726ed55c62c585931435084e1ee8212aadf0d442c6881ca57b1b1c95e556da2020e12ab5c2bd0d7d55a626690f6aacf1b1c3a152758ae6403290dc6c724351236366848d24ea18da43bc78110ed55960af931e8927124c07984c109f5558e0ee85feaac320143fe555f8d8e1b245da555d8e5e0d641a788aeaab7187435f555984c209a410b55578b46470a9e3c733278d555677b8e3305ea3d62aa9c1b521dd554615c907703f308b40fc82e6aa9f54343414323863e0c8c0e19491026955368f9916aaa971b4c378511d803e4472aa4c2d705cd551e10892ea8a63168c1eb8530a44f134c9134f2b88ce3caa953c4d3099645ba6b2c1c11ac93b9e11192a69d6b169c2d0859b1775260e4c18eb5047a08e47614eb59d6a090c77355458baa0742aa1c5af25c140d639385ad206942e639690b90ed1532e2ca85a102d520061c5845910020ef2022c0452995550602591b6aa7f0d641688334aa7b1a1c36a872b206d54ee7a7864f1dd13cce0d280e90f353aee75d8ecb1e6608dc77b4ebb9d76091411d8edc9d773aec11f8eaaa80716bc7ea884128061d92a9cc5a30a7154de38f8591103954d60108074aa671a7ca994ee19dc21bdaa99c6990d22304aa98c23d1ab554be66f81411c5d07ee119822f061e07eaa96c02d07c554ae01c809283fb07f41355529837e0d048af5527871e158422e552583ee198c11755238ab605aaa90c65d0e31547e1c784b507e5547636586c7152d546e1688336aa3343c48c654df838205a2a5fc1c502713186a6f94bf18c135c625984bd1ae1545e09e8d1aaa2b3bb417a8f4eaa27200c3c7515981f24562a88ca290b5e289aa87ca090446297aa86c1f7056608b2a85ce3f008e02fc8045509819e04eaa83c1b7032d541609c8137017a007403a550389920e74203447f88fe0a0aa80c4bf0966175aa7fc05700b20bfaa7ec46722f553ee36b85b50ec917ee15d82328b87170c2fd8574a33b16b48ce477f8efe3f4a827c591209d4d462829350a9f31a5436394f78e3a1d0c37f90188293052429454f5899611baa79c5c102a21eac42654f18daa1a34731526986aa21f493454ef96c60d6458d54ed8b4612a2a75c46d0ae942868c590a11f4953a61939060a9cf0d3c40e49238e360d3c2c98922a9cb0c9c8a754e3809e3ada6bbc4931aed46e642a88b32372175a823d0470ac94e862c7886f274240c2497c92f23551dee397877b20b5422e0da808901fa422a9fbc1b502d13826704840727ee00cc1878230a9c312d41c783f083ff09ac0ff86bca1ff0dcc3b04e71836243fa737c0f30982124c055802108dd37ae7378deb0a7a39c2a6fc1430282360a93cc6170d7d316e2cb8c5a89c3138436392789b5318748ca4ca380be328ca6f8da90282362aa6fc13f0286380aa6ec72d0ef642d2453c6c9114d51963888346a67b389c29e8f4e8a1b04142868542a58338c49608ce0a61f3d6c3298f4ea5b3115435e5089a1120fca750c58b1d414b160a690d0821b04340828522a54f0b4417d52918da6319a7cbc40f1f2d491609685b10b5e2682909c06b23c316c44b550498b6224927d5c58926793b8690987409cb704fc4e8c13d1949272e65b865319b1271e21d853692df017c02e8d8d0482315a4a8d2450e8124be4488901905e40c2451c73b254d04b609688a300c6018448092c513a124064a88901125d2546451806100be0b4c39d8327064504b6451812d0cbe25444978327254d) (ReplayFast.packedGroup 6 0x1e643bb879b101e104c03895fb1a1a572c68a92bb0271481602d8c810f321ddc3cd880f082601c432488752bf60054686813905de089490255b3855a0b344d682ad04da132c69190dd100e426c953923d045e345c0f195978546095a4d6c649135a3454890c2ad1aaa0b324d6c6490ca626b46964ddd81f201e23e3c071052a0a74ae98d18872308ec11f8d13200634620cfc7771ba501c60388c43033e34841c88d2680e301c468a87c7033e3484afe8d2d0cc2346c693842f0649320607280e92bf11f1e1208d2a8387020c0428d170d72348a0cfc7c71a4a01c468a8059033e034406784af190234340e181bd036e34746878d11054a020407487951012377462184132242349cacb8d2d2baa0fcc12083891a5610ec68f55979bba57f4621512180e234546408d0d03863474152819f037a343c04087c71a4a06dc68880e900b237746218413095e1e544048d272242194cacb8d2ca2430fcc11c82410712344c68d8d2b2242347aacbc0d1019e57526eecddd2c114a5e20591329bbb1f1c69284af190234340de8d0f0102067c0388d1500b206dc68880e90386347415287951012437c6934c818f8e349425780711a2a01640cf8d27190234440748ddd0a7a34a40e381c11a3a343c15280810f2a20240a08c432c12437e2048447087a34ac86f8d1e9bbb1f1c6928c811a2203a425780711a2a01640cf80bd0282310cad98d1d037e343c04092971bba1e5440483f5081201e26eed2970f8e34946408d112b6634740e38d290baa12bc07481411886349c0388d15054e0a7c14c8d2d1a2e3464acb8409087a0fd468f88091052139c35c8ddcab2f320468881412b2e310a94bcc811a2205046218d2700e2345405e9296ab671f1c6928c811a2212bc07481411886349c0388d15017a0a9400692978c9e4a5c6954c818f8e349425780711a2a56cc0da81bb0372310c6878d291a3a039429e88948f8f01c468a96051886320469587c7190234ac038960b847e3452b04c0bd00f1581e68d836918d15816b028d2b1903349c22080d1017a3202b02c07104823452b01c1411a19580607380e32bf33444adc8c42a8c356ac68e52078cd208ba1c8c0d1017a10c41c8807480e301c468680bd019e481c6219009003e56b4116520780e2343406795fd1a5a346cafc830d1c7d01c6067960105de01c462195fd028201b46968d112bf206d40dd81ef246e481c69494610c923484738853d09761e8c40783f4ac0302f4067822d003e07bc8048c432bfa57e4696407180e202f4b008079088e349ab00c229024234ac1848d19048a43846894071817a033c038822eabff12f469655f99a26091c1218d2b2bf23462afed5fd028234340e18d1d038a568aafecd11037234740dd95a2abf714f41fa55f9817a198c8a0923d052157de62195f584923462af9c285059957c6177822cabdf349407f82431a3157b68048c42ab5f19d4ac2c4d1080d4a560e1813a83ef07dca8695ad061147ae14b82a31a3234b407f84c721d911262658d28861303dc156822f20121cec68695b91a2257846958037008e0124ac28d1b06123474af68d1f1a56349420b95b91a2203a402b80f700f211242188d21095e0e248f5880710121ffcae683bd1a2e4a546ee44499a4a34ac22486752b5d57b68ac8d26862b104c07284af00b60ab47eb8d0f0102572c324866307e634b440495ed062a347415481ab0f2957b6116802f026d572e156923b0466572c68955eb848e344c68d830d20e9579607d9106871712b41c58458ab73346cadc8d2b2206344c12295e4aa6b1d8c6964ffb885a54d47fd55e98ec634723e3c7c71a31579e11d8d12abc708fc68c55b9ab7256ce68a95e3046e56caaf2c3751a31578e8818d12ab9f004469282bb1a5a4b4606980cf0ec634a4ae785ce80230ab468c82bb2b6d00360d7805705ea002c3ca879d0f860044112400b80160034968528f844a1e7c94755e18346069468683151a39577e1238d2aa91f0444a4755dd8282310aaedcd232a063482adfc1412b7d57661248d2aab07071c35c95830ba1575e07b8d19086634ac11f82451a2a346c43c8d12abab192436f55d380ba03dc06a55d188263494ae7c5e51a4d573604182a10f29569e25784ad096212cc6908d231a5234b40469503244e569c68c50f585320a7c68c90f51a2d572e11c92059a360c3468a439b873648128f5c3f323d619243278d2d1a2a01c4a4455c981d6016c25680850f2a5494ae2c6ef1a55361eae180e900b612b404290011a3254946c395c90f29400624e8d269b0f12b41c7880907e61924074805b010a54946c38d29034e17543c8882520021ba4ae24d879b0e57260d181a11a1a571e7eb8d0e9b0f549402d8085095a03a43c988150f22361c69355c59a5a4c9605f80c10dbd361e223902b1a264c9469095c50ba6205c03c8d1f017a03046c38c16a64b44b43349324ab8b12b441288171a3e485c20584e6aa4b0a5414b8299053a345c68a95251a59570e2058d1f0092102403b5001895e139c8009216ab830da468d55bf82763432adecd132b77091468c55b9ab7234b415d8663045e007c80555b9ab62346407a8079088a56d2adbc6e91a5956d63748d24ab673464ad8c3751a3556be3728d2cab5b0c3468d55ab8612346a03dc38f0716348468f842700f556a611f8237047a))))) (q (q (q (ReplayFast.packedGroup 6 0x19bc15d86770cda34340d480811a42015c05a8103006200740118029005e01c405b902118d639c469484d30ba2145ca4b822c8cdf53346e286790e26046203ac07b1a1a01d43378d151a360bd468e95c322764532337d13b188619bc03a82ef005e19a486195f51a5544ee03a82ef00f6343401791eb1a3a0bd468a913b045a10b40088d24a3d744ec3378023005201c41fe84332bae34ac06a82af0572582c68c513b803a01da63cc07b1a1a008c014807118f119be018866f080d31e689d80ff1a3a43b417a8d148cdf01d41778031005e034c11a8d15080647aca938c4280eb00c433784c309a234946968d2700ea100c21795fc80eb19bc2678d2900f6343425581b10986349464080b50992348c0428d2700ae1e643bb84d11a5a030400e864907fa01d462181411a3634443728d2b0cd21d3468a85570aaa374c11c85ef0a26345c11e8d130a6e31e468c466f806219bc1ff552784825486ae58d2a8cdf01ec686802323d6310c6938141085210bc6888d251a56569c33795f4a3d710c4693466f80f6343402b80b5006247ac15682af0556345468e8d17035e020c3378795190234941ff84291a4d1e7e3cf8dd2a3d701ec6868023005201c4871c0d52ba603ec807cc4318eb05046884c6b805e57c2337c7c321c6374a0d0c2ef046101ee03d81a11a5a0aec68a801d017e0ac468c8311847a57b20d0c1a100f6043c68780810226044405a83111a320aac1568d171a2a19bc63a8133188609046958c6b0cb63482635cd1500b212f43c980e118d531d6337807b062234641568d1500b2043c68782ab1a2e068404080b523d61e4c0998069188519be0878d0f00f60c4468c82af1a3a0aac68b8333055a34540f480b521360962188d5a91a2a0c44621802f0222044c1248d2b1a360c3411886672a410c4603d80bf2289068603d80d3021e343c0118029034206ac6888d1d2b72419415c8c75188501ee1888d1d0cde3454ad680290cde345403d95a31a56044c0888d8f0dbd01ee1888d1d0cde345402c810f1a1e020405a84ab2b5e01ec69095271a5a134c2668d291a4606b42b0838f2c1e1e6a03dc66f1a2a56bc25580c10622347402c810f1a1e020405a84cf099213446948d231a5a06b42b0879b1032403c03d95dbac0e310aae1c3691a3156be1888d1d0cde345433b95ad9a5a549ead49491ab823462188c66f1a2a01640878d0f010202d40d583110cee524425584d109a613343cd8d211a52348c40c9526a9230c443378d150226044401494911b1e34acad1c071047e090468c95d31885524636f8310a8ff34648a6c23d188519de011802900e2035c64080d5098e3492188c023005201c4696831101ae320406a8d25098a568a188cd2d0cee568c8f58031229a348468d94bf0cde34543298059021e343c04080b503561e643bb81130222007417783111ba6089438c8d1703ca56a46898d190c2e556491051eb897a12e4aed467780e219dc39d81388cef044c088861d0e3119bead6947e859719bc33b8718816b0a5401782cb016a08b2154cd2501fe03e4afb40b5855234b4a488d21059602d4081802900e20bbc16f95af0c92198c36d845b1a56044c28b8d0d0ba234a473891250f46348c40786b92bf6345c20891eb1a4956be16582952b0700bc11742a985960a54017822d0552560c68e549185965244a3082cb00620aa4ad78d2cab0756ac165549185960a54a3fc02f0459408e097902329c1449e20995c318851176117845b8cda51fa165cd15053e345c1528d1d05960d04a4882a71a5a01c422d8d292b06145c2e8445b9a2a0a7c68b82a71a5a1ae469182a51a3a0b2c1a08d0f065e524401190f51a4a02d40818561224e1ec440c845d08b60e3c90b8d2122f2349a165cd15053234640388029052a52441528d1d0046035414f8d17005e0b2c81e54919a2a0a7c68b82991a320a9468e82a71a5a0a54038961106ce0dbc16f8d1106d21adca4883192a2e3432b08c2a71a5a133469184d11a420e3c2698d29053e345c1528d1d016a040c19783411a1e158489387b12c1f206422e50f5854e34b403884c721e947ae8f5829f1a2958360d98d7106163472b04c1351a1958160199585080634b4ae595fd8dca34aaae5c42f1a4d4a3e153853d0ca64a3aae3c4b3097a12e46928d211a460234441557f89660aa43ca4f339a3a06bc68681ab2b8d19660388134862b347c6908389095e016c0468409190201c426586591a5a56c4688831500ba03dcae990ed21e20abc68a8d171a3a194c0d2957f2b990c5604686591a5a56c46888d211a3e102426a8c43089a0c5432486531a2a17dc91e86be862b0e24257805b07e605044078d1b1a1a0c54a5f8fd71a2a0c2c68782a71a3a020479946598996348468f84d500e20ac4ae9844d0cb231aead88d108cb301c426582b12ba6310c63581411a1a017c86a94bf003a00c40898659292d31ae01e8389095e016c64086b9225e345c68e8083034a0a843c981411a1a572c86a8d15020631aaafcc4d100e20ac492695d2864b19243278d2b088e0c92aeac44501fe01e2856c2b12159401611b823f1a26401469552bbab523462009c01303664816ae08d1c8027104c64084bd00b60a8c04180b70f36408440792052576194c68a8e0f05de572c686853d002639c295dc083054612f4902805b1902) (ReplayFast.packedGroup 6 0x343c00584ab097a12ec25a84af1a5a34a46918d250ae611bc4cb84eb09de0aec1588d151a3237748a6400d9a4a0c0407c900e8017003469681291a2a002c69480230052005468895b9244e51fa00ac0b3001a34b40e1800b1a5206840948d1500ea348403d8d0d00ae02d400e81a302821e5462188090bd9003603d8d0d003a04bc68c800d1a2205048168c42801b02cc0058d29025e346400a807b1a1a04a468a81a1016a01d46908653001a1eaa097c1292b523452059c0150252345403a8d2100f6343405a80b302a634b4329800d1a3a0abc95d40b381a600540948d15001634a403a8d2100f6343408180b3190258046928d1918f20ac4155812f1a5a345c3d08653033d054e00a81291a2a01ec68680b502060af415b8d1d1a2e06bc17a90fa802b04a468a800b1a5201d469080711a4e005464096010342349468c80d30bca31e415882ab0b9234b468b86531ba64b9c184401580f634340948d15002a068c0d78d111a3a56e4621823d06de346200ac1291a2a346c00a8d1d1a4e570c11b823d047e06a4689401580ea348403d8d0d1a4e04a468a800b1a52015c05a82f506220c5c69681c309a61e543c98809002a0fbc0948d1500ea348403d8d0d00ae040c00e821d0ee6019c0a98c42802b01ec68680b500ae1e543e188090252345403a8d2100520894ad1801503ca34ac1f98d1300da40ac6214317862204a468a800b1a52004468780751a4201ec6868057016a008c32983170f2a20243e195a9044a346400a81e522120fcc6898d25082644046214317801634a40088d0f004600a403880851a46132c2b9879701a90c4618b8d19017e04a468a801d06210c5e0948d1500ea348403d8d0d00ae02d415882ab1a5a345c329808320fe374a094c00b1a5204a41598d17010602d41568d192c0201ec6868057057234740d7879b10320c2406980710ba10c260088d0f00ea34842ad8573113a348a094c00b1a5200446878117022a01ec68680b50206008c014802f00e2068409483091a5a116c0e184d3046a0354177879d034634440ef85ce861304a418b80751a4201ec6868103005e0c2462184132b0619241fa880b204208b4177928528c104a618b800b1a52004468780751a4201ec68680b5005e349c094845d1a5a0c2462181411a22179c1fb8d230cee1de222ec0111a1e045c08a802f08b90c260088d0f022e01ec018801d004600a4017822d045e525c32e83090dd234621fbc4cb24e90c5e0058d2900f63434011802900e2349484a84c51a22035407c95dc8343008c014807101ae320406a84c51a49002e017800b1a2a19b415c95f10016345433682b900f634340d880751a4214f40088d0f022e045405a8103005e39c43d1880f03421e740418085001e345c69183f70c9208d435d83170e31068601781a08cdb002c68a802f1a3a19b433796011a320ab40d0c1a10cef1924117466f9a3a01d4690810300f6343433681b10a7a02d43ce81c32a6919b60058d1505de00bcae7822c801701ec686800b05ea1e7c68e400b8cda346403a8d210cde34b4329867700f634340d8853d016a040c0d0800b0f391e7e33694908cef01d4690807b1a1a040c15582af1a2e347417a879f1ce119be3368d1900f634340d880751a4214f405a8103056219dc0e1879d0cde0bd43e0cd110f570dbc68e466f8cda3464158867700f634340d880751a4214f405a81030f3a1274a8b466d80f634340d880751a42015c05a801d2c0208f462195a91a5a070c3cd880f0bdb349c0a9d0df00ed00460088d1502a60cce68c82a9846e344c11e823f1a4e06a6621902b1a55054e0a98d2d00f63434011802900e20ac433b90e302a634b403d8d0d0352020403a8d2100ae02d425584cd09a6131c3cd8d231a523494407838f0a7a449c1f841538022345495d85ed01a601d469080111a2a01ec68681a9020601c415582af1a2e34740f4833305ea4a3c44682a91a52349c3e08c810f5634946d681528bdb01d469080111a2a194c03d8d0d0cda58040d085ed1a3119b60088d15257601ec68680111a2a0aa42f6cd1b093b0bd41b48d1c862b437469142a980ea348425e807b1a1a06a405a808100ae1e6c40787990eee004468a8653044a56a400a81e51a320fcc689840900da400c62141a180ea348403d8d0d0206008c014807101ae320406a8d25098a130469491251a4500460178011034258042f68d188343052c00882a9005e0c5415982b91a2e34740d0866e862b0044ac142a980ea348403d8023005200bc03884ab097a12ec6968d29057608d406a82df0232145c3cb4011805e004415c95ab0459004603d814b299a00bc1548d2b00223204b008d251a32430caea82df0642310c1ba80e11a2100463248d1d055234ac32e86630cda01d46908d2d097a01ec0a594cd1a1a06a40408057016a040c018801d004600a401780710f361e74407853d1a52349c00887f71a3243f4861849d1a4a0b7ca4b832118863f2c3a690dd0aaa348c21d83148fef01ec68682a91a56198c696865d0cda01d469084bd035202d404081030f3a349c29e8d29254e01c437485cf0bca3492337c07b1a1a02040d480b500ae1e643fb9116802300449688d248cdb0bbca8686be8553052c03a8d2100f6008c01480710d0a19bc15d866d095612bc15480d48cdb01ec03a814b0d0a)) (q (ReplayFast.packedGroup 6 0xbbc0a98d2d0562035426c836926e9054e68c8075016a345c14f80b31a4a32040088c4300aa07dc04187950f86374c3cc87d503d2054c157825906b234720fbcd1b1a320da479941c3816a345c0f4829f0022310c68d80b31a4a320468c801300aa034c25584cf09a234a469681532c1a06c4686415381061e643ea84ea816b004462182390bc902ce68c81331a56004c261842b0165004e0998d2b002602d40a941a1886e138a0a9c0131a4201d40388d250342348c0a98d17011643c48768d1500be34340088c4303861de415292048387068c0d787c082a7348403a8011188634940d08d2321ba20343bb81531a2a0a7c6e981c30ef20bbc6b88d0c82a709440d08013026634ac03885f702a61b120d0cd25002601c404690ed1a2a348403a81a11a5a0ac406a805f1a1a070c35c8d16838712bc0088c431902015468d83691a3a3ccc17a95cd0f86374a0d0c4af0022310c6408055001601c411c8d131a360dd41b48d111a3a069418d8d172b9a1f0c44682ef2b7d004e69090e7095601d409980111886068468a95b11a2203840fb8d25002634b426984cd038634a46918809010a456c90240138022310c15382391a26346c14283691a2e3ccc009877907dd07de0088c432b62344407084ab01a603340638055001601c487e84c121ea34a469181a7010a1e5440488892c11070e0088c430252133418a8d248343439c0998d2b1aaa198c69681c3034234920e1c011188656cc69480131a2e5434ad881c280eb07dc68a8649026634ac03a9141059a34b415586531a420914358897722550916099952080eb04cc695824500ea572c6904075826607dc68a82c9059634941368011188612bc4d683111a2e0a1403a43119a5232040088c4300aa020c14f81e92b8234740d987d0848b04cc0fb8d1505921924695801118861ac41228d210ca634b411c8d13050a3ff4266912a848b19240388245099e0c442688d2c862334a4ae095e8848b018c12280d4859719246958071025234b43298d210986220c2158245805a10020fbc649224104ce0088c4302663454af58d0d1a360dd463a413380220904621401186221924122813300223462099c245026634b41928d2b249a017403882cb1a4a131c0fb42cb848a0b2c69081331a5a493402e807108920aec18b80d4848b0c4432482cb1a4204cc69683251a564934adc8d1100ba002c05f80f701f2346469284af0822103468a82451a26346c0238e3f03de0c14af0803508b60e1c1d183f31a462024ae4440d864a34ac06080bf249a568a188c3251a5649341888d15081a02fc06095a28893345419295a4881b0b2c69083251a560c4468a864f2bc600461658d21026634b41928d2b249a56e4688805d00e20044158845d1a4a03546918c81095e1044269838f1a520fcc2ea88091052139c90b839180924022188c1331a5a0aeca449237003e344c80483251a5603dcadd42cb864a34ac0998d2d2bf234641888391064a34ac0998d2d2bf2346416580bf246e582a1c8c3251a5604cc69695f91a3219d4b0542cb826634b4afc8d1909a20c94695924d00ba01c40fbc0d50576582a099c3251a5604cc324864b1a420e4407c8ffa82670c9469581f71a2a579c2248d250596348425e83251a5610e468f840d07120fcc406877703ee345430f80f92b52346418d8d170266346c24e8d0c8c3f03e41928d2b1ba608fc11d8d170bcb3464689831b855657ca0fbc1f707d20b2c69084bd064a34ac2248d250872347c206838907e6203c02d95b91a2248f468b82a3063657843cd96011a3248ec2f2431b864a34ac7078e012b7907de1658d21097a0c9469584491a4a10e468f840d07120fcc404805b0da64934adc8d1100ba002c038867d03ee011c0f780350c3e19e418d873b1a1a41d4a8690770346346468b8d1d2c0257320fbc6d3064a0b2c33e8d2b1a2617940fb95ba8bdb0a743ca45e5864a34ac2248d250872344c1658d21097a347c206838907e6201c84d80f91a2e56f40f382ad09d70b34136959688930c94afe43ef8892348a165c2cb064a34ac26183918dca3492165c3251a56493402e800b0722346411f82451a2a344c68d804703de00d41cf82e5059638221c8c3251a5649343e395b91a22017403880f721e2574c8768d17055e345404181e90266347402c83911a1a069421682f51a4a089464087c32afd0c962f28d2d064a34842198c15004201da192c5e51a5a400468c952509d6349464095b91a22101c68681a300ae12bc69384472a2e52d48158d1f1a2617b43ca880907de0fdc1928d148bdb020c68b82371a2a198c91e45e5a0023464ada84eb888a377222ec4cd0562574a203c00b0cb10fde257840b21510fbe2578079102e01dc05f8d1f003e102c1c4822f0c920fca18bd5b91a2213346918d872b890c461228d12861348ec68995df2c0a481a10ec071099e0c24156821d24fd0c262678d19080e00cca4495b6843b383c0f2c0fb038734440d4cd1b061a580a0d0c4c122dd067e30b86448253067c07c8c430252346469584c7241e02fc33186de833f04a468c8d2b098e01c40a98d15047a401462141538576198c93f412f872a567a094cd2b098e03fc05ac07b016700548a48d1a80f7110469340758472344a00ac4fb0b3e13fa008c0ff2159002e0388029004600c403a8d210022) (q (ReplayFast.packedGroup 6 0x9447ec81478da61afa070c7110e1e0c249938505042605cc3908649059614941d883ad235622643d2888f107214140958147028a15142a180e1097616fc84481d088bb46ac10987110eb60d3447282e908b60b2c5dd8b3d02be4fc2165c71105d21cec39b870f0b4e3fd41bc85530595116e44788390e425122206c315105e1cec39b87110e1e2ecc2d3840d0eb63fd41868bed0893154c6bd82e906f20b2e165819d214a126a206d32f0b060c345f643158d361b3c18a8bd1064b163c9944315a17a223c367882f04261c8418782051fd61c1438388390fc21c84387812b28920bf42a18bd906b216ac8df8b4884271cec585869f217a2244432882f04262c6c18a8a750d9e0fbc580830f06490fbe388870f25860bac1d48c44864b1cec57b821316361a7c18a8a75217a223c41c8fd511222c2c0b98721061a2c042828843105e2c4ca1885b91af64cbc2b292e120c614341a693a4862b1cec1098b1b0d3e42f44488843105e2c2c1928b01061e2bdc39d8b01061a0c549dc8b12862b1cec5858b010a0a0c3418a932c864b1c3c19283a925850c9639d870f064a084c58d869f217a225c3be889110ca0fbc96144079b520984369834506aa3f621f7c73b07a60f2c1e08af70d9a18dc10183ef0803556c14686d324cd0fbe499812d04be51d2199c5a526f50c9638787370623169418b42138d3e42f444b877d0e761cdc386870f06222bac192833304260fbc57b86c909b61bc436985a5025a1cdcaad916f04be155c98443ef8aae14c2199c3250e6e0c4439d8aeb0d3e42f4448882f16162c049d68af72a8e0ccc10895a08667029c2d3863d0526454c4e643258e760c44575869f217a223c7ea8891105e2c2c386870f064a2c049d68af7066618fc1d4892f23b650c2199c73b16161a7c85e8891105e0c44575832516024eb457b850510861c443878d8f22de0c3418a43258e760c4434f90bd112e1df43878a750d962bac96183d715ee136c9ef43178aae14ca188c69f217a2244417873b16161c3438792ed0d4e2bdc1888b0107a24b0a18acb132862115498243118a0a163c29083a9076618fc58d430d8e1e53f48e3815906190c3e28283b30b1e1482184d1bf061240a2186d2a70b9d0c266b2938886030f2c2ab42cb826e04e48f4906f003a02f40aa819505d61d7c2d3915d07050ace00e939a8553098436142a7a66e47b214cc4670d8509de10782ea84eb02a40799038848b55e42c8858d17c9089e1138034845f028c00882279f960f14961421d81764dfc07e94e3094907de9c5938117c907963af84a1094e070e07980a8835f4f643b241a9896206cc3c841a180ba10f4983415381ce17b2099cded02ee34ca003c4b101be11d42b081510f621eb440c878b08ae001c04a412982523c6c13a8ec2825309dc1388eb881671d7c0ce407b81d2452a03acd9d1a6901c60268eb680271b7c26686c28023021c05194c2801b11848b7400b8016003468a8299054a481468c400d801601ec68e829b001a3462005c011001602cc6908013018202fc05c807101fe571c6928d2d02523454ad18d2b0cc23ff2008c00b00220ccc68a40118026004462180751a2657bc094c0b31a42004462184b1096634a46968675043902ce2038d0d00260044257813280eb07bc00980bf0022310c11780751a32092469587af0cc657fc6904075802602fc03880ff2b8e349469684af0cea3482005c00b00ea345403dd5ab080e34340098011188641dc689824300f501d600580112bb5002e2038d0d00260044621800b00f500360088c430026101c0068d0c8017002c0088c43048608f403a8d1303de345203ac013017e0044621823d045a3452005cd1d00ea34542038d0d00260044621800b00f73464006c0fb18e9002e00580831a2e101c68680130022310c09480111886092469580b32479002e2038d0d035e004c06b80bf0022310c02a87951012003403d800b1a32347c12482431a56344c3d792371a4219241fb400d880e343400680128267310c094c30118e9002e0088c43002602ec05c800b00f6346468d8305061e3cf40f7839a80f7004c00881e5188501d62038d0d0026004462181411a2203ec6344013802601d41548d1480eb004c03a82bb1a5a56d40098011188604a4124807b1a5504a600980111886576409490f91a4104a60088c430252004c0998e011e7904ce0088c430352344468d8d270e9a17d42ab412980ea0aec69682b31a2e020c15c8d1d052a034c06280610026199c11381331a46068468f8389025104ce6968d1701060e3c094c649097a58040088c4300aa002c03882431a26346c05a8d1f081e0fcc40481350f2a06bc68640b585ca0e6a03ac061002658040088c4300aa01c403a8d25211a348c04280b51a4212d41c78249048634ac0948d131a3634b491b88791c7e0c34182830f053a192432e8d1d1a1a1c640d7879510120fcc4448409081e34a46938d1f2ba21d3496540b580ea349403080710986493406a40758026004462195d9002601d4059c6632b6d01d600980112af9004e0088c431a3204cc69580130166349403a8d15055a19a418440758166349468c801300c601c40e18075096612b46968d230562023406a407583ee070c05a8d17053e020c0088c431a3602cc6928c811a32004c031807500aa01c43ca87c31ba6) (ReplayFast.packedGroup 6 0x12c0cd47a39dce21dc9e3462185a6361431047a1a3460844322479f85d238b416c81368f3b08443c5ced7033d1dde28b85151fed1dce5e086d1158d1c862ec92770ac51a3e2c085af2472159203ac68f00e91aee019826b056e237233bc625053119d634a90708ce719cc33a8c9704723a0a33ac243046e3252339ce7d192608f473d466f805e007410b466d808e01da334c6990d961b546598e1e8ccf0d3c6a3465d89ba1bc2321c21523d9091e3218247235e19742ea8eae8cbb3acc1208cb0848f3aa4123823b0cb333042ea8cbc8c87190c7408ed90baa3b42321c6430cb208e474385d51e29196665285d51a15190e9518f0c8c3f1a7c82890c90499184e91f86428bef0ecc17b45bf8c2a1a9c9d945bd8ebe12a22b5c5930d921fca2a2c20f23d9136e2c884da89c7164451344db823a46b2267cacd09ba2aa224dc08d09964892137c5ad280904a60948d671aa609bc6af445b89de401a224ce2d1b9204fc66e440d881a3ee43738f42881b1b943748f4a880f1b243638bbc87e72fc42d88c02876340942e743afa9121afa1c9cd051a121d8c6744333ab3a106467c43178c3a185c356430d9fae0c82184c6c70d0e182437892650c5d0be62678f9a859754bc74942818e7647a4837946484270b648f141d186a21b440488593050103861e5953880231c3c388870d002203840e8821305f209b418494ab0b4a1cdc8d58891112e21943be82cb18020c34a5e833317222eec368831702b60aca165c6cf05950cce39b870f07ae4bb41994317825a102419983dd079200d426d82690de20c463699278861b1c34342863f07a21a8c5c842f98b7246ac3c18c6711220d543698843068e052c96c856a85e3142ca14422782965042109c1d10e1e1c4407083090022084c11384071581089e38791ab111e3f54961871105d6013ca55812d0e1a142c2dc905b23920d542c28de1068a056c0f8822729c60aa455141d18e1e1c4407080110b4a1cdc29992c303a2101c55c41d1a356224443283a90aae0f445fa869b13ad038600882130e6e1c3c0708b5305a20d6418885a50e421c3c29992c3084610ec8d58fd9111e1b4c3f0906b0cf90386070870f0e6e004410987211fa6224496181d116c6223c41c944916b60c3459e86cd10ca0b2e34d83ee83a316941e8831681c31174109401184261c4438783af00220c2424d8213075e1c8428291ab111e20e481f83af2356223c41c88910a0a1c3c388873b04260384008830905961c6c39b87210c9216ac2de945b28e604ec0e8835905f219cc1d882f505e207ac2a2888b0726103420483f30c26201a206c54f165e1a7472a43b18aa604ac70942f98b5607443b182130022516c39d870f28e604ec1d787370aa604ac72b41d18022166c3878577029615d41d791ab111e1f84388821301c20c240e882cb0e1a3f64369840d0762086409582f8876352ec9768b3d0b1e0ec2206cfd90da646ac44887eb05a2127419d41d188ba2d8a008c3af01c21cec3888011180216e48d5878309c653ba008c2132356224420687eb05960ebc096870d0e224f24224875b0afe160c99389b70c7e3fd40e883c70c823fdca4c820d1aba0db400844498e1a0ec649783a90c7d0b2e10983af01c2116c34290bd11221fac388870f089216fc2cd830905961a9c1d842cb96c60b2c56443b18e1e1c4410983af08b616fc1848685217a11744478fd5112220bc5978b49275a0ec222dc68508b642f22dfc4490d0a42f4448882f075e038439b8711158230045ec86a70a9e2e449e493ad058a3ad403b806d199e452466f44498e221c3c6c78da90891138e5f0942b180111261d7821308ba1a1485e888f1faa2244421882f075e03843878b4916c61a9c59793ad09c60ec68ed8b3c875f0ec45a980e117ea2694109812d0e761cdc38883af1fb20d541a3834523d2056ca8684490b7e17b6134926d228516fe5c5854f0d4614c678882f51ca9112639b87110e1e363c353854f1e260bd472b43af97a21c3c38883b116a60c245f6858301c22fd439d87370a621a1435390bd171622444178749075e2ecc2d384491fe914c6387871106121cec36991cf24f2543433e94bb25da17e21d8c2131192084c1ac82d101c22fd45e887370e221fac9e485531b3e3f6436983b12a8e2ae41a6953f093b094493c43b18e421a9c5c5807700da33a466f836b06da32843b087450b362fb2070c72101c222448e840e18426127422e8213093a03841d887eb0e222ae429885be8bcb16ac3bd45bf84260d6416881730e4246ac6cf87831fb2223c0938123097e17043f094f3109a0bec19d909b053f07a414f82568a6320bc3a483b317660ba4286cff509d70de44e644e38a0a2d6c59e85b90b061d242b183a908aa4cb224ec21301c20ec441787110e1e1274271830f0e221c3c184830d1679138e1848b52893b1c4424e8ab9080e2d4a24ed1ab04261c4424e85b91582101c5ad449d8a0a223c41c8721207d0ec63908bd1093a0ec45ec449d97a21c44387830909372d2422ec35905a20c560958d9e81c3084c18a80e117520c34206cbd117b21c841d8d1ab111e20e4a2440e1862a20bc3f582130e1e103422e932f0afe03841d88b3d05964c9a1d8c82f081a0c5422e932f01c21fac109870d061a0742165d49d06b2052c8e9878283a3160c5ad953f06b2)))) (q (q (ReplayFast.packedGroup 6 0x438e134834a9f47143c7e84f978e4e1ca44924dc7869a0d3c4fe44118822340c7cb8fa29b8b1c5438887170cfe4fcc6e24cfb809e458a0fec6bd0d860adc0fe4a6981a60d9a208cdc7082233ea4ffca6906a227fa86fc3cd0c7d437635583d10a961d3c3af91fea19f169429c50c98e1a46f2863d4f114e942fe30d81ef0c8142b623a8872a15329542dc8a4c9e931b943778f48a12b02248b950918b2a167428c46a18d321a82844cc090b5e303a840c47d0082102c1c483f72ac20ef283fc57109965292835c14d281d41763cb85fc9f133e243748f36a04714f48115047a9d2542a822c71d0e3e2fa204bc4ad08ea139c8638096a07f151c2ce8538a07b3f2c29b44bd871212f27c3cf8b0a7a3e1a25ec05b097a4242744c7191c97145c28a80349a2334447444d378d52391a405d24f101634dc23e8e4aa05b16ac7504f158d563c52810c617201f3b0c6215005855213348ca4db3857e36ca801c46d26e53b960e68a20876303041d84d0b9dca342a800c62504be1afa7dcce03028632226d0cda119a93ede130828e9e83059c796c51702313c1e73d917522c1329e0458f0691570204455433f837e0cfc6534f1d817a034427f4dc9a0724eac8e34d6980ae016470b46e78b26163c512460396ee164c515407580ea1ab47be44498e1a1afa1c3d3190b22163c51e41218c4611b436240db86a22a0201fcfb70dce3d02002c0c708d615e42bd91390e261b12001cdc90242231422486031cea041c040906105da0ba492182d900063cb484f922120ea35a478e8ef103d2016400290db0275001601f82d900be09b4107948d070e005c3c480db1f71000e17482d90892418400192951ea5000e17482d905da41846e48121118a11243018e75200200146b4817b00063c74a84921ea0030ba416c82ed20c211246e4820f027602f40db900920063a42224c44905d93fee81e80bf019e07843b7837e88933fec8818448800b0484025800501513fee6e48e2d027a3a42090cdc920023a44090813d1c5904860909001118a42947fd8194a007050c66e4f3f832a06742cd8f3ea0031e7c0904005817e03c40768f2d19ba418417487170e22001411e8ef082430484224479fa2060bb2090d06102421e7a7fdd28302e13ee609d81b71d213e9e04182970f293e8638887150cf513e625284f909413e467c88bcb0da22b427c8c6cf0d9a2aa27a5c46722dd3d0e3e886829e7b37cc1e686b28f6b07343da46978e3a1b1ca7343378fd6210c19b87091fc5138634b84e09e67280c3668a0a9e37137437b4f15879a450a789c01b2a593c3639286930e813c0635392ea9db313342374ed184a2556a761c6dd22dd108621584209d73411ca8d4eb5967a16345094e5b8daa19726d5cdab1cb6381221cc71505be4eda152d07d08723272150c2a505423b6a34ec6950d3a2cc41a78a2a9d67044494a4115822a05ba2a0c50b0b721502757c35921693aa61ac905a864b1b341924e938b06563a743c4bb2bf53a0e39691ba996b160c65a441188225662740c46329bd170e363953c835716542e140038356000a73ec23d24610e2e239838a992b1dbc64a4e7b895e4a5a738c28920b939362d194269aef13046bb41bd8b2e45fa0b8c1bd02e10c0e02b83029c7b16349ac46358d9a18d2704c737245d0d7e073835e9bdb1cb4a244ddd8d9a4fd26ebc6cb27a936b636593d69b3b162c8d34d898ba64ff222fc59908bd361e2c192469b0b026490e4d7b872a0e7c29b4b89971216c45c84d718d7a1b0c2688f009acf03bc8bb465181de19426afc28b210135560268397092e0f8a199d59d06663e426a9d2571ecd1116222843f1fd9350e15c82329a6b431431b4d2d8b160eccaa645018a0241a223bc8a12656212423b85629a57175c2b18d2989aa1154a3e4d278b165642692c5b129b5348e3f282fa9a4304ac7264d1f8eea1e6268ec7331dcd0d0e1a1930d26e5346e2d883591fdd34360958d0c9a3342fc7e94d178b5e536a0bcd0d102f2467268ac5050e4e16248288fab1122223c417883911ca04f42a14d1381360402688c6e91d31343e3549262876302f42e741bb83760ec2686c35905a25372678c6d30a751976364865c99df1b54760929299bf0b444ea4cc18e3e46b24acc76f0b4225648e54cbda4be1d02659c587029a4f2a658d2150e81107e2d0904480db01b420f44db8e3e136a652c12b1b11254608e895099430ea492d4c958b42558a649c609278d32061a886cb0fe531e6168911e86670ccc7d04c758a1e4cdc88c4c6f8d964e32635c1a7034a31623edc3510122164c3ed82828cd30b143344c698b36057c9cd4c458e3a1c7c5c14c438d861af460ac2b70dbd2fb66a186f097b31b541844bd18b624102100c26904012ea615782cd017a26fa547c12b1c4d26de38b85110a263fdc17549ad8b5e41a24d2c58d13e1265e1ac8a8c92ef0b44445493390fe219c9e348c989ba2a3a44ec0410776544c04a488d8c0e1bfc49686be91130a6438994fc910706742cd85a11bad09d630b8299033e446c025828904e921e63b694408bf7198c2fd487786a20d3c546484d80c6524a407cdc1241a31ba406ccf108ea33ba405d24f1c791fde06f80391f4e43723e8c3a107fd1f1e01780332732191c1f247c181de02ba3d8c04d226111de239847711511ebe25b90ce8f57) (q (ReplayFast.packedGroup 6 0x2ec00c80ab004a173c02e890f1211009609680cd01920064012821704da45842e78d490baa35aa4a6c44f1292017c02e843b1b952526227806100ba4ad48a987509277008c227854307a23ebc09680cd0196032405d806100be017416692b50d4e445c0f085cf0dbe24d422092a525821754688493580be01741654929a2620baa48fc2eb0e2e4b0a48dc2eb0e2e14ca427c3510e85113e2a1844f004614dc73080c9019a44ca227c44f0a86008c02f805d0876464c42781c91b4d213e06480cd0b921d841bc92451d45113e227806100ba452462f884f1cc21e32476c23d1c2d113e2a180230d0a113c06680c900c201748a488ed086a14dc28785c9248a3342476c68500ba008c8a4806118be04b406680c900be1d841bc85cf0f1a33442ea8143027a3212227c0cd0176018c02e844f08a20f2c27e45438046032405d854303c223b2487c06100be0174487823918a9243e73f8ec90baa3b1a484cc9919c2175466e48fd9faa3aa2465c8e7118e276446545438a8624244768023025a033406485530b9e23f49229565209123f687a83751ef5150e47680230a8604b406680c90aa6173c4d888fd0b620dd487a4543804604b447681c912121cbc7e6888f113220e442d91b30aa6243c92285431341243e030805d02be447ca56836f1e5d2426484806100be243c4a4891b0f0627641aa8ce7123d246e4878023025a16c44c8490f804604b448488ed0392243c3918fab29d24122487c023025a162448488ed03921ca47d58023121e0d64a2f490f804624247ec86d30b56032c06482ef06ce243c2a98f7e921f2424011812d1f9a3f6447681c91132216c2ee84d501960324177836706ea154c7c4490991da0724011812d133625742c48909064e24fc39783590ed616c44d8477184461a443b84909804623f609680cd0192154c2e789b10b623dea476c0230aa6142232cc06100ba23b40a0865891db018402f8e150baa38421abc2d1043e0d5c17d48d3a2760baa011d4e90045228e45186ae8047008c4699453118d236e2d0876091a7008c46988db127e23f449a821111d923f646d8023127e1a7c3b787610b2a16742cf8929123e246c283811d07663dca476c76f0ec23c042ca859d127624a448f872524a1236e193906105da080c4698023127e084449a8485123e23142c8890f069e53e2469c8d300461dbc46d94e50ec224fc47689350b3e0b14365871b040a1f6c48d48db80c2017406580bb059a234c4c1868500463c043b794e50ec224fc476893b0afe1b2c1a887250e85234e06580bb059a008c3b78019004a085c3b085950b3a234c19388ed1252247c36583510a0e136a469c76f00c6018402e92b5070a18f42f785f10895202e1628ee080471dbc011880b0bbe1d822a1c12b0a86142c28289929017008c05d850903ba3fe2284c05f00ba369a277c05f00ba13ba013cc8705ea33a2011c2ef0a121dbc0118c95004e26c40958ca50b3a17fc1ba870380be01743818c86804f325402f805d004e04ac643870309df0dd46d340278ede3f34448882f004e3a2c40540279f9a224434f88db0e521c6c05d801909aa13bc4bf80ab0d92164c77094e7057e0b144a68fb711f9008e284854700463f34448882f004e3764405c9910ede396446d8e931cd22682013cfcd112220bc2a3876f02561a7c4848441087639643b080cd0176017c01380190b2a167c23788d30156202a484c06300c2017c02e8e171a1608f471283751c0a213c4b740238a12032c05d806100be01744d8812b00461a14348869913c62774aa382cd12120b14705824118f9008e2a3899b00c2017c4c580231c2e110472c88e7023a36024c5c5471336017c02e8c8b08823964473811d18ad008e2a3899b00be08f40118e250882360c72c811d11cd008e2a383751bb2266c3b780c90176017c01180191cb2180447394cb0b3e04740558c8c8a13032c05d806100be01748a5914d0a1226c40958e0d18fe08f411c82411c36381c71982cd0516110421d845b1a6638b4714847d131514262a3840900c2017c02e8fcd0a1238dc0958e0d048231fa8a6c5e70ea138de7e68891105e151c20480cb0176018402f805d0a1204ac7068c7f1c6608f411c84410876386c7038e591c5a38a4166828b08b634cc23e88d28a1322643d28891105e174c031805f132245348ad915d0a1238ac17a8e36a2bb049c71881a70289456e02f805d023a318c0ee88da8a13174c2848dcc9c6f4ab471b836f253d4536031806100be01747068eed196e3bd4093813f0a1312ec284514b80be01746e5513b8e2e3742652c8e7127e266c4bdc05f023a3292469c97b12fe497446951398b2e479a899c50f0b9249146514dc180be01746678c49a7fe3702381c06100be1c0c710484f80be017409e8143191505f63c6817d1891170608491388a4b156c23745098caa1704427880922660fc42848524a273156c0a851318e2e14da893c0ad032944963578982a243029c1494d2d8d9a34b23bfc77f0b2240c288fc2d5285d3e5e7cb90511132216c49288c70a7a41a288bcd4b258543f602f805d25c538de031806100be38da87dc7370ea538dea8a8e36a1f355648c64e8b8b3a3a2a87ac06100ba5112876d2df0e26471a7c3c243197d38e67c38e38a1cf1824343862ea007057c87391d5200640a2873c7171c96) (ReplayFast.packedGroup 6 0x2b9456a8ae9208247cc1a685070b4e0ea42b48a6aa1072cc45768b9306b2534ca298b98a07b4c2c5c944e389c640f45124c79988a2e1c5d08af1166a2e5c51784e30d8e31e27b9cf7320cb1b1ca4f504995ca160c5744979912622446228c4f103a25e45bf94d916dd4106572894915c540f62c8858716fd40d65788ae915ce16e462c50238db61b7406a500392de45ba6c8c71d1b213f0e7e18e1e9fef013c4cd4fdf95d616045744735829a1cd27e7c3a924353f2e2c3859316e53eae2c28a229f2f1354aa54f89940216345754f7f942216345974f739402161c5744f439422161c5964f399e72164c2c68b749e7328a42c58a229e2f14dc49485130a223b5e107820900693b260db8138989f1b243638b76931316948c985330a26054a02fc05f131211cc23e8c4e82a7054c0cd4ec781be2272743c5a5232614cc29c85130a220f8c743804d02a5124e24981bc9c530b5471491ec9d6f08244cd4eada17a224443285a505aa0bac10186370752155c29c422f85aa4634175874b03e208ba6b6c71d1b264ae45bc8585172903666b6803901b222c2744d4fd08ce057422781fc9d0f4ef41f14e7f8b0240d2725c6a11ef923ce4798b349c6f1c4c38b8f429c5f06c408290229c5343042d28ff5041e08249fc80009c2f05ac33791ec9c2b077c30240af81e202ba708c6d3278d241e34589068003000481e4ca78002329a703c001212938160008e889bb300047254005800200126b8c0011ae110e60008438936f00044db4959800225621a1c001068517b600085ec8f3b00043ce477780021dda3d0c0010f41126e000849a8f8f00043e3478b80021e2a310c0010c4108be000822e9b8300048464071800201c21cdc001073502d600080b49b470004a714d83800255ca6c0c001292d34fe00093769a6700048d14ca9800232a2696c0012a31344600093829a1700049134ce98002530a673c0011d6d32ee00092029957000489e4ca580025232651c0011dad32660009482991b000479c4c8980024bea642c00126e5191e000864698af00049364c4d80024822623c00121e1278e000921893bb000483249c1800245f20eac00103a926c60009108935700047fb40d5800203524d0c0011fbd00d60008034933700047e5499380023f3a4c8c69913ad262e227919492ff16b468c497b89ee0f7c49dcb7b0b9224ec5ce49798b06163c5b9497190d620d4818496fa02a1a0a4b5c5910b1e288a4b3c4670b324dbc81c49638b221624514495da2be15e24a6c001014e27347f6932d2116066a4a4c6950eb60ecc49a86ff0e0234fc6fe493f8b1e0ecc69686ff0e0234fc17b493b89ba3e5249ac32522d515a6053932d033611542b449258c3a5342271c58309c524562d391c2921f094435f490990ba1c1431848f38d2a2cc2473c34f1fea28ba471c0a70521233e34a8af09197160c95c48c78222420a45fc261267e0aa2451d26b0a6d02c6058926b0096067a406c0b1009647b23ffc703068253f23a8c4d30b9d1c0e23382990d82187489745cda38e3cac38985cc8cb30004153850f02be400ca7e8c688a13166c28445cd8b32119c14c95290af117265c394391741150e0008e4b29d600d2284d1ed05aa057c79587ab23aa4e6a277c719089f00046d141ed8a8a07b2188c25106210fde9e0865c8777027469741ed80023c5c8df825d1c95054ea63819c824b0d040b6406b8a7a3c1a030d48f0269017e4068c4c80bb0cb4176400180020cb4035805d024a25aa02ec0012552049400089251a1e26ac030805d25ae017c096c975196d04960a981ed025a00042d8812480bf018402f8eac83db00042a6914a82a7054c8a58c470ea1072e3b688c082a700040929213025903363b6875301971c4417440c98422496205dc6c72a6d018e2d58cba80a755bc44840238ede4262000c00112f2000403594e9122a014c4b38fcd112220bc011812d0ede018c46d88ce80c749744b540238002014c03594e9122a174c2ac806b004625aa029c001090a014c47980cb01760b3416285571b81014e035800129d22454242812d1f9a226442d88bf019a02ec06484ff00a6258c1eb8fed119e478483440538d3e3f3444c885b112e1df4035806300be01740298ea10cba1b2426e8d270b5612fc6f881cb0cb2054c11e8223101232147438cf68193000403589710d361214a748915025a3f3444788390e52033405d84ff0d6a1b1c06482031fd61c144b591e120810326030805d1956260c958837709ba44fc4b140198b563252000c0190001008e02f812b1c5e13bc381400183da53a40008023025a0334064806100be017449f812b077627042e485ad191238c470a823d1c460dd465143bb8b2e166c4cd855312f6239a0f6c019136100962398562803353a4000857f004604b400c91ab0f0622641aa885b0bb241a40e480250b36232c651856d1bc100960e480cd0192173465140198032008c00080c9017607842cd92448033008c00092450a12165c2a94001804604b42a1844f129a02ec064911703c2252449d88a300be4ab4000893f118e3e5c47140018176008c0648543089e253488b81e121fa24ec4a492ad071204b449a8441254a12bc02f806100ba315428d840900a6088c10f83f7100e20243c387ff003211c41dd800100ce31fc64c812703d9006609680cd0192))) (q (ReplayFast.packedGroup 6 0xea435a94b5243606041018aef06060bac176840124661b6c8aa91831b8a0de4a8684ff15d63af4123410d98b216ac2498aeb1fbe162c0864493a2da3964249903489c70cd457642a5806e23cc1528a1115aa1ca431485931e863dfc1d68b26854b2b543948b310d8e23cc01b80bb0e1618a485e889110ca1f641f782a514fa138c1aa85570abf45b4039808f057e081414144e38abe4b6c5968b330a1e187438c82cf0f290a962d2894516623c5c1d4921b090a080c59782ed0b1645541bc89cd164d00de01b82a509c60d3c515869529e2398c51686d30605138e01b88f3017642f444c885b1422121459790690b622caa181d55b22de079e35a950d2975041674380a7131101ce3b790b6806f02ec152875909c618ac1a6835905a243042d287290d2a53c485e907118b2224444786d30db216ac43287eb1faa1f841f78303121e239c287919318b606f4961814b072e35541d4833b033a18dc3178d350106079c12b80730c1632943e98037002e367c17d8239020a1ad463948e791ce2e52487d4d311962e6c473d55b0c3a543485548cb8b4a460a315c0bb054a138c86085a50eb223cc85e862b11222cb4432850f25860ea497286371a6a2ccc10182ed0d6a37144eb884d14fa01348a482928f2b42f444787e10e5241c462c82fb0da616ac10c896f03791c2e2d2891b219e1a761018fce8c5742f444788391bda2caa2afcc590b722caa271cb31066b11745c642a581762b5419a834d14d624642d28f1707522bb44678759217a224443286372306080c2ab891a821b4b6c83886d30abd02ee622810d054a02ec5c38ba115e22cd4363872f06b218ac3f8953f04a2138c51785912aba1b4c36a955b1745138e5c386c70e5e0d6431587f10b36138a315c8bb0eba1d9c8c5858f0da62e8c7a58b7a89c70d6439790af2a7e052c12884e30b1e22245bd44e38d8e3fbc45085ab106a15dc5c78713061e0a645bd40bb8d42138c152810d188a18ac85e88910fd61a7405d8ae5144a54fc36394f129ce09445c286e70c3a0a645b740bba17a224405d835920e21b4c85e88910d8e53c4a4f9537145a3d2c4b5469d8fd62e0c5768a2b215e54fca9b814b04a2222462740bb81762802315cb31165228443638591293d138e35084e3021a0a94315869d15ca11745be469da17a22443f586c7293e1c8c49a85890d3a0d64857953f029609442aa801911124e5234ecaeb075a2b8a315cb8315da1c2c1ac94f10d9641c45cf949f0da6163c30e92df16ed157e5778f4b15c5138e152810d16622ca44798ad50e5e1b1c3a189350b122c9c1d68b2e854b0a942718b35069e28ba271c2a50d3a0a9419a810d09c60d3c5128a2b06b21cbc85e893520e231644478a230da616ac7ea85991195138e3ad875916622ca44a484e321790a96086855f166a1a841a68a9b15e20d642cd91830c5615644bd80a7289e029c233911b28ee0a9478e813b1b9518ae35a85591f1a25ec1b688e68abf1a84086855f069a166c85e88910fd61c2c3ca896915ca2a44168835929e241c462c862b17091e5685e8891069a1d6c3ac91f307521e541ac8c590b5641c436990bd0e4624d44478fd50b36232e8c190ed16ea3abc5b84795a08229ac053911a8e1742f444887eb0b3625cc5768a9705a20d64a78907118b22e7c315c6d30b56556c800945b04a2150c19d80a125ed157e5988b2915aa1ca43ad8759217a24d4271c89111322c9c8f9885b07520eb4597875b207237244b38713098e4b7a1d6c76f2099043608683ad15e22cd45178359069e31e21d6c6a1075a0434271855f0e5218a43a190bd06b222443f5951b0d8e40f2314d56716610eb6086869d021a0cd439483ad06b20d3c62c8a251456544449a876f1fca288a1d6c10d066a1ca43a08891105e2ca45088e9316590cd656a834f140104363508c45021a0eb45c38ba115e22cd45cb872f0d8e0b441ac85070b0621843858fd50fd2181c3b383350b931b4c48743ad821a0eb22afcaed209241921d6cc45075a1ca43a085c90c560d64394874111221fac622951b0abe2dfc4ec855d2571157e16887290e8222443f5833504a2311473189d90da6157ca78955b1729157e3a08891105e1d242c1855f0c52527a315cb2911962cb22e4c891108620bc5c18b930b06141c3a4949f12f20ea42b4951c875b31145769049257107ae0ee8e5d12b23252086c10d15e22cd45cb8359069a2a6c1d681eb11650eb6a699453173907ae5c3850717421d6c3ac884323e60ea42b485c8821b42f4448888f11323f5442d9083021a422c1ac88430eb61d645948b2d23e60c9428383a9164e169c8c18b2f0b5e34aa00cc01918b1043685e888f1faa420c3f08891105e1d6c3ac908b0e5242541a682d10606367c17d82190d6a07ac5bf8a9312da47cc08689d91dce0d5c10d907107520ee41d6943703622e5436984bf0f8a169c7f6932d0cfa035c8c184c909fd07ae85e888f1faa07aca699453170107ae62290bd1122223c39487e105a20bec6cf8303069a20bc3ad875923e60c9408685070caa0ea41dc83ad12ee07ac3158795111e3f5444888430b4e15a4a6990988f2b1ca485e888f0fc2225c3e68965027e049c4ec824f06ae005c2dd82c70f2915a62d38568a133460c54a509596522cb419294d3164e2cbc846c76f1fe9422e421875b0eb2) (q (ReplayFast.packedGroup 6 0x1f9e2d592908fb73f5c6f0430b85a60c2c17440998b3232742ba80991bb10c3616d830d068d1ec625087b109491f4e39185810b5e40ca3cac9a11c2a0352385c58112fd1bae16d836125aa4c7a373c5b11a291b8636887da8c0b141426d45c58b2a18142ff85c513411ab62c3906a8d3b16442c18a568ca3057479645318b621c6c29846038b1616245d5455f8d9236da2accdd90c4114c68dc881d0dd61b849b544e38b62319a0c1d5770b22297200cc6a1006e180c391801903060d7c8f6869d2a710d7e88a855683f70d5444641e79a0e4b4ca9890c31e8d060e01b8019222a156430181fb217a22440c1835f112e1df4a8e949f0d6a0b5444787e110ca1c8c8f68d351bca080c33680431b263fac68386510c0e1c1c305860d09c61b4c35e81e70d7d138e3918cb10a761bc446182c7058608f42588a6b11ea332a1afc9630abe28920c1c0370032445485e888f1faa07eca8e86030b4e3fd435a8ead0e460cbc2ac8f7d22920db41bc8f471f1a46346f0911f1d4a54348f48d691e22395427182f529f6245c1af401983f6547430180370306527c00c88e71e7100660fd951d0306527c2bf8037217a180c00c85310d5a143c15391ed284a14da356cfcb1f56289a298c96b0dce2dba00cd51d21d60b5444888650d5a006436986b50aaa0bac1f78659040645b46b6804b0c3a50720c1d0bd112207ec301875b030613dc29886b50aae3ed4385855d144636b4514470b91922a52328ca2d06a22a62298c18303f6547430180371d5a00dc30181fb2a3a060c35a817309ee0cbc2ac90411f6a3df429886d30dd23d1c1b4911f0b8e522a298c723196241c429d88c301d60a6c1ae84b111ea23c468f4183890a00dc30181fb217a194438586b50aaa060c1aa918d1bc254348f4853083073df462c8f8d0b560da41b58f471d4a17f41628ddf13da060c6bc470ba1d60b54a8e80190aaa0bac32c916d2a82012c05687971cb100660ee85a10ede1c8c00c860506aa135403982bf1dc11ab63918cb120e20afc38546518eb643ac16a889114d6157450090410cb22ba41788ae683f71f4c85e88910c0600dc38d86c703f620742bf88970efa1f9c3568651145a460c2c68b9a8d5b15fc8c18f388803073469341fb8c061b1c3e990bd111e3f5444b877d1122219401b82610fce23cc0fd91f90ca21ab45168b9b08020b548c6913f189607841b681cd1d2d194613091f91b5244d436986db0dba44dc95e8cab08ca0afc1a283430691100613091f90eb62e6c5c282d5231a46148f98c4b06c6278c5ca83a908be17320fdc03704c2180c36387d3217a225c3be81fb1b5244d420086510da61d7c95e90710a760afc1aa85ab1f6e0d141a4931b00960b8417180bd0a8605aa0fdc0370c0642f44488865111e3f543e987e711e61e5427b82610d8e1c8c3568b7917360b548c6827709ba4754625836300ee47a47708f771a0639447d1823d03f604fc6de48f38ede3f948c1859d0f29194613086c71b52100436992bd20e20afc1aa8fb706920e0c02586508fcf225c3be889110ca1b547d28db325791e561308795231a0d548c5888d170a17dc5bc47d3806e180c85e88910fce1c6c363881d119e15fc3e988e79d5a4e523e9d2490fa5233e2bf91828fcf00dc30187590fce3ab43f380370c0642f43ac889110ca1dbc1f78e288fcf00dc30190bd1122225c3be87e7226a233a3f3c8e7057e1f9a473c7590e464af477086d509aa23ca3f3c75904c21f9c93782031b26239a479c75b0eb22e1447392f523e5239e5c2894916f1180e350860291c332ac68848cf84c236a4a2886db0dba32aca2a80d48c0742f444887d9006e2384467951d152e527c2bf88e71456180c2c3858d17260eb45cc48e785aa0bac4628203058a31bc1418251011e4de2470c03705aa42f44b9875b11c22e0c4678a9706a228ac32c8b9305e22e32470c75b217a2bb401b88e1152e0d4451588f30b56239a479c2d5111e3f5482d8355223e508c5c948e78a122e4c8c28b990ede45b472c91ed1fea5502470c037217a233e4678b9f0f2b09843ca8da8919f223c7ea8db123151f4e31482610f2b1b4ca59918c8e170d54039462b8b4e2532314c2d50a8a47540ad898a866f0d3c1ac94d30b5e053419b88b28bcb06e483c81e08abf258c2c68b808abb0d4499744e397022e4409e874489270d34997424788da1af205dcb890b5e16e45c54037817600dc5d08af1166a1c743638247145e0d3c1818b97171e0a9609582d106b20a944ea410586b23f543f4810520b50cd609594dc854b1f8c3bd87eb020b16ac082951a848f02ec01b8b3515e20b441ac8247172e464c2ab850f258645b45c78d55025617940de4247821a2e3a110c5af0441043609585b90ef504160a58c5a806f1a840868105054a00dc05d8359066a1b1c1234303829a161c47042478e521d0462c8743112216ac2bf87eb2a36052c2ae8c5b144e16348c18b90821b041401b80bb15da233c36387231ee61d0c2cb91831f110416350810501760a9401b872909c6169436387410e8622443f5835918b242bc2d5855d0296065c62d81dd1711041605d8037054a138c86088cf0d8e42f4a4f889110ca1f641f7810d06aa0414535855f15d63f7c2c5850f15c64bf4744410581760a9427188cf217a225c3be86c70e4643042d28f17020a) (ReplayFast.packedGroup 6 0x41e605f80cf03c141ae8308ca2a093409448483ff06650e8633283a1203a1f42208cda3072e08341f2403b807600e400542f385e61042822c04f05d9136619390eb09b128ae389870f145535ee6e282ea880714dc6bd870f0e26100c1ff936301a638fa820c66d296a24a27b0c3c907ba18f481e4f5d97fa16e46044d539aa63d747b08cdc9c530f14714503d864e32648f684d8a06b19b41764fbf8cda52d417587170a6900fe01f8fbf1e8e1ba47da4fe584aa44fc27b4d7d81a635f27efc53d1ed935f606090251af93f2e38a83a6945f2e3c5178b87173a2bc40e6925d023a4c8a7d7cbf9039a294a7d5c12b163d3e6e2c8858314b53d767ae840b19ad29a606990a2838f071c5348f9a9f474fa437b4f8d81fa13f2065c0cb24c13e2636a8f6d1df2193c7c24e1b8256386a7bfc5b10f8d033619680cc9213409496344db8d8e1c7c1a882051902242426d4e1b9c6a38b43748e1a97530e145d48380926724cc32e482b90561d027bbc58b0b0a164c52a4f73967216b459e4f4993e2164c54e4f439e86164c2c289f49e8727bc2c38aa09e833d042c9858514313d0659d858714253ce659f859314391a7634e8bdb0b0e2912796c5870b0a28da646c2db0c7e3232180d193060244e2773c7270e8518ce101863292ff25fc5018585140d3b06537858914e93ade504858716253ace56c8add15be24fc56b4ead82ce0d2a317c865105e18bc38285268f4714143d145698ad21d22698c21105d634c438a90d89a63084469882eb19321c548da4e958e920ea40cf4b9397264a842c18c009d272d2449a8b3c9d2330042c38a5c9d1b163c5514e89a0fa459c1494e878b162cda740c58b17690b9e1088d311f5e0b9c1e183d5194939461048c988c8f0bac97483c71949186630c89ab0c8d15ce2b981c1210d393681f8b890412234a71ecd310422084c8f1871505ae38de62b86449c532e541744e1584220f446774db19bbe36c26fcc143049d377e88b90c1079232ca6dccb3709ba2d226dbd0772a1a46326d9cfed19ce51da6d8c2ed19f6445a6c4c20514fd360e09c91e92a0d35b672a81392a0a06dc6f28d0702863a926b4c13923d202f40db912695cb2b9451a4cefa4e61e84322871504ed2e5638b8b9480331cfc00c4629a1d618a20f6d25503d9196686086588a831cb42a047c78e5633ba015c02b0f8d33de0748cf68c8f18643234c9d993a262e860898a952f430454b441f8ede107a20ad0c1082904960df81249aab1b1c8734d3f8b36479248dc5a5123534d635590c88c7f166474046198c3218fa696c71b20890c4e1898eb29a5714447264d1f995634b23d1c589233d1cce39987a2843b027410e47218b021c820d0c0490341345634c8ec09a2306b4a794cef8d3233ba2f6c08b0bd91fde23a87f68f8f007c3e3407b834e01ea003c1ad000d340e9ba8d3e99ef069caa24ced8da238f24dbce67136d1e76698879c8f4334c43d04ccba6ea360a65dd3751a2132ce65d82ec81b732cc1a780da996728541a689f09947535409b49e9869e27a264ed0c1194531e63878e36989f4d3c9a1491197122442622d0c1173f247c54982ea973704fc72a4b998b02163452b4b97959216245584b95a5fa32925c9d2a117c12e361ac8cde97130f4c5c2c99b2b152e06881956c807f3d2401f4569875215a25bfca5d06a22b225becb7d143a0d445444b7d869a0d3c4fc4b7995620d445224b77841a28b25b7c3cb1e2d262e48f92c3042a262a59ac96f13270a2c8cb439f822e26ac019839f13252cce09c906f036e0e02598c547232525ee28585b9196516fe10a85be92f325ec2c98978965b2cb42c4859114bd2cb65f1858d148d2b962c08a36929b2b94ac9894c96572be42c98a0a96530d3c1814a6b8e4e1ca4586490194d61a544804a6b8d2a29aa577ce951d2235247468e8f00d637e247ad2ff11e92bb66f0918d02ae099c06a4aeb82ca2bac2bc87171ac92bae0b2857a95d32d2c2c78b3e8c0729ac48043f387e616bc93e431f8c060c7c5e14ae794c60d44567490192022912572d593148d2b5656a89fb069e2a2a56ac351069a287a54cc2e31e812a5e88b82e915270f4c1e08ca495232a4457b858f16012a462c5858915e529f665282e8944f289c2c6859315ed25de4bb8b010b1a2812535c5910b1e28e2516c2d705d528ae9d88992944f280c2c58a08944b28945798593140928962c8858f1405060eabb818317c1284653185931791258e4b1828c94034d8c1ff80d3045927b6077828e93c71b4caa1498b841a266a4c4c3dd079200d220ac5a52982246c299851313550bce20a82f319da105c67b497f8b26161c57a497b94ae161451c49798b0e2ef24bbc5912161058e6ec816322f518ee2ce85568a5b18ec29649739b124ccc2c18ac08c7f0f1c31f409f813e12924b7c04b033914c62c6853092db1b2c3648aa68c271a14309496b8aa6114a351c6a30e7e36e21d7d23d075d25a6881819492cf49343428c571a6618fa4b2d503094514b6296871892c74c6c147495988be173a4a6c58f147525163668bb6923337642be49178066008410b490f8b6240ca480c593175523d69a08c00863f163c5f0422b8a6610d429b41ff83fe1b02098c73b063e0c841158131250123ce13b8eb680a30f4c02848f1920222ca473c3cf014a128a464cbcf25c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x100c26c83dd07920f5c4cd840f1ba213dc12a901526c2473a207c003065a00546df855688070cb47b086b4862f47b401b42f5840a1b82179cc8b05ea330a089c1131b32044c001832d002a0c5c49442cb86b20b44086411380061364196801522720b2c089801d0042085435082f30a6a54e429c909109ee1d4c2b642f38596000c196801509b2044c10a8327003a04dc10785570b3a100c29b8a2b05e507a60f48e4485e71a84179801915362e843348ba285e70bcc2fa8411081e104e63989d11915103e2078e491bb604f474f44119c8633d409f8dd4862f18ec29a42cb8006136419680150d6a0854089c4851336155c29a4003a06a000a01ed31f06c23f5c18e400385da005401e804f0006493431c8cfa80070054001803d0196013c10884850aaa1a842f4919305d23c4c27b856d109a31c201ec015007a12542ab8410807b032c001c015000618f435a86b1082614bc8e14003802a53a4651803d00061ad42958485062e155c08982ca8a5754342fd927880070054208801529d200f429586b10c2e26dc3b691c30b3a35f4202955709ee15fc9578ca30e8e1c6446281150a920e1480680031aa61a9426e8a2917162cbc5c88a95058a05346f546a595c62dd45938a2316e21cd45b945498cbe318a295c76d20ea187420986a5118a152448b8d7d1c122ea42f2837f01f6450201ec01529d209b4108820f090a1ad4358876d2aae470c30e91350e6e104c46292af20ea14ac53e8719022a400c33083a70d7200f4147838501de258a01ec5c709ee427c0018d5301763d8c77a8ce11e3e35ac73b8dcd007a03940bd88b0804f009c65b44958b3a12523a9c41d1a0e10647da464f89ba3e8a325c04f07c518e61e48a7c8bd3168c1e2924914f915b605d85c71f7515560658556892b352c29b44138eda43ea208cd4b0a690e862d184a6873f0e7c326864f1ed90e7e776864b1df1032623e8d3c802b00543369035296a0fb403c94e5145a0cb48f6819f017e03dc07c8555006e1ad4350822d1daa032411b8f4681933c0c77f840b1e15017663b80dc802b0054a728a2d00ba15540648df303cf1a840f340c980ba155400a86b50d66067c25e82ed23da03241ba82eb0e220e846988d6728f1032602e86b50d6612f400a819f0aaa0e7c8d280c905260bac38883a1924a198c62440c9802a017435a819f05da1554a729149092a03221cfc05d0aaa005435a819f0d6653948958a2d1d8609ac69880c9a05e04dc6d3405d802a0172013ceed08263bc200ac01521d60b54064875329d224f46db8555118a52b41ba83a12286009c80a944d239e0e7c3354027802a1d4c06488c506f253a449e8db70aaa123c1b5837507421d84a5681b50bd2450c10a82550746009c54c902f222a125451791cf0da602ec63340278aaa05ac208856d101e22b467f8cd1190e32fc67c80271c5d0e86350944a8027004c35f40c9802a03243138211042a18f431c83a1064e0cb46db86b30aaa192424784bd0ea652b432f81b5251217a44568cf31a0233e48408c528ea70e841968015091e15546d344bda02a19848e7448fa14e1f6a1d0c8c50029044e32f8f2e8193005449e86b4802b005403581130aaa03241d0820d0422185c25e826b056e41e435e911523310e8600a806b0192044c1ba83270aaa1a8401b8d071e8e08f47888e012a1a38fc30e82bb20f21b1488a901507be33f2064c01500d6044c2aa83a10192083430b865f198a450c30b912b24f24054aca84cd08ce123c88a900d04aa02ec7bd465f81f6533a24cc2b704d5044e00a806b02260c9c2aa8499041a084475f84bda286185c89590152b2a0a6488a8495091e452412a80bb0b8e3d147d986ef1f7512662aa84918d420e8e4848d068227044c83582ca8743044c00a806b1c95072e06e8ffd0026188c80e4113802a01ac2aa40dd8d7e1b04046844e80d70cb4065401596ee23040e586b50d660c5c1068211042a18f432485550ea60c9c172837906d61d84035826b1e7602fc06780d3052a1b74761907901523fe400a8139202a1654199816d1bea22b46298cf3199e33e4684807f01ba12f2035c63d042a0834733912b24f20e8c80a86db0cc6197c6c789ab1c0a044c88794a5222a126424883a100d602ec784475396ee072c2aa86b50422083418b86b311821d4c35f8cc59ff609aa3a9c6631e5d0e8e89592790746363a0e5cb7711820cb43b6837f0372072c82f87530e1a1cdc534836721ee0ad435f41cb96ee072c2a848c186ea03ec910837b198a1ad4358873711821d4a662c211198923061bd88c10aa133168a0927896ef33141c285550d6a1acc5bb821129d2384c1728eb11d7f09ac0678dba9d63399c89592791b1e0e8c4d581131b4d384e1c2855506fa41dc7974385865a1db41c24cc5998a155435a8317042253a4a5c82cd017a36ee09c8da6998b0cb4835832d18c510767cc8f95083a33ca657c32d2a9e4982624cc4925ba32bc11e8ebe98933b8c7c38eb080d734046678cf3190e314c6628cf900d63412456c8ad047a3122456cdbb027e384a2f4c5e911594126144834a80d709c40354d6d9eae38c417a8ef4921335b46f243a19212412419980310741421e1a7897aa0eb41d483b837e87c30f8427b839504a935b609f8d6ca10710648918fb48fa31a7c7be464787b6191a332c6650fa1) (ReplayFast.packedGroup 6 0x222c3048b40964f2d345938b44966b2d1c49a8b3a94fb09dc53e417982f2100459c4b2f9676100450c4b278a16501a426cf33109a2b7a571cabf01222ee2295c2310a5642fa4e8c9d118122dac0a68a64954b4eec4f94a9b8926286a02ec66f00b92a661628cb0952b1b2c3648aa8945f2e6474843f787ee349a515ca870cce27da407c153101e4efa514c9fd0b1a2b3220dc12b17e507f617585a70e2e1c4438a82d9083607f4051846702a515262a4803494472ad45d780911491280695f92cc93a3303ca198c08936f3dcc59d498998c2366c64b813f1bed24ee62e81411afd24962a98f7c8a9337642a44555889e155401a424781ba022c2278247006924262698c42918327ac2c88a809163158c7e388898a0e2f4a43bc31b263a2072426cb15258a2c32407c04d0be91f6e5a58b5d24a228723e8cb030b1e2be23a9c695126a254450947478e8e28542c98b368e8f164449a8a128e6b163c5a446bb854a294a352d5010b6a319a350c1091a2119b6128814b1111191e1e594ec8c771b544a646398b561b4c876462187664bcc2fb427f8b26024413f44138d961b1c568402d805a104a1f0c62507c11866082888e87c3113c1f0808b01b917d60a980ad017a41b22f4c15f0b361454236857a8aef1c5c7e5456d8c46155635d83de87c3113c35b80c507c1154639787671a4622d227fc4ff0d9a1b3c54e454988da0e9a29ac39d07f2310a297d1f310f913fe55886d1175513ee7cd8bdf0b0e2922262c6cf0d9a27bc53f8a6d15460cdc55044bd8d86126435e44958d921b1c5e54491817e02a220fc58d1775106e16a8ca50d76106a20ec71d2031106e38a83df19491046811867c881f09ac009440381aa26841fe845082430484897854287c3188c06e901d0dbd0f7e23286c287bb52842bb43c9948e0d4455943a382ae0c5a1ccc75f06f60662199cce31d2e0504719431b8d961b243638aa4862f0d946f0425585da083c53e41eb839a28520becdc710ee288205dca6518122dac5948b2280ef37945cd8d0680eb478c10887150c8100de18d918c805b36ac0a181411b19008e0be8c5e8007008c001866d00ee01e483e91ed003a076407b802b81663cfc1c14023800600ac016832d006e169c03a855103ba008c8e594e9118a435c0cb4075a18238a488b4037800600b41968037004616840ee82ed166a45b201bc003005a00ac2a885a5238500b6001802b28a6155a015c0cd000602ec01b85a704aa07ac01583c72b0e32ca015c003017600dc12a83330056013c1f2802d00620e6418b862100e90c5e12a831686674304714425580560b9426c8327000600dc2d3825509223fd430c83791fc205546dd41e79cc22732015c2551be6000c48d80bb04aa00aca7281e6806f53a419980030176005420a82550746013ca2983e1205e04dc01b4333800602ec00a841504aa0e8c027945307c213dc8178327026e0cca01bc7d109ee00da1d1c0030176005412a8df2802b00541ef8f13223a246c7fb853284ab095405d86b50c7a0bb212ac0bb09b21ad431e864700060c9c35a8415017640bc09b83c900060c9c35a8415017640bc09b863d09b20bac8f687111b4e09541ba946f28f1095681781370d661ad46d381d303b212f481189248177095405d914286670e8c34f8036817753a405d83179946372a05dc00301761d7c1bc819723d2369a05dc0031fea02ec3b04037971e2bc401b8d2081770ccc0018317083e09542cd92e9042208546b485c701763414729813f1bc50cce12a831706650f661ba8c4886671acc25e8332862f000ca2994e9000613dc2d382550ec23c7409c831707930de46d34317800613dc2d395871e3a32cc1ec86b284ab1ad400190cf07921dbc1ee8255081e00642018317171e2e745788b870a0a16c4095941520721b942b643dd8006433c1e4876f0d6a1d7c1ee8cfd09aa100c207c3271c95100e00c8b8f173a2bc45c385050b1216c494d43dd89ee405426184a7013a13fa1ecc75f08ca2374253809d20450f261e48ff500050f2600183c9192a107c26284fb01e645b21e4c003219e13dc35a8255062e006434f83271ef90c5e27b893a84ab107412a84170832341a12acd0108363ed201bcb7b09ba2e7200ac5a50b4e0f7a001c01500060cb401b8fbf0c764102089cb7d293d00de001832d064e044c01782d7026e095418b83c9041a08240f781f1006e006454d918d25160b141b48c610f190c5e001832d02261ad4106831686bf0d44a4f4255802a000c089832d079208340f786b50d42095488e85a306be4524a25435f82260f241068255223a000c196835e84ab000c19681130792083435086b50066095400a8003065a12142ab43c98006044c18bc033003e40f212acf9919fa420c6834113802a000c26c811304aa0c5c027899b08060c9c2078dd123260e8c2e380bb1a0a09241208f4521863c3a18bc01500061364196832724e6262418b4255802a000c089840309b20f2412a804f13360f746e885330ebe168c7e28fe484ab00540018113080613649398d9907ba1044a268255092a00d46e883d909ed12561ee80150006044c2018411289a09546cc83c51ba213da208c0150006044c20183270822008417587110e2a28046e24411802a000c26c92730226100c1938035072a35ea1eec40f02250f2600a80030226)) (q (ReplayFast.packedGroup 6 0x47b459e86e71671039e85e889910b6112453684ff155e29bc54e8c730d4a527c49d80e71502117455540e782e623e447d8aaf217a226442d88970efa0cbc3ba865d1d423c6c69386d90b6e039c3cc493b953a10044f847d7a6ae2a7a393c4c51512112418f87270636527c1a691ed167d1c9e26284490da2527c1a68dad23da2d8a28fc2c51e35131669e90bd112e1f3444887d910ca1c8c001840915aa35f4262820513ae3fac305851f16ea05cc393875b058a093c1418df108f6039444e47279afa42f4448886513ae2dd43918ad5040a3fac306860b0e0a225c3e68493293e1f5c4a58b3715b20edc16288c30dae3b8412786d909aa039439389488faf35f485e8ad5112e1f3439182c511861b5c77087d7049e1b6426a80e512fa2bcc0338ba50e4f39647e085ab0e4d1f5e85e88910fb21c8c1628ee109aa11f472c8ce30b5609449f68c588a3f35f426290bd11222b54102886513ae2dd42d089d50a3e31c40ee916d1b2a011449d4259a17a225c3e688910fb20b1446193d318de093c36b86d904b2227c3fc87d693ab42f4448886513ae0ecc39182051fd61c1c382888f0fc2124c8f68ad71672230c09589d50fa31d8c39344c5889213145818bd308ba47b45a544c5889213142c787d1176a11748f68ae8898b000c9268ad501761124a4f834d23da2b7c5aa812b0a0a1c9c2d584c5192935f65448d7f14db35f45368a9f08ba47b453f4d7f94de2aac22e91ed150135f639189349513112453b8abb08ba47b45444d7b876618da6a9c269192d34f600188d38a8e234a690ca7729e22a2264ac5a103ba45b40cb804523d200b25bad24d01752b56224831a94570224046857881771cfc8f680ba812f037c04b49d18da64b6218ec9e5263e48f418e497b8c8a10fc320495d8c8a10ec320494d8b4a00740a9431da59e0c72480c1b7063907160e28c5a87ab0f541e18ce891c30db467448cd86b2534a34ac8970efa2244409869491831b2c3648a6c909b1b243a147818d4e4e9a3a3d53f1e811c2e1a88aa28df728d45198fc9146d1aee23392df0b320aa462184d301a2257227cc46725be310c99284c709f1153e21d854e8d2b21bc32e862f88aa136a28ece3d0005136e36991ce898b32542208e5884c7098c4704449833e493400183d508370f0c64c4387a47a4ed2152c553189102ee22486bb01760bac0be8d2d1f220e1c4508835054a1c540be8d2d1f220e1c45088350eba1fc43c094430c5e2dd41ac953f0b9222ba152ca21169e49745ac40bb8d76112417582d70e2e000c4888f9102fa02ec38e8b2317fa2dac15289d081774cec43088a110b6131405d810508362c449ab8b1e898b28845ac935716cd112635d84c50d2a0c6c37d869b09b642f444787e111221fac18d80030e4614742248a248a3b23bc06d88cd0a3a1d4c1a7834d19051a5618d86fb0d2a25345128d9329e2081446046958e46351c06d869513d11bee5be860311dd199ea788a6c898b0bac35d80030e2e0b5c4888a930e4624a489c875f0afe131437d89e916fa414444788391a42414444788391122199c51546fb8afe351a262d2af0e461314828870b11ea22443c189d910862134a7746bb85d60b6416b800318ae067a34acad50302364ca7883b31b1118be5eb8b8d160d136e001872309b6289430189011f9a224444787eb0fc2112630e931d0afe1d6c3a382d106b2398ca9f89d905f61b4c12885ab043211247ee867b085610bc8ee44db863623bc06d8b7d0d2a41449a888910c5e0ecc51984db153d106e35d8a0e860755c475a40bb972202ec5328a5b141e294c51e871d06b24c0a05dd44301761c7443087e106062c444bd8b1886070b441ac830308360bf205dc0bb164630247ae86fb06b2053475c4d238bf219f2690cd1106a22a146f68a829a23285c6f68a189a0f49e48e7826b01a6053a682c6cb0d9229fa680ca5316b20cdc5884cff84823b8a67ec0bd27cd14b6175852d18e932f62d282eb0a5a17d63378c8b02a6012c2fa47278e4e32f267dcc89095133e673389ab033d33ae8529101051d0a7e84e829e85e70bcc6754cf588c20352671c6cb198b0b1413e4cc38d962a6264ec9f713ea39fc4f94c9785aa0d2c6258e1699171eac9cd4c878b36057415943c1a1823c5c1e983c11ca200d2639c58b0b122a72638d1e9056604da4c9c04b1325319e9b68af698c32bdc58d4c5d966a317449f93bb167131769dd8b44978b2f8c49a8bc498a71ca47494af7960224d457b4bbb8cde49ca5d0c6cb0d922a72582ca81166e36b45a4452d993a377c20a898b05ca14b24ffcb051122223c5b987e11742291452386c713fe351a5d0c69717ce2e845ed43e787ce0baa5d1d0bd293e22441a78b7314060c94505489b8e520b4444d4ba184462e824ffc2231a3a0cc473649e993fe0d344f44ba1829a39b25cec22316bd2e6e128845522552e6634c8b6a97232e4452d858514792e462c98587178125265a2894916712e3e353954697172d8c56f8a1d167e3f345c3c1cd1132216c6934b7b96a60d3c5264b778e261ddc3224aa5840a1072333c7290cce124c55289f49457124c5154b7596224974507423184623804aa4470b96c62d5450e8b5d039a1c2a5b9cb030d2e28125b8c7130d7907ae59b8b4903d6349a593cf3d033d222e59a871b0e8222445938507126a) (q (ReplayFast.packedGroup 6 0x22444328637119e53dc1d983b7111e20e4085860d0c161c1c3828607062a47343e8892985aa09848ea8115189600c40b547d18fa20d3c5a38ded12911f4650a845d147d0c56031820301b60b54394874100d20d448e68aad05e22aaa034c7290e82225c3e688d913e2330c16286d70db2093c0348a3f1f821f4418a480b90161d1a3d6c0030d9a018c10188d329ee24a424286fb841e1b341018723217a042c448888f10ca3f5431b83b30f5a09840fd86fa9253000c20482030e46486c1d483b3003223e653783511409234e0318203144a25fc2a391fb11171c8c7e74019a07e0062100c2e10401149e1d985268fff1b4c35e47db93ee137464e47bd8c3a3602350c6d50d411eb63ad8b7315b11e66504834f15b90bd616282f48eeb13542d58e8a8e8f3d242c7859113dd1bee10890f88d431a2c64946738b3a535a100c625040117c67bb8ae482c700740b145438b023cb2298c21119dd0f7e31183de89ff34d486e42df8e5a14c2098c2df026111363648de888731cb468d439d9c2e05b204cc0b901310d0e2c88950843b169c10e41638186058a117d0c1045d0c2e185906e860728ac2a142f78ffe173216ec0d320410a963968d24800b0304002429185ba10e2143c0890685072e16286e0822b0aa4802846e80e31374770406380c61a6c03840bb9aca173a038c063217a225c3be80710da617c405d8063039648cc0018c4502e601c4369907106aa14ec2d58115217a225c3be94e50e4609b414989a7051a4294050950d04be054436386f1089a408c0e983830ebe150c9cb8743050e398c33985d515ed0a1e3ba86730f7a33da0e5c0710da6045405d90bd112e1df4a7285f123da1b4c29d85ab20e242f4448888f05260a3464d86b90d8e0a940de81cb1cc6289ca4f869706622824a018a06839742f444b877d0da61ae429d85ab037a1bc444788390606527c39384dd136d01c608a80bb00061cfc800807105ee0b2414382912ab6021c050815103950a1e80094e50e7e112400182f721860afc8f68c45217a223c41c8723050e1b1c1ce84ff0d4218748b785f90d061c4417546a1a17a225c3be92bd0daa223c7ea8723178a3c6c5df88cd15f513fe7598c5d18a50e762cd915303390bde62290010526269c85280a102a2113c01a86bd072e0e746bb8553089505460188c9880e301c405bd23f0d7d01c622480bb022a01c480094e5057e47b485e88910fd6000c12886c7016e49cc27f87470e463b8485e88970efa2244421886502a21a5c350916f08aa1f6c37d847d1e360bdc52a90a90e0a158a350d0bd112e1df495e86d50d423c6c52f4151a93e42f444c885b111e20e444b877d1122210c0a8916f0e4e115478d879882a342f444b877d257a1b543508f1b16c902de85e88910fd61b1c44787e1112e1df4391931d257a3b8436c86d711161a5c5d1835905a227646cf833b29fe06c4040810911a602dc3d681510ab616bc85448d389be139451b488b8e463b8498e949f1b722524282875280e302ec800811500065394224873f05260a3464d950d054a49cc27f80708e8f1d6c3a38a268fb742f444c885b111e20e444888431026527c3ed86970df6367452a8b7b1bda28223edc7271b3a1e6659781790df51c9e5ad8b7b1bda2b7227fc597048e0f4c49442a5aa1a1cfc152444d88921cfc27f4115817642f444b877d022a1b4c8388355089a17c615f92bc889b514c8c1876f00060a4c4d3828d0706326c35c86b703ae077c88985f11ace35c422541158176539439f8449089a0afc8c1857f28a647b48e68485217a224408a86c70d4245bc22a87270d2e2e8c22e8a328e4f42f444788390e462b5c59a8d1124a20b3a350d0bd11221c8c65886d516821a5c51d41158176400439f8449089a460ca2991ed090a42f43918114859f42f444888430e462d14a358fc716690456a7290c30afe473422482eb059e1c4438a81150d7a17e4341873f0d5e24d44ff888a889b4004a2991cd00065394149828d2a1a01c61758c9b0e221c5416c86bd0bf201c473786830d5e113227fd23d224907b613091951896408c00940638d3e539485e889910b602ec22481ed0d422f0c0018063188a1202031c44917862be485e888f1faa2eac27f8063167e3abc5da406380c646145de46a183da000c3938c450d411c9e22481ed01761a848f68173063e42f444c885b111e3f5444b877d04da1b24a4f87270f321f6c47a8ea08fb73c6c32e8ea1057e1b4c2d582932002516c05082468f332c6ca7782d1062a2fd2393c72316c6255c4aa87751e3653ec69382c3058e31ac3cc46a1a3da42f44478fd508921b243508923141629747578a4e8d4311245c541ed83da514c27fc44915f242f444887eb147247b459f834f1cc653c4a9f86d31da22f220f6c00311a6514c27f406385aa07b4031942e89ff112436491ed239a13fc4918a0b08ba293a27fc7230fb5039e2c783b3290e24d205dd4e50d3e000c073924d173e02ea262cb872179120651c93571769039e92684c50e4e039c27f848115e647b459b845d1749120685e889110ca039c4eb86cf040a1f64350875b09020b1414146a1a17a224407386cf112e1df4249851f23da2d2227fd0bd112221944eb87eb076602ec0b984ff1522160c2c491ed167a398c4ec845d293a0d6444d84bf0d4113fe85e88910926) (ReplayFast.packedGroup 6 0x4d745bd41b3a17a225c3be90710a761bc49b3835b036616ec0758ffe8663445449c81790f321a845b2417985aa05e200cc10b0eb242f444888650e060ee400b810b0eb24454001827b023642f44478fd5112e21a4448884300320cc489a84e286631c8caa185af076e1b4c3b4850b22de36a422a90130662285a271d0bd111e3f5450386a514323abc525401989c6550c36991950daa0062271ca070d4229621dcc01702161d6488a800304f6046c85e889710d2282446f86a114be18743528a1b06b242a462c411ba17a224443285991cbe173431f80a5194a046c303863282370a6408d825f1bb1029605283cf223509ee0018017222a042c3ad90bd1132216c926827b07720d441a784e30a024d5c55b45018b5e140237dca730d422b12271d11515822a1c16a82f115710ee62048759002e42f44478fd51122210c43283b909c6187437d83b70e0a142c318820513e51bee30e90bd112e1df444887d910ca1c8c23889f51186275c16282050da61bdc7f586bf09ca182c128827d14961b9c44e44e38eb2223c7ea88911086219444980170df6138c381c6070e2a18ce862863089c7550c36988dd0e7e0edc3858503172a51c21dcc75b217a27dc1a68a1b05aa0ee213dd24d0006005c88a810b0eb642f444c885b1122219423385990e060d441a787270c664b7c36984e315062bac13d4727802e166423390bd112e21a453a8a870d422bac565861d04f51c0e88a8467217a226442d889110ca1c0c31992df0da6138c46189f28e0727dc38188c30da645ba385d5430da60edc35e850708aa036c16a93348e0727dc70f8a5e8df727d470f8a588d4b09841ef8179232a321436980a5262e4d9a1dbd54313a249c213dc5990df505e61309191200a47e4655410b802e42f444b886911221f640bc800320ca15fc1db8a410796526c30686a104f655d41ac810b18b218741f9427b948215fc78b87570c4e1a9464b8205058a09ea306ceb70b1a18321dbc57f0eae005c85e88970efa21a42338e5f037a25dc3508b2d0c3a45bc14c810b0da655ec29d86f115d609a42d583b6837b119c28783cb037a53f40e089588b9b09848c787030b9918ce38986070e2a372417583a90c651bee27c829902364b7c1348dd91b0a408a17bc7130c4618946e482f7079e340a352c6a50b02161c4fb46a5958216344fa460d8b02281a1dbc4d50132408a18ac6551b0e05d48d9425995822a147578ab682f3445400b411ba5be471c369947a821742f444887eb1cc61724a9f40178d36005a034c929069611b40b38034802f042c031820304b21d643ad862700d2005c38e8723217a3fac448888f113221944218fd510b618dc26283a9076e0c5489c811b29ce05e218ac71d0c4e005c0348259217a2244085806304061d643918feb111e3f5426283b70eb61c1418a94e70ea62cda18ad0bd111e20e43828314876f1d6c3ac8a3729ce2cf212cc62700c6042c1018069002e1b1ca7b8543263a1c8c85e8feb111e486c7ea83a9098a44e420f811a82171a6c3138063040601a400b831b0e463fac3a08705111e226441c885b04b2042c18a83510fad0c5618a8a0283d707ac53f83511425096603182030c4e0c6c00b87230e8222444328637111e20e47f5860d0e0a01a4a7b8a2704b2163418acbd1146509665518bb308ba09620f5c34d069e27ba085c70b146d01a634d8069002e07ac03182030d9a42f444888650c6e0ea444c885b111e20e47ea88430e46042c26283150b26248ca4f91390e4e05e60bc8b2e862b42f444c885b111e20e43919139076e3ddc18a884c876f137475087d30b62292a18ac79916f6117439341eb8d9a005c98e949f00c6080c85e889110ca18dc1d983b7111e3f54391810b0c1a182c38380690df6131498e90bd1132216c18a892303d5131616a919104c207ea18ad0bd1132216c44787e1112e1df43918a4311b21a9432e8f1b1d421b6416387631f820bf2034c6cd002e42f444b877d00d23ddca4f831505aa1eb4262851f0fb51eb6447883907720d4453a8ab91bda2b021dcca5505e2293218ac6cd217a226442d88970efa0c5428f87db221641a218ac6cd1eee527c85e8891062a248c1a88a86862b3ddc54d87da80d3018c10186cd217a224443286370752005c391810b0c1618341db83b3227242f438387051122018c101871b10ee23e485e889910b601a41a88401155d006652f8a0d14b2233450f40178d36000c00c80630e36005c104820f0d8e0c542a38b85232643ac48e898111ae2ca44a343158032018c10186c7002e1c8c7f590bd0c0e2244391876f0e361d848e6857f1252046ca738b3b24a22cda08dd0bd111e3f545018a3514260d6482d85b91465005e03180170006080c18d90bd1122219431b83a9207d005e00c806304060c6c2e987231fd61c14305860d062a1d6c00b835106862a7200bc06304060c6c85e889110ca18dc44b87cd105e1c8c46a88d11462320c1dc8cc3058a1b5c770824f113e20a451980170236239218ac06304060c6c85e889110ca18dc44787e1112e1f343ec80190e463fac306860b0e0e000c2e994f71016234c3a394ff19860b1463786d70db20a0c12780830082037c44f8fc1104a367c1ae879080331a6c03182030d9a1eb439487411122219431b83a90006102400c806304061b343d687290e82)))) (q (q (ReplayFast.packedGroup 6 0x27b44b1480b9dce4d7c37193308fb716648e147d7a366414c32a447b8c2e11ea3e8c203033d1eb61e682748f33185c0094753a0861952393c507265622a47f983a91a511bfe36986fd8c2e4b7a375c6cb0d221b5437546fb8d961bae92093da875f175c37e929283df07bc1d746758eda19d41c0431d863a1cec37546a59f26414c9ab46a1906e1c146c84445888a2abc2c889f6864319bc7d69073246e0c8406781348d37181c35f46759202158a090c121006918fe5f281cd1491182e56681cd13f917c62d293bd258517ae230947c87a70f4c9614563a8d24df21eec3dd092512f61e780a322350b3e2b68467003e028c25e911b1a5e1c4c16785eb238d150e608858b17990e9e1fd8465074d0f76a7e815d07c10c8e3898717064507167eb81c507b914d64788e828a331b5492944f198e63a3455743dd8b2e0f72254c50b0d1d124e8e392df053253f41d881c1194d107e7bb841e87bb143c1ee447ba38e119c0fa4453810e02246f741c388ce40e488d84bd003e070a222c5891349107e2f88543083d0fbe88d8e7105310f9681186be878b0efc04e43b98142253217bd34505ee0382198c465077e51f217bc3c508ca51f2171c44f25bd0b3ea0583e484b3169c0519228845f169c051920a83f717a42b641f592121af20f3c15b01b9039e31f87130b7502762d3949b265a119412a405d8d36005ca29805d00c6027410782090406005c07390c10b4a222c00040e78d8e027439f805d00c6154c85e888f1faa22444178865041e08241018003002e189c7f486370c0e1c1426283a903ea079c07381fb130a0ee4633845d176507ee4478fd51122210c37383b7176107d639f859b1cbe37640a385ab0762451c29d900908a61b4c22586af048e0b6432d41e78e7e42f44478fd51122210c31393970b8e2f3c4648fbb18b21b4c357916f08aa158c167835915fd051e2cd945b0605027639f805d00c6005c313809d028e493448b85a103ba25bc6528c770696057c1d1821703ea232c337800301c20d8c4d085191cb24464a7a85d10e7a1b6c36241478b4207744b7876f22da02b44c98534813b0174313831b00c6080c00b80031fd242f4303889110ca18dc1d4809d152e0fbc1729139197a018c00b8003152e49340a3837922a9051e2d28627122e25bc63b80e106aa051c33a409d802e08bc0e9805d0e7e018c1018627063642f444888650c6e0ea44178fe90dfe245c33780030aa6027407381e703f642f4448882f01ce189c12c8c611766117459e42598dce16242498b38845f017439f80630406189c85e88970f9a2244417831b1fd21bfc3378553026e027407381e71b4e0194a0c41e786621b9c54f409d8e7e189c00b805d00c6154c101831b217a2244432863707523fa437f89170cde000c04e83a303ce07ee16a873f217a225c3e693d3058a1354127806508a6112c35786b50cb6173c284851883cf2a7419882e31556162c487409d80ba018c1018627002e0c6c85e889110ca18dc4478fd50fb23fa430586ff000610240b98b05013a0d3424993d3058a0a0c23d8ec6813b0cc45378eaf1555017639f801700ba4454001809d0217169c8608b6e813b169c0018553013a11143b089cd22a60de4937950d1e5d02762d381e71ef9017688a8627002e169c00190bd11221f644218761013a2a5c1e5811b188a4fbc1bc853f040608bca0585030e26017463b86d30d86115408586cf04b1042e29d90710216442c1ac8a86813b027485e88910fb221940fd861d0d9e005c2d389d7040a0ea412cd3d3058a230c26a84a883f7027439f86270d5e1b3c39f90bd112e1f34448886500064f4c16289d7040a135412783a900ca25aa04ed0bd1132216c4478fd5112e21a44488865249a005c2d3800304b20e8c17b861d0d4a02fc04e84f11b0a129467d8d5d08ca0ea467380e11bfa09a40fd42f78d420bdc56586c70e4d0bde00180170b12461437d82f70b751a8653786a11565096685e888f1faa1d4c3cc825914ea1b9c538425986b227640b18259221650b23ccca870dce2a0a3a9caaf14de2a044ec83590b5e058c55644a989521b4c04793dd0d7d1d4627890668e4f506c6c9470ba7de038233dc683085e19ea0ffc0d308c207fc381c461098e51f229ad07b26d10fee1fd853489df266c27746b58d6a1abc1fe844a8d4b408c319463f88ce40a2319c6bf0d7a099c67a45bb8b4e119c96f8f2b15d61d42280c46725be14048118c428a03169c23381590af10ee685e888f1faa1b1c59e8fe904c207ec1dc44e3a8a232aa1dcd0bd1122219439191ed04c2268c101945106923e940ab902317890cc65578935154503860708ce885c7137454e427ba3d204ec171834683671b3c5524163a0e218e462c411ba3fa151c0de410b94ea49c453940e184d232ea00bc69b002d027e30e85990b9a0294233863f1d8645bc14c825f006a058c8118c89013d00662a380e0802f42f4448886502161d6438181b30216006400b8759222a000c13d811b0662140489a8179069e42f444c885b26ae2d42198c1b3021600641a780170eb24454001827b023642f444b8869127205e42808adb0d422d7a0d9c10b0eb242f444888650e06042c00c834f002e1d6488a800304f6046c204875b217a225c4348891108611c4198913502f22d6c3cc8953129e06cc369916f08aa) (ReplayFast.packedGroup 6 0x53242a78e891891194698e8a410c2e13e2309d31d14821d5c9b386d31e95150e2bf91c28a5f169ca3b89b10ae91426a5c896289b7169478b41518a8a0b540ad8d5d20920542143d19104c2268c45f83df069213347fe8286891b09844d188bf099a4c947fe8962866f46441308715002502be26d94e91a86123419b8b6d015e1abc46283690a120a4c85289828a130dac1b494e91a860cdc5b682d5015e4754130898719d622a226dc33716da0b548c880ae891b0cdc5b682d523c602ba1eec1cd0fad0cde057851d066e302ca748b2505a20d640868bfe866f304c38e94e9164a0f745f5848518221b1c2468a67069e0cda246c0af07ba2fac24284398b2e000c1e081c505b219421eec0af182653a459289e70a364734608872f06b21624a99843914ce136c101820f091a08246ec83dc891b1b1c5e68daf09ba2fb43699001091a091c047944e89b702bc8e685530a5d10e6363858906b21cbc38e834f2a6e55743fa84391fde22cc36988510fe216aca9f90ed04a22f3444685f6887322ec3ae87670ed2163c36985ab21da2f32110c72f06b2088219bc58d066e21840828c0a815f150c6088509179a1374569843914ce024426d858d00060b140e682f518260f4430987c121b602bc8778c1c8c270b143658351039647d4101861285eb1c7417a45098a8610e45338c110b1a2b4c2848c130e3a20f2284c4db07ae168c56985430872299c608858d13ce185c13a9143033e302c34282030b5e1d8435982c511f21c0c2e3846518662e541bb82e889b710e4533854318221634569835129d22c945f5871f00061cbc36587f510421df426d8bcd107a0f34533858d0e3e2284424861704ea1424605483d858a1b2c1a88c132a66081420e860711f1136e16286cb09ba33b428f86f508aa136ca99454397fe2b4c21c8a6706a244545e686d10c0a12145f54439a8a610e2284c5af250e27448724439a9d22c943978003107a150c5e68c1115a6279c21c8b6d12262fac2848c1312d6302c2cd911f0bd24fbc659496b92d6052c6f0835509ba345a4b5c5af1b0e210c42a8ea092271694622865919162ffca338c0a8a130b542a18bcd18222fac6d7850906aa50bc1a38c0b0296244a284d4e9164a1cbc4b58c0b0a1216ac26e94da92d7566ca694439a9d22c940018bcd0da210e241ecc1115a653a4592896b0d96000c41e8b6d08730d3421c871d0e3e304c46f8bea907b000c60894e9164a279c07382d50746302c41e897d18264f2438183cd08ca11843a8897f995603824bec69912f920f641e93bb17fd25f610286cb10a21df44eb863112920ea430386d30ea218ca21cc43917fd25ae60885810b12302c1808bea8d4316b42c088a11bce21240e494208a5f189c0018c450d5e1a644b586a10a5e47b45b6496b8b4e44848a48f7c8d432fac5e6858f0d9a36bc350452f8eb61d64a728b2506b20b443138003188a2fac3978daf0a5e0bec3f1953323e514be4b58003188a1a64a298daf179a1d6c3ac8beb182214bc78d496b8c4e08fc11b86af1da925667c18fdf1c6925560eb94a706fd254e2d893011d0525460e6858d0bb9220e656888290ef156c2e3436188264392186d29317990b6e0ec80d4807b279413482db061a21dc01e430d8e760d84193830c929f073468c431d86c20c9c18e494da1b648d201ec327007917e693c91cf0bf247624a5c5a103ba01cc8ef819888ff1d6c23f49498d964f6a4a3c359066924ee1ac8d1c92731b3ca0049358d3e330a48eccd51dd209047ac490f932e29ea46bcefd11ae09241208ede91af332411f8cb88e9f1db43a748798a9a000a407c1c910f11aee626819889c316948c99435219e144c407447b977a2f2c5d59251147105860b0831688bf336c6708561191d0eb6605822316310c263d58c76837b2c1c2c48b1e81e70eb40798a0f211a0eb40798a0f01ce2b840de847b14f506f646b8b1f08be0ea41d680f3141e2c8c233894328ee13541848b251d8606f458384e10b122bc435d946d191106f60de800288bf0eb40798a0f08ce4cb453d845f01ce11ec570445f875a03cca298a0e875b119c381800281e72c8c1d68b1f121e05cc46b86bb08be03cc1d48d55164a1874249445f8d8e1c74487885110ba1fd4640834f14f6173457040f3a9fa471c0e085ab08ce250c22f82752072446c59184d501e6035476185c316491aee2878b07162216c4741853511720ea442d91a1207113e62cc86bb09f1243e2c69115163d23e6365835111f217262e48fe692132e3c0014901a2560b7490f47c198561f0460f48f986a21bea381c3cd033e185c9768c432256473c06084e90e06128c0258c6c91e316c42c485051d06505445988b9105e216c9f088e491bf0f444c5447b80060d3436588d711be11ec59186990cd24f6c592887d0c3a1f6414c825118dd11ee4a192ed079a2ddc23d48df8406081459188d9a47e48aa46bc6d30daa3d2c59248d58c3a0f921dbc891111e210c7ea83b691a71984911489f895a11cc44f48d1826e04e400e80bd2011233e05e9168915326240168c5f0f1a092411f813d18f522766d28c9f027e37fa299c4c70dbd10f64cd8001087a14ca191c70f064515264e3853289773bb425d8ef487f70fec2a4488b8db649e243bd23d29460d1241bc36f106d21363558e468c37186c1058644906f)) (q (ReplayFast.packedGroup 6 0x12c401381bd196e03dc76e829b052e3ba476d82251052209c40488150d723bbc1c7847529c21ebc22b853d1cd6156c706834102e1089601380fd1de2035c27384750d723bba026cef9009a3b7407b80fb041507de2ad814e809b03f43748ef0801f015c7768ef501fa3bc40788edd001e01343748ef8809b3bbc0768cb701fa3bc477a81f7009a3baa0fbc89f104e04be40a838a809b3bbc0778e85034e03c476e80ed196e03f4778804d1db60a5c0fb8778809b013407880ed198e0a2463b863d25690496374812e801f03bc74281a701e23b7402d80fd1de212c401380d7024a139c37786e908e23bdc77c86b91db60a5c7d3800f10120892007c0f11dba016c06b800f07121e4c775909b1de6013421d8252844b03f477880f11dba1ba477c80ed196e21d40fbc6492649049607780ed00b603f477884b101ae209415180f10449015e77a8057024a3bbc0fb8cb701ee08961128edc83ef049477782251dba03ec0fb4225853a0a5c097c2251df1049607e8ef109620b8c41388150f0e049476e80f101f6355c74284750305049607e8ef105360a7414b8ee91df23b6c18f8d57024a3bac0978e7d072a32da092cc17211e156c2b08173024a39aa1cac0c1072a109c1ff431f857e03b495a8ef901fa3bc4097838b1dd50b8e01380fd1de2035c273847508e6355c77580f11dba0a7418f40578012355c07880571db90a8e45583c718a9015e07e8ef10dd21bbc77c8ef70cc24c92004c0fd1de23bd4258802701ae030403f80091c1a015c0d887910545002607e8ef11dea12c406b80c1017e02e40048e8501ea579465b8edd00aa0b8c1f1c8ab078f3f5c735431f8dde3be40978ef685c7009c07e8ef101ae209427386e91cfa11f477c812f1dd506a665b803900aa3b7403f80fd1de212c401380d7017e11d404b84e704da09c44128cc71db622ac0d4921f1cd60d04774400980fe03f47788ef50962072417187fb00f6002418f8eef08ea116218fc055196e03f480a9503086210cc2fe8ef70eaa1a7c4e742e3804e03f477880d701820a8e41284e708fa3bac8bc8ef2804f3bcc07e8ef10182009c1518ef7082e0b8a151c0270812234c01380c11df20a8c171d1791dd50b3e3b18ee8854703f47788419196e03dc3748edc804f102407e8ef1004e3bb420594b51dd5094e1cb86b907c63b6c31e91f71d5508a613882258d723b6a07ec0f901fa082e65b81f79d0a06f60a18db4830731446da4181a17e4ea204ac1f7037a060c3ad809500ba2a4418f8729126a3f3422486d31122080c3ec849d18dd02560fb8183058a06f434f873f030205cc3ab875b05de00f422280630452224444b82030fb21f343be8c6f049e0a0c12589490dee0a8c12980e5007211fc04a87890f861b5411241fb88ce24020fbc1fb030207dc0c1826d01ce06f42bf88c31cbe1b4c12282cf05c507ee0fb86ff037a230c0c141bd878e150c7b2800303f60c9c0de835904164bb43b880ae8417150c0fd8327037a15fc0fb8e5f1eca0f1c197818304da06042338245059e113c3ff820a83f715fc0fb85431cbe3d9400183c7065e060c136818103f602bc97682ed0cde0b3c2aa41fb8afe397c7b2818304da060433483ef03f632ca1edc699058a08147e143c783ee06041e38915127a08a21e3c1811eca039c1ed42cf897a0b3a0fbc57f078e53948e181f700ba11245c943c78afe0f1c8e1869f03ed0f1e1019397030606043ab875b078e2e4c48a81f7217a1c8c44887d915320c461888c6e878f15fc1cd91c303ed0e6ea74805c86071b4c49c4183830213c42a781831a620c0c1cd81f717260c9c8a782030e46486c1d4809c8737060418184f10306029c2bf8467048a446ca3b8e5f0a5e131c95b839b0532310c280825f009e1562181c4f1030606042bf830308ce51dc72f852f098e029c88d8245256e0e6c14c825f0a02013c1e383bf00051406233900f28ee029c8909233073226c4280439b8e2a1c3431286b70736238a297c0a72236091423392df20021b0438987150e1a096ca7e852f07360a4a181c4f1030634c42a781f700ba2e4a0c1c54f09e206044b9830301ce060ca748ec100ba2e5c37e86d3041515562aa81f10ced184e1968d0f0005153e2788915030113c6278857f23863d94a74805d0a3a0c7a222d0bd1ec90fbe5f48589181d0f6e5a7858916cd0f1e6ec948500690c0e55a8589159909160ae851729f908a61148735167908a62c48e8683cb0ea46664183950216245434181830207940c180170a860912105c72f0eb60d643b388b30fd654fc33690ae83cb15fc0f291c30489079698e8a410dfe15fc0c0897704520d64abd820b1482397c97085ab262a079401089ab08910796181857f14824c740c0897704520d64abd820b25c216ac98a87611cbe34cc322851d1356118c0f2430394824c740c0897704520d64abd83550e5e0f1c1ed8ccb126a111213ad31504ea185c14c826907b60c0a114c18112ee1cbc98e8a410416416c31c8766841706044bb919b1169060610581810ca2060a0c0d31d04162cb43ab8543048a1a7c3928741112e1df49b284d5148247c40c0420b8a86091434f931d14821d5c105818329ca080c391921b1fd60ea430383ee84171cec2a182450d3e4c74520857f2b0e4bb430a8613057e0b1422291b5191a381430d820b0452) (q (ReplayFast.packedGroup 6 0x1c94415865680f70284147407999ca08f479a4055809a0ca402a40619396339202acb0100aa52a4026832d00b50156309804d809a2f841cd8be4809b013428e8aae809b0254365804d007a2d241a68055009a09b402bc32b0e72000ca7282d30c262134190404d9602015c026405b8462001a02bcb0100ae0d345a4872f06a2290c00186cb00ba1a7c54c8be10da61b5430b844917c636dc00893ae80af015c02d869f17c9016e348861317c5015e365809500ae1fcc0018b010e361c745f28be10c2614ac35594a91861015e58088931f9a01365f28613065a52a4118804c80ab23bc5f2404d865a001a024c425289900e6a9d8f58801f3da465f4009a7b2017447a400780aa001c77891591de5001e0038009214a32da004c00f007201247428009009a07842f78ef2809b012474281b712ea3832007c00900923a1401c800f03ae127a007c007214a01247428009007207840db800e807300e477684af00b6001c0248e8502e6063c0c98db51cd6041c0268cb7027e383477981b700ae01841858139064619d429b855280c332dc07290ff22a63ba43448edb256a331c31e8e7080af001c0248e851de6064c888404da14a001a01cc007214a36d465b80491d0a04fc7068ef31fb600c4001842f1dee00e4ac2807a807301247428cb7027e38340db8ef302723f6c001842f000e021c00483fd0262277495a400f825a3832003cef3001e3bac01c80571aae01247428009036e04e409a8fd71b6a00a40818e6b02f6013465b80791de6025c2ab85e71dea001c77780611df2035c18c82ce81af0dbca314097836e025c09c407b8dca3be2026c0491d0a06dc09a801d009901e603c8eed00923a146da8d571fae39ac0bd8057036e04d40148139001e3bac0048ef308763bdc34f807b1dde01841cf867d015e025e1b7856280f71a443fb407980923a146da8d571fae39ac0bd81b7026a040c0078eeb00f2108c7794079a252405477a80071ddd018615884cd220d015e0078eeb00ae3bdc001843b1de5015e004800f1dd60e44a2c400f8012003c204841900f232da007c00f00ab32dc6da80491d0a04fc70681b720c204e2007cd57009a006c00e80471d56015477b862d001e3aec02b8eed08623bca02bc47d0082012474283eb071242041de839f0ffa342c4028ef51cf614f47ed8e0c80ab002403c84471de501260248054809b002480440499fae06f465b80091de6451440b8eeb1cd636d40ba90d51dea003c204844308623bc425d80e90baa009c8528d56801f01e4004c009001e39ac02680491aad003e007800902e6233a004c00f00123a1402b8e0d01ea04b202bc1111fb5002600780bd00123ba403d80559c1a04f46da402788fa505c847400980ae3bd407e8ef100aa355c67b80571dea069c07e8ef10baa01fc258802701ae1eec3df87f909ce1d8c23a8ef91dde1ae415080090f22016c776405581fa3bc402b8ef50962003c06b80bd01da03c40778cb71dba3a1402a806100f63ba414d8cf707c61eea03dc1112459018607780ed18a9015e030812500ae3a1400780bd01da355c087807b1dd603f477880ed1aae049400780571d0a025c84787850f5203dc189833f0f2e38342e08e6a81ef03dc02b837c824b015c07e8ef100c203dc76e86e91df2220c1be407b80ae01ec65b8ef301ee003c1be8313007300e4706410f82ee45a47354097834a068c77483131c1901ee032806180ae003c38a8711017a018462a4057818240ec779404982f636d201cc8170259003e779800f00723bb40268d57009201ec77580fd1de211f402b407b902e012202bc0f51d0a03f477884af004e035c1d885d300ae139a024c00f0182012481d8e84809b03b4077820a809306f465b4039801e030401c80491aae03b407892b48093030400780391dee3af477580fd1de211f40248edd01f601ec3728ef91ffa3bac07e8ef108fa023c007802701ae19ac0268eef095a139c2e983b080f73a1402bc8270f0e060a026c57120fe401c8134049801e03f477880c100721bbc77b4039885e1994896400f81fa3bc40608ef5001e17547428ef301ea03ec65b8edd00723bb473e842f11a6101463c865a807302f405f80c101fa3bc477a85d51d0a27046ab80f5196e03ec76e8ef300923bbc01c847108fa3bac1cb8e7d198e18f421d864a8073012477780bd017e030407e8ef10baa3a144e08d5701f63b7401c8271024900e605e80bf018203f477885d51d0a27046ab80f5196e00e402a80fb1dba3bcc258802701ae21cc3c488091cfa331c16188a50b6639ec1fa8eeb0c9218f421d86b0809303f477885d51d0a03ec76e80bd017e03044e08d5701ea32dc2588027071e11d416290ad0f121e1440487fb29c216b422b400f81fa3bc477a802700ae3bb40078d5700923a1407a80fb196e3b7401c804d1dde06a41608096809b03d465b80fb1dba013407e8ef10962009c06b807b09ce209c3c3822910e501ee07d8edd01ea32dc03f805b01fa3bc425880d7018202f4238847d0d723bac76d814f052e01ec84d87d50f264a340d68e0d1cd6043c09a407b84e20a5c1cb825723ee078c7558da30a2e421473e4049809a01fc02d80fd1de212c401380d7034e05c403d8793104a06f484d84e7196e11c423a847d01ee3bbc7758edd00921bbc77b843f04a505c602680fd1de2) (ReplayFast.packedGroup 6 0x21403f898d1b3a206c3f483ff13be0b9c8f7832712be25041a790ae87ff021403f8d9d10462214410858d0e3a1a643fa865d069e1b4c36a895f1b520fa21fec3fd0d9226321fec0030d8e1eb44ef43f586a21634040807f039a06243dc885f26ae26ca1f0c5c707e63e02014c029006229f433743b988e225b208ac7130a26143c28883e1022a0ee401a43efa9d2005a1cad1e907290fb636a88f086c31b541b043eb940222721f0c0330c4a0f821f1c08b07b90f8612f83dd8d7e3b6436143d7803a013c99b92c302d506ce304868b03650f1e395890f1fdd02de8238a2d208e543411682bb016d0f0655f805d15750ef621983ec874f378c729813d1d450e7e2158964851b5434707828c852f17dc3828296872f0d643b843958696231c1a4438d86aa1dc21c3c3590e650df61df83a686c322bc40e9268868b0ecc9788296867f17641aa880e8657142c94d43239a86383c1bf4321915a333a18cc81718f90c4e26e929a83470d340d141c38f9e221a07cc34f0b62070c22681cd0ba603e40e18471228e13740b981bb185903e61a781c308e21b2426e80f90dae1b542e985b10b1a30ec27b8409039a30bc2ed8f8d10aa130c2608843186e30e4962838f21e6547a07cc58d0b621cb42e98e8321ca40dc45b88b90efa216c37a85db0626310461d84c709fa03e41248c188627451c61e84d30b9e070461381751849070e189832b03861f6c18c41c38656000c3548737062644d430e8173065e0c8404f82991e76070c33f84230e9d0c8619580030d521cdc30e83230b1a0c840a692c524222114369883b0cf20fac2a043218d5216342d8872d1c8e0c8458a8359039a1daa190c34f0b1a0c8218cc31f06320c8c1a7858d10860b4c9628c0686570c4c18c8323069e0b7c2c685d3015e1874195833f0b32119c7a584930da61c3c38b850f0f6213544a9432b86260c641a782df015e0c8c2c681730b621cb4195833f863e0d3c16f858d10860b4c9628c08865744d47a5811b013e1b4c696836086470c4c0018f150626000c976834f05be0c64057431386260c8c1a7858d02e616c4001831906563aa445988b905a6216c240432b8b1a16c40e68f6b179234dc57c431380060c8c2d88319062613fc5d6884d19222bea189c32306560cfc18990b4867f13fc1ac884d15e50c8e1a782df0646000c18c80af065652f45d7432b8b1a0c7c4178ca120610c8e1a782df0b1a2f2c190c2d3063f21549ab42df8b1a16c416f880a86334f0c189c8b910b64d5a183c7370bf10c1630b86bf0f324c9428442e3a182136a169c71d212d0b3e2ce8b890a710b06480844885470d649c840258b0a142c2dc85c3252622cc4328843004a355207bd4ab01ed0546014815085431ca449a41818bf6060214ec11d07b90a5e2c78526822316941e041078222041a143c58322a1003636d800c83fb47b40fe42718ede1e52131c0c504c5095e348893284a71b2428f42298d923c6a112c305070d082e2c7862083c718741f041e1a1d62bb20ded45d163d06de143848c835b0f0c92d41a988ce3d2c7cb9476834f0f5c2d18000834b034c23741a38d9622820c9ce2519a604fc6e1418d831a2d9c0c9839b16c5064e0c9818d16ce1a7c16983270a3a2a1c365844904060b14866818304322d941919200832706345b384490006064c5b28b5325da2cf43538add042a1474543871b1fa604ac44980fd1436237c6b485530d3e395207ec35101f9064e0c68b6715ba1124101851d150e1a4c0c7c223058a43320c6c61316ca0cb41948add031708c403641878fc2218a0c1c6d50d1a4d9a06fcae314a5009e06f802682f72d640958ae082ef3eac5fc40f581ea29ea0b8d3e52775058e10183a902631a6431b412d8932341a092d50d20ee0a3208fcec920de0e0a087c10f096e12fc7cf410f9f3a12e47d44107860e04da081d4b10c8103f62c986d10fe503de655834481eb081459140f3a7d614fa078c0f3163103be8118da881db151c72640d78aea41b204ed45301cd025e28383b680db088c003404d8d8e1b2c0268ab10d8e1b2c18d911515921b9c55d404d8e7e1b2436387570eb201345d5872320a21a7c4488897111e22643d9882f0f9a3f543d2885b00c6080c0368a3908f6047492e91cd178653ec4a881cd030e1bb427286e3028a092c44a8fd880db1b24363945317861b9c5da404d809a025c391850d013a0ea43639051112e204434f89950a1a411412a803300620efc6d98b8309aa01b204bc04d0eae46ac448882f1086025c36380d701da0ea44978bee81db169c3b084eb0139035e448882f014e1d5c88d85f30b4e350429787e7238d025e2838568809b025c02691ab1122223c44c87b3105e3f5442d80d681d3080c6fc40d78d921b1c36587570eb24454001840901ae295c600811d12a207349c3818d008245843c788030a460e341de40d78e461d149288749023e2974a7d8801230d01363638bdb148a1c8c828889910b61cfc4d691150099025e36380970b9a1a7c5a5816306b253a458140978eae035c8d58891105e148c380809681af1b1c08e869f0b9a058c50e835929d2282a04bd051112220bc36387570a0a025c1d480d70a51025e28285030d8e025c06bc11d149d025e82886c71132216c44887b30eae1d648e394fd2072446c6e485e10296023c0c58a5c810f))))) (q (q (q (ReplayFast.packedGroup 6 0x47bc4fa8003058a00f4503875908920a840c18db70da612348e792ed0d4e348a02bd1ef0eb20d4401e800314e6015c56384490406019c24694bd24b62ab41d4877f156d019e39782230306187c1638067010f3c3444787e1112e1df411186930e5e46c436a82c326ca12c404384810e0e184422c82fe80af1cfc309848d06a22b1c02b83f5044629ca249c49306a2184c56344938c26296a246cac506a2296214cc625005e09a4170819305324c42240c60f010d03ae07581cf0bb911fea86955a88fb096ca5c828e88c70f0c3d044198b36029c23183bf094d0f8616a918d06960e261aa814b21750c4608e86a4853f056c22742398622252210fca2d0459022e045808d0d85064e17090e2827f317c09f88ed0325081e34290df0d4505266558165068d049e06180c70b9d048e6fd867d09a602ea041c167123101f614f8dd280a7014c06689a900060cb42a6832919462fdc58783f5043e086c0a48083040608e465786ab088210bc223843b17f6337466c8c7f19ae081c26b84e50712049c091807c8293014c19686850195020e029832d010623145ab4083865e014c0018329161e0cb41188ca3019a15343b6808317f61aac1f084192aaa0ccc95b85e48107014c06680030a9a2fdc2a5808314a2052423e89448107014c06680030a962f543b68915176e377495b8bf080a702bc029839b17f5014e0298bf7015e1c6c28e8449157a080ca29911514a2072c5db4053815e11fc5fd808329d22c3c38d851d00062af446f8fcd0d96014c5284083a9d202bc5ea91ab08fe2fec224820d042a000c4d7873d0c2e025c5f88e0505b2020c652447f873602ba0a4c149176e53a402e80af08fb2f543b6829d209a2fc20a4cbd5076605240578ecb127d05262e9809517aa0ca41fa81cd023a413c0a4883304720904a2342498b5a4a6a007c249001d11ee0af8c690b361eaa148c003064e0a4223ac71b103901f603e87c488b301f47e0445780fa1e6a222c07d0f25110e03e879085231a9c733829105d110fe2d8872d0b0212a49e8876a886733cc09f8e40851b380414641f99c7e07e2215d55b015d10663b68b81195d105e2328702881716bc2dc8b0a880b4bb45d343ff8d2225221fec2c521963f321fac32d0c26016a124c3f5047a092478843f599fe3d1a1f6c70921710fa61b792b487a330341118b1a878f015426e8ba6867339740ee876f00060e8c27a84ed1956347c1c1430d8ab60c3419c80ed27b10ce62ad830d067203b42e343398672053473b8c2906020c9c1bc836b227e39e41ac8b2316222bf436690868673053473b834f0b0e05cc73281cd064e0ce47d78b1f0a160d6475c43398ede19ca186c0890186031c8608d4d21d6258447589c5069e05342c389b50ba216e4ac4884b0fe242bc4a183271ced0c06733878b042a0834a5e899b06020b94193873d0c2e1c62180c8df1c2a23140be83d1207e44e42e393d9186a4d1c10682151336418429f8a95297a0ba43fa8861015e016c16c877d1faa0f1c0de896704a60c3215bc4dd0d92067c6f983a90d0a229c317925281df098430e80ef034651520d9c351036509d616285c90df5078e46f8002810b0de40ce407f9e0a02ba03ec07d00fe4144391807c8107315c1fd40818bd226aa03fd4e9112201fc03e805d0fd6021449b808103c6255a040c081010646020f1c88f1faa098403e8729231e0d543b387710da6556c1f440858a3a01fe03e805d00fe241422488911086020404281e311fe076c47d827511ee44fc3b79013120509d604280811122210c0ed88fb10264044242890283c7223c7ea88911026078c47b9011239a240a0f1c61700fa1bf42cc82990da60adc90f809d274609d203fc8910fb21b2c0f1820300fd078e03e805d11221fac4498081010a112449b82a1293a018c36986d512ae44541f482d513923d2c99a89ba80ff01fc0418cc4827b0b5413091d5232215bc1aa892d0d81028638e91708137026c05081e30d7a1b0c12f8ca7028d01f603e813d048b21e4066413d848a242c03e9115131a1b4409e88e90b260d440408085230647342ce89c3133a076c38f8ff0848b04f403e876f090a267418087ef048a257c88a8e69131a23a42c8808500fe24a48f686070c2e080c4ef83b30c69091609e88e90102020c1a7833905a20912180c07d0ede0204042884903b639a44e141a3a00a0984271413da8a601f60d1807d027a26cc03e81a3027a270c0428171048b53a44a0413d819a000c1968613065208c42a583e9012a0914398813d00da24aa09ec5b10102021428581710d1e504c490813d1f1d068e4e9832d0c260ca4118830107d101f60d1807c860301b4498424580da249a0d1c0cd0eda000c19686130652152c19183e900da24c449083ed124d01f61fa88e913a6021403f800300fa26342c58d9d103e208c3f28885048a277c46f899d0e3e0c044858c870346094c4af86850bda35d2180c00305ce2e3c8f7832707d2257c49d8940848b274c03e898d010a01fc1fa88e91b3a208c442881f10621a64129890b0872267418789b280fb0fd44748301133a000c4e9807d048a12f422792df0da623c44d943f593a601f4042808302e6000c1fa890b07fa0ffc4ef869908ce027c1f486af09f21b5479186b71f610ffe0018211171e2c9a1fec17307ea242c1fe80030102) (ReplayFast.packedGroup 6 0x7520a8c16302a247b20ead03117e5054610181291812013c5e0815117be0ecca1d8bf3206220cc42881d882a3005c0b185a502a204440014163802e058c0ea8bdf188a000a0eacb6104022c640278bc10252302400b945303a90806a728163809e2f040948c090d9a080c0b18bdf28760ecc34c8bf312e218da0ecc04f178204a460486cd026107566028bf3035f0c3c2438eae82c72d8400b8bf329d22c6416888cb128e3012094c9c5025208440b18b611212539405783971631058e108923f04260b5480f8003171e38dc12e9371044a0a32094c01728a62b1c0948b61069a013c3b98bc1180a4d340b187f5056e20843be890108aa21bc1d491430d0a094a0b1c0170e3e078c5ef41298006005c0278bc1138a023c134812924b652f41ea8c5728760d541a08bf30566168460284dd054904a6027808f04d202bc36a8ac7138a005c16283ff0d2221fc43d87cb1faa00f48c583ad06aa092c1ea87d0811f185c895927907ba06b4ab4918c809f013c6048d31158e1b2c4e28617000648ac976841721be080c0578685058a1b54379887f0f96092c1d683271965013e001808f16c2005c0278751024a271400b8cab03c1049627485ea809f023c5b08017009e219436385a7138a0ea41e783bf1aaa321407080af001a0494563816302520d040d786d322de125c0ec86ba835f0f3c0278865138a023c5b083bf002e03843638125158e2fcc39683550ece22dc3be89388253187400b85a72ab60d2c361815b092e339c10086630d320dc409441638d8e013c4328162811f000c02788650d8e023c5638125802e169c4e28699024a080c89081d522920f12092c0a70c6218dc30383a908fa18aa047c04f0fb2219436389c5002e0d347fa8699040a0b143348c6f13ae0a0c05782510752023caad87512046074c059404f8d3221f43638017009e04947f684d50de2079c12d862a824b2b1c0928b61069a013c43e86c70e3a189c00b85a71292081416286690dee02bc26a911503ce1d8430e85bd04ea39c448f8094809f04945b083a904b209440278ac7069a08144eb93fb18dd013e12c825110fa08740928b610d8e271400b947708ca097c0d786d5015e013c0ead1210b4e1d841bb8254809f005ca3b8465014e0ea42d389c50406013c6d1863710c61fa40ea8b1905a20d6497b833a83ab1ef408b819a835f096400b825b10fa0874a3b8461014e22cc2d389c517e6067439681d5035d096643e86c7002e096456380a7051e0afc0f386f284b321f412c4125824a47b212cc1e7127107660ec874a843b0ea436384d50b961bc45ec86d322de02ba0f3c6d30daa10aa092c01710fa1b1c2d38125003e007412c896f01461eac02784d5043a055c25386f11b821b4c36a82670855049600b887d0c4e27140928ac718ee0f7c642834b02b60c0c06e41258d8e271400b80a704c23edc1ef82bf190a1bcc8ea86d303cd02a636386cb158501ae36586c91541015e5998e30802f005c309806b002e000c02b832d019a1db42a5854d012a0b4c42a80a914b2300c1f9906881531b1c38e872b0d0e0d82035c01700d60ca458a86130586301a03ad00b201213d482e4017802e01ac60486c7002e01d49a38c0500d6302438e8a5b00ae207442a935717e501d600b8003015201d45c8801909f502a600b806b0d8e302203ac057002e01ac604871d14b61a643f9885d106244545e08075090a2f7a03ac11d052d01ae035879d00d6084403a88d9000501d6001801700d608440548075024902a636480a9178104960358211002e2f7c054c6ab195d01d6035801700ae01d43558a5b0c0a2fca035c01700ae000c03589c5158e296c18082c509f62f7c38f86eb015e4bb42df8bc10dc2080c20d878080d7000c355806a802f000c17f831d002e049439180571a8e1b1c3658ac308920854106861725da0f342078ac5017e46c4054845b22190c761cd82ff063a11241068215002e04940018e670c2e069c97683cd012a103c248845a863b0bfc517869d0032000a17fc0170e46015c031820305fe3d0c34f90511122225c3ec877d04720fbc4bc42ff85fe015c47742ff802e015c16fc7570e46515c3658aa0802f53a428e812500ae005c58a8b5d29e2301c16f82ff0307060ca9f42ff9b2e1fb216fcb150d3e398a0c1c2510da6556a092c48d0e461c6c02b8003063a060c224851d024a080c5398a070d96072c6a38af5222a18320c1c7230e36015c52b9051112615ac5de911518020b7c5f74125a1d61c8c02b84490a3a080c828869f1122225c3ec877d047227d422482030d3e1c8c82888910fb2225c3be823910d2224c10682150a3a1c6c2b58aa125da2b140d386d5155a4f1c382834280af015c17f82d50902060c1a8836518122b0c001831d231e098446291d506aa0da41b58125051e4b3c85288a91312369c342844120e21ba41f5436585fe2314249848105fe060c18e8b1906a22b1c16a918f04c247541aa836506d60e548f68fd10d3233ac3b8802d015e12766c78da889270bfc246c31d002d120649e82ff83060d3c17f8b6106520fd43098b9d15b50bfe0c1834f00ae0fbc5ae418380ae295c0c183ef14b5060e19483f50c26281c1118a5880af015c28e818313ea0d3c5424183869a0d4450c4057a3de015c01e8a070306124c52d848d0587088c1fa418380ae)) (q (ReplayFast.packedGroup 6 0x89c8ea40e795a2299446280e7239a303c001832700fe2c8c28785970002228c1158bcb17fa071404884dd025634e2073d1ed04062b4416286cb14ca0d4400b8c970b0e09440738fe71a5a04b6000800281cf2b4416286cb14ca0d445e5880d012209fc60f8c2106d2436c1ce8de0814723148f68327239a303c0028a65039a2784104820f1b6e3764051918f04c20dac1b48ceb0f19028e16a849d0d5d026e287876f0b2a000c48882a70a8e06ac04d85c503ae09c204dc033017e098a002d453181e039c5b580050cb201fa002c59b0ec2026c051837b0009028e941809b8136514c607832706da2c8c88f80a316d5026e4f0825500621454236946d013500160028b6b05260a3c941837906e6440ca748b232a1a0d64a6240f38006106412a40e7a9d22c8c051cd0d17f90056867891b286a138400a8a9311e501fe03f8a6517d20c445fe407f80fe03cc5b5407f80fe174c05180e681e7104c03f85d317d216246968ad1069a03cc00b90890e4d03ce5f485891a5a21847ea80f3252602bc7a58bfd0da623c203fc07f01e716c45fe407f9f222f2c5f485891a5a2b4408d8a6500fe005c079834d01462daa03fcad11a5a2fa42c48f91023629945e5807f16d60d34226411b86a24d52079c5070b1211da051cbe913c2028c5e58ff5007a2c8c0fe88c507c20de4a058c76814716bc750885510a6210c7ea803d273a2c8c0a593cf20b500164f0815f0b3609841a49451000a32aa03fc47b23d901761048a2c80333d8c7af85611ce500262258002800300042a580cc800353a400c80a300ba000403f811b002e0f2c2d1872301e628bc00490511122223c4218fd5025a40cc26a84a108aa3f1c0278b0c825b06347548b1a81e7563445e820d042a069a051c019000201fc08d801729d20f2c2d1934706024f640a88d010a16028c22a84a109aa175c94d88551646283c34b8ae0814705c413781cd141d000646588df0b460f2c29b85130a0653a4079817300fe046c00b85c70012114c0a980a3014e000462281f1025a104c0a8816316222c8c5708a7b0e3a0d3435041638826058c5fe8b59157e1c741a6822082c716040958d0d26a6505485c929b1b1638644ad84b309ca4aaa0a8c18d163e0b2c5fc412d80ba46ac448888f1132210c41c885b024a2fd46f68b1a824b16047f1935b0bb101fe03f83cb0ea2168ca4d8d2b025a04944bf412d8b460f2c29b87170ea208bc051940b09d2066c70380f784ce03da03fc0190b46054408d812d27b20f2ca4d85c729d214e478b91ed192e36dc73883a10c8e1ae4214844122ca01fa0a8c301025b168c3b094e900ba168c1e5949b02360a640968643034d04b600b85a3145e23d48d5889110860b54462836d068e052c29b85030ac904a61e0860b14524c4c566410b9dca0632073c0e7002d024e30b809281df166400b40a985e2005a035c35525b5015e02e873f0e36293c64083c0809f27645aa4041830211fa00bc003009e010442684ff002e2454066854d00ae2c241968613046201aa02bc0950152015c47883c712a5015e0208b130c26010419680568153010436980a90daa0c1c60140a98e5a025402085b1015220fc41d88b910ae0cfc3b440a98b6202a436a8b1720962f72054c6d3060e0102027c041009e019e2a680cc809f013c020876d06520cb4309832300ce2c24035c06d00a5019e02b8b131efe2c5a02bc0410eda0c8c2e3812b00ae01b41f9404f808203342a685c711ea2fbc0208329065a2c54651924a8083013c1cd94e90006005c02094530a3a013c03590bd00ce225c5398b130efa230c12986d515ea4bb458b406b8d3e013a033c003002e0104a29851d009e42f444b877d00ce01ac46f8aad17ba0154129840480d7019c020804f0006005ca29851d00d6005c5608c0300220a8497686d30bf101ae020804f0006019c85e88970efa02a400b86171cce1474373806b16be2b141d182a104a61b4c5df8633079a1d42035d2ed24b60ea434a8bb080cf010402780030892192436a8203015214743918017126a088c542806700b608540358e670b4e105c38540a98006013c00b80410a3a1a7c85e889128a6399c22482030152169c20b8ff525da1fac00b871b11be32cc04a8379064e065c0a580ef103a42bc3658a7281df1d641a68ac500ce29ca054c041009e112400b851d065e1a7c85e88970efa2244a2980a9035a237c04a80ef069a2b045508e5b158903be38d82df103902a630b83dd243e0694480409387ba04b4132921e8083005ca29804116ba005c0498ac3180226f4027872301521a7c46182c50da61b547708c0709aa137430e8bbd00061afc7fa88dd045e231413488e0812701045ae89bd009e1c8c00b90510d3e225c44788691faa00f41308b1528a203bc31484c51c22301a020cc01009e1c8c828888f1faa53ec44b877d1122204c34f812904da26e400b817302162ef4627840709ba197411493650da61b641638c0722de1154244886f0082024c3c284430b6e4cc2085c04f0e46414400180170216029c5ed87a317dd04a60278ac3069a1a7c46186d5180e53a458a90bd11221fac0c18e62809f0544563804f178204a460486cd002e058c5ef88cb180a4d349ec81d58d320b143274163825230240278bc107660544563820503b204a4604804f17820ecc2c7886b106a) (q (ReplayFast.packedGroup 6 0x4418d809305aa0b5c00d808b16fa180ca4f86850131024e049808b809a013c00885a10d3e022c0ee821712de0852049c00f073653a4008804f249a024c3ad8b2b0c0625e4394809b1e7218648284093809e003c026831b01261a7c0384093801e013400890eb0126026404d8d530035026600794e9009a013c031866f026e1a7c1cd91ab112220bc449806326420c6c23a8b790132027c8188a3913f2282c6eb812b0191024e007804d009e53a400880630d0a4734049409f86a2084a04cc39b0e3603cc55d4093873629ac3a08017192e07c400d82f117a6494452740718736044a008c04f00c6003ca74804d009e02641cd8a6b013e36c4172810100e21a7c5fa80110e8231d4054815280e30134007809f013216940278c8b029653a41cd8a6b00e2507c2d8918906aa024c88f801680e30c6c1cd8abb176a1a7c16280708203003c0268099013e36c4172804f0736313c32c852d012600442d88e80813f0134027800f29d20c6c1cd8a6b2672351c1cd933914d61cfc38d8b7f23562264449885b013e0f04079cbb501fa293a04fc39b0b624d5c81984dd14710266026800f009e02548d58891105e0c6c47780f3012a0134027800f29d2022c18d88ef01320e6c8d5888f10722fd458d845d1bda027c0c64099801e0134027808b2356025408082d501310406007804d009e0e6c39f94e9012616c41e0834d16a9026604c809f88f6005a04cc39b230a0bc45e9408b80c6013e026800f073653a40018001009e44548d588911086022c8b786d31fb21cfc1cd8a6b29de1a7c49a935f0781022e04a845508ce005c47a88b0809f003c1cd91150202013c46291ab111e3f546f093ef0b320d5447a9062809f1874045800d009e03541cd80031912000488a82d5029602ec8d588911086027c2dd846705320262080c00f0736000c000911505aa003430e808b017a0c5c0a4814b23562244421809f802e025447a85652b122222034c22f06620382027c61d011602fc067826707c9013630e9135009a05e402682610c3a0aa489a8063231e0b541078209034601a2026c00f0736000c0278001222a46ac0808095112e1df444888430d3e013404f801711621154678916e813f44d40d4809e8203003c1cd8003009e000488a91ab112e1df489a88f5013e1a7c02681a8809f003c1cd94e900c6013c8e68a6b01261a7c828888f0fc20824058c5ab239a0e6c05885b129de2c6c66f818c81630e6c5aa8bb52abe248c527820f028d024e1cd800f29d229ac04987830d3e1d0444c885b01620d647508af881630e6c7508b3e812753a4007839b0d3e53bc62c404f8736003ca748a6b002e1874049804f12f202c42dc869f0e8214ec44886d3108606aa058c39b0e362d54527955f1651013e00b8093001e0e6ca2988f5009e514c00b80930736003ca748a6b0c3a142c22e869f031a0edc3a040938736003ca748a6b0c3a1c6c56f8af9161a1b24828850b210e0edc50594531635020e30e950d045a1b7435f4075841e018a007c449041a399c0eb8003035a020c03a85c70e7e4bb430e83dd24b6147404980170522010439183a9006a1a9ca5e81610aa64144448888f105e3f543a480550162003c21381a50cf902c6874865f188e03fc34f938480eb000c92d851d08924bb404180170522010439183a90d4e52f43b780751702053c95a407580064bb430e81ad01060f7492d851d0892024c1338e6703ae083401a829102c22684a2980b10ede460c39186a7297a123c0f4822500ea048c0804225a8a602c43b785ef102e04020f4c017075214740a7c2bf21d2053c8e786d320a2224444b882f0efa1d245d093e2820304048ef83828247077c2f784028203399ca6694ad0bf20404811408383ae399c00181ad0892083401a8ca50a3a1a9c14880410eee0894335808322564bb464380b10c3a3814a5e873f024647342a994cd11a204e467e8450824715bc17487612292460c39f83790aa61a7c7a38f111af23c9c75281e91bc9020e24c86b902ce56040918082844b147400181d71cce06b4224820d006a18746528e050522010492d86a7239e49e433e846b22f21084112816705025332112d4b7007d088639e83a4843b1d1c31d88c2842f39642d58c5906aa01cc4c9916c842b46dc8b640f387362dfc5bc821506a203cc55d421587361b9c5274213a4ba2aea076c0ed000505fe9288b4a81e716342d88d1902fe2392042c59b014e3fd404280f2840346ac44c885b1122210c41783148103321c733808083b3494400b41d7842a112208ac50f0a221c4c1f18114838b44e400b41aba5b23f1a0d3c57f23060252004c5530011069636988c883370c9c492418b84be19da0c0c575002d058e62d801682a7169429685f505d5006e001854700020b3c00d821700c5043e3668d7a821b151c00a40e7812a351a051c671096a043a002c00529d22c8a002c00516d60b441ac80a317fa043400b40a397fa53a4591800516d60b441ac91cd066a303a03fc2ef031602ba002c0a301ce2ff400280170a163d7401e8b23014627840958153181e4d2c03f929b217213541aa82f709ba2f2a0a9c0051eba005c01e8b2317fa07742d0940911962fa2051cbfd0e5a0b540a98c0f0b62463c8ea835502961da4459884321a2028c00b415397fa473488a9453002e2e440a8c2d5231e) (ReplayFast.packedGroup 6 0x514c007869f217a226442d888f0fc23f5444b877d29d21c8c01d804b14f22a2c5658aa705a20d5c1ac94fb0d2a08a417d889b076a0eac075821b08b1012e01d86d5009601ac53f404ba9d2199c32e90c6808f0044a298095001e1a7ca74803b293e013c4b6404388da321c4d5403b8022514c01d8043002d00ee01d8449002247bc04e80808087004401d91ab112220bc021865505aa078c02a888f1faa224c02393348087004401d91ab111e3f540f18043009a0154023c45513c6473a021c03b0c86003c8f791ab112220bc02380030892185c0f784090736012c3a484550752010c38191cf05ba310c8a193250a6612ac056880108f211cc6b18d591ae608f4815805e809b0134a57805700210136008804d00af056c008803b0006112416a8643041a078c4b38055279a42f2026c011032e169402a8de106aa1a7c93d404b8d3e42f4448884303b6052c0254045808a25a2025c03d295e003c008855b008e00ec00184490c2e1cfc8f78197032a1d7c2d3804b015a4da404780c1067a310c110846e808f000c01d8449002247bc7338617001e43a486d865f2972310c06a8d5f08aa03fc8d48081002e1a7c85e88911086011c9cf81da808f000c01d8449002247bc39f8e6728a6436c87486172972035407f8d5f235202040078c430d3e42f4449846f05aa00f4018802100ae005c22a933500a900ee007873f007a00eca9986af217a225c3e68047057e436c02682030cde093c09d8065118a0dd4016404d8022018c7fa8377203d011e16a82eb007600441d1839b001e1cfca9990bd1132216c357803d0cde36dc09d805b04d231dc7388047009a252c69f813f11520bcc00b81c923662c6a02dc03b0cde43ac007918d06c601342278012809b004401d83a3007a19bc09d800f0e7e1abca998047118a0dac016403b84c200440b9800f0e7e54cc357924d217a225c3e691ed28a200ec03d82d523aa009c14f81ec8077080c130826d057e0b24145824b049e0cdc1b480d91e41006e18482ea802353a4001800f0e46004430b851d00363c344478fd5009a000488a84f90076005a026c00f0022112428e81d70c2e399c39f804d0582016c3bb846d194a51c202dc0110a3a006c3918f0d009a013c44b877d0d26005c02d841f0e8607ac4f486d5072e01ae32e818c80b7004428e801b00061c8c224804d009e1a4c10681d71cce460c5c2857f0e86036c4f4938f072e49444f5404f918253c4682404d8006003c39180110892147400d8693041a075c30b8e670e7e0b54027803518ae0fec00b8057009a1dbc02d835520e21b4c11091ce80b737844a6816a80af399c10682d50e7a13ba027c00f0022006c16a86170e7e1cf438c811700d63782026cf0d111e3f5401dc03b24a2015436a954280773c3401d8097271e27da01dd38f13e1009e06980f68037004430b8003001e00ec00d8001222a13e434f8017217a224c0138a47012e297a013c0950e36320200dc03b00221124101800f0e46006c51d869f20a20d4444888970fb21df411c401b8076004428e800f0772006c10e802706a223ba013c01b001e004428e83b90076112410187230006102434f8a47141a42f415083fd058a224436986d71dc21f64417927909ba0944a87827d239a009c3a48016803700ec00780110a56112410681d70c2e399c39f871b0d3e12144cd90bd0036225c44980070efa03f4129950e8077004428e800f0e461c6c4fd90511132224c42d803b154e15ac02683c9090a1004565404d801e1c8c828889910b614742008acb239a076201dc00f002214744fd86170006000488a84f915662b2c100801680370b94a38401180363c3444787e10d260044001800f07361cfc926803b01da0004031873d041e082402691b1016223d2026c39b04c20b548c7834b09de0d540b388f518b100ee008924d00363c344478fd5001e1c8c01d804d009e09842e682d5231e04f4756807500ba0482027c011003600ec026804f249a000c0c580a51bb2471c2d591b0809f006c027803b034e3c3444b877d0d261c8c1cd805729e20d3ca2b8af880af396c59f404f8736282ca788a1c809b005c2d791b08077006c0078011051a0e6c39f804d0076282c52e94f1222a01b450e806304c20b548c78ceb25160e541b486af11510136786888f1faa003c391839b239a0f4458d805b29e206348c7813d27dd00ee008801b0e46005c01d822329e23c344478fd5112e21a4349804d098a1b5432b404d873605fa01dc39b24a22c0a00dc00f0e460e6c531801b181a4734242801724a22f9a00dc39b001e298c2c68bfb0b62253a008c69f0022000c00d8001012a003c391839b00762b3c573939280770e6c008803b271e2b2201dc39b002242f444c885b1126000c00d8001012a00ec9c789f880774d5c02b401b8736004499c800f00361a4c5678bc915ce1b44477401b86360e6c008800f217a225c3e680632642080c99c804d293e2b9c11190cd049a00ec07180868023003c1cd873f222a0c6c008953314c62b3c508835e80230e6c0018011222a018c007873f0d5e0c6c0268e01040620343498223003636f46ad839b219a527c0c2827913f101360078723073629dc5908af914162cac34986d1109d00461cd8003222a004400dc603166225e2008c00f0e7e0c6ca998070801f0e6c007804d009e)))) (q (q (ReplayFast.packedGroup 6 0x9fa071c00f0006019c24294530386036c0e094e90126013c075918303b216e474d81752879003e0018067090a070ca748093006e036c09581c10ede0d54185800f01c60da40d48fb90b720764300844111520ae483b821e8353036c09591590c0207642dc822481c70bb45c08c62801f53a4033836b06de0ba400788c50352554438887150cf500de0e0800300ce1214a2981c3009e1dbc01b81df01b6038c1b582ed1702372a071c35500ce038c3b785fd0bfe13b427a81d919561ab403841df861600de01b876f090a000c03381c3044e0dd40ef81c129d2024c06d811f025608a40be91ed1b6e438419082c5231e023a114ce3b1c72373c2dc842d03b24772113d4e9118a05f47aa40378382000c03384850386514ca74804f0ede17f42ff838309ea076401b807102fa1ab406d41c1a306178c3b7800300ce1214a2982270706070c2cf85df03b253a415f80ad0b561b240e080af0d2222020e0c04f254e52fc8ab8da7017a0704852803702fa3512113c3550b56000c0338485038653a404980db025608961f6877a844353a44df8369118900de01b91ec8387088438f800300ce514ca74811d00ae025c0e1810100c603ac36587f30fca2e3402d41c38006019c08e94530386445404d41c3a3da080c00180670442514c08e809729d2015c1628225015e1a4411186d50496070c4a44225a8a6000c033822129d204748f688c508e220346db82d500ae03ac242876f091e08941b48de10296016c3b0943f03b1089608e8097058a11c41128227000a245c1d983e71ac2387409580de844f1a9c712812b00b5089608e86850d32001402d91430256382c710824106310886001806728a653a408e8057044202bc1cb810500c50886001806728a653a402b822106aa0d648c780628443514c001806729d2015c3978b8f000a445404d876f0ec2076411088b50ed216e402d422187664f1210ec70d0d89086e7ba85611ce9085e34c80048303076c0c042159d4e395c0a08d08842716042c2809c841b03bc0f68016840f10241f842018ab616a20b6c55b02d905be2ad816e802f15e400b41fb8af6005a0f7c57d002d07b6233801683d711ac00b415982b2005a0b2c165002d07a6236801682cf059c00b415f82be005a0f3c515002d078e2cd801683b7165c00b41d98b2a005a00ac4150029075e3668344809301241cf41bd93ca0e52014c2d9005106ae2a382ce831f146c0c74027817e009a020c0410a55052627f814883531dbc4aa41a78c460df20d2c5890a6905e687581788347034c807419b82d61d9a0c7c0950b06062e8e68016822f0aa445f861d06aa462c0574105815e0e340db40eb8316041408b850f01d6562c001418b825a04120bfd16f015d041608291cd01d703ac096809482fb024c1ac807082f73a3c3a68e9c829f053c04c80571a1a016a03fc0a9070e0202007c00f00fd0016007800482ef003c0bb410b801e042a0b5c00f03cd04a6007812882bb003c68040f1801e03c20a7c00f061905260078300828f003ca4a4145801e288a07ac00f01e904fe00781bc81bf003c06f413d801e05ea09dc00f121d02be00780ae824b003c3054123801e18fa090c00f1731045e0078b908227003c54a410d801e1252082c00f09f50406007817c81ff003c7d740fd801e3e4207bc00f099d03ce00784f281db003c9a440eb801e4cea073c00f131d038e007899e81b7003c5eb40d9801e2c42064c00f16b102c60078bf8815b003c5d740a9801e2bf2052c00f1551027e0078bb8813b003c5e3409b801e28f204cc00f14c1025e00789fc8127003c583408f801e2ad2045c00f1599021e007890c810b003c58f4081801e2d0a03dc00f151901d60078ae080e3003c5a7406d801e2582035c00f14f5018e0078a2080bf003c55f405b801e294a02bc00f141d013e0078a48809b21047ea92b320b5012e3d38144808f516c00b403b8a1e005a008c44f0345003e023851d0096003c39f9533217a223c7ea803b00060e6c00880170fa6550c36a84dd17ce00045e440118096003c39f9533217a226442d8047249a00ec008839b010a018c104820f249a174c0428439028e40b45d5404b801e1cfc0259533217a226442d8047249a00ec3af80110b12013400b808500c6083c10481470b56176429d81c90da6091c0ae8196809b46ac44c885b1122210c01d804b0ebe00442d78507024900ee01d800f07360134606818d29e253a458d404da8a60042025c00f0e7e54cc357804b0022236c8aa873f0335012e00780110736236c8d5888f1faa4adc00b803b00962da459088cd1819012e008839b11b64adc00b803b236216bca7792da808f012c02394e90076003c1cd8d21159d012e00794e90e4641444478fd50d3e00ec1cd804700221b2c1628ee109aa4e3c4ed8b6916420d34754804b0b563964073404b8e4641444478fd51d52011c001803b00220e6c096810d020a23d2023c03b0022003c733861728a611244808455008e169c096856d040e07ec7fa90bd002e22444218cb306f2065c0a581db20260152023c01103c60134023801128a6003c34f90bd112e1df4224820329d2013c0258ab2809f00ec007834d15b2063c5a6404d808e0044a29800f0d3e42f444b877d0e4600ec026834d031a094c49a86d51681010e0218016809b0044a2980950022) (q (ReplayFast.packedGroup 6 0x1bc481b80b310f616c47ea814705460362053c6d30daa05fa022c0a706b205f402280628227044c9268c988227000c6cc81a6816706341a78098814f015c03a80850f6a024a00dc04d014e006c0c5808901d653a407880b300e2063418880c88167030c1a783590225029e00d818b01120264a74815e80370224026801b00c6445402780990b5e4a1c42488b91d5253a402b404d82f247b200dc089222a03ac061801b00aa01c42d7834f1fe2013200dc01b069e011200dc0c310c205c4420814d003502260018ff5014e02cc04483c504a902260448399134d05ce0c684dd010105863a98dec827f02bc045818d010a04fc1ac82d105f6061c70f415f80ae016c686806282b705cc06f805f06a24712059c3790165055e484807e825b048434892ed015d044e397810301c622ba084c771015e1cbc2a88767116e1df4459886500062e3c3798005046e043a081c72f10c222bc3f4818281ef0c4402f40f383da1c0a061c6c901ee027c36480f7015a030c3ab85050b6203cc1d48521034a20bc37191c081e703cc3638531000903de36380051a6203ce06186c7000a1b2c089808f00064bb438180af08aa4a640f640c381e61b1c00289091a6201fc06140f38d96044c88a808a81d306fc0b640e183c61d8206ec5ab02c5030e364809c817316e4029408781de1292033c2d500cd01de0278351011d01ce0da952280d300bc17081f303e2312ca9140679896548c1a540658fea0adc410820319da2e6c0e8404d850e159c0a6804e808f137402a4045853a063200dc18d250e01c2004c01b28a601142d3800902b6000c1e6841719f10116001945329d2011c03480b90a0e160c00d8087058a011403280a9013a16bc16a804d0f9220b442986551d2a03a48d94045803653a402094530c2e004492680470d0a450c6f981030786019c4b380e102c2056c07688770442011466840658022044c00d94e900e621fc3e58087058a514c03480b9008e0b5417582030496093c03280770b0604fc26e819280ef2314353848f0aa601da039c087058a514c023924d00361bdc4a484d50daa02bc0d686a705aa4f241d180e101da21dc110840c80d3006c0a4800280cf00bc019862501b9006e033803d010e01a400d85a51b0603cc039817705aa0bac462887701da0b14711837513260672039c069003603cc0338109010e00143678073013e13740768699058a3e8a039c069003603cc2d6803d018601a400d80f3007a0b5417588c500e6052c9a984dd015103ce2d280f68187019c0848011000a021c2eb88590efa03cc19580c281e702a434c82528037019c008803d0746154c09c80f3118a52b409681e3003504b643b80ed074d03ce033803d074604e42a980950296057c43b80f301da1594729884302ee21548d981c9074d01a603385a71fea011c926800901da21dc0ab812d05aa000c0138c890aa601a41b68f7a8213004410980c280e70b541a594ad1ce20652033c06700220b5408481570672009472c861d22ae15cc26990e90d8a0d040394199876626420b8c58325dd037601a826901ba1b0c266852482130d2c2d08011061247b207bc0110037057c16a801b0695021ea29817109aa00440238109011e00f4035808b010e03dc00185a700d20e2400441718022022c02385af021202540478171014a169c004814b273a210c8e041718022011c0848095011e022c0b88005032716bc82a83af075206dc00141718022022c02385af0212023c04a83b320a90426023812d0022022c2c0803d00d603dc02f850b0491030e0af803b0be216940af939a817300440478047017202bc36a83ff10f63f5494985b901b502e6a2980b908aa011c02a803d012605c406d40b98c3a011c02a85af0d7a1b4c01e80930e5e1d9445a883b2776036a046c6d30daa11540bf404782be011a004c08d032e49343b0800901a24c7c0de8193008e05cc197837322a60de41a3827b0e2a1af436d84d3046a03b47188f311eae39dc6b681090536434a004c469098213240cb8373068e038438b93bd212617c4004408d837a49340e08196808f078c023808d0172030c06280c70332514c6544047a8a6078c02381eb033207ec2698b70837b099c1a583490e2a55aa023c1e3037a064c0e18c85006a02ec02341c38f5647b20e0c1d305b506f60f381e903f500468eb815b01120b542a28011232106de92d80ae8353086c7b7419982be078c00b4179918a0b5410880050d3205e4130861d251606f467586af005905d66f98437033d01fe0c5817500fe000a0bac00309da03040128d3128a6185c0cc81750c8a25748bb85fd05260dd41734199899607d20bac211004901fe01294531a6201fc8e7852500620084231407f982a0c12012d115000a54cc0ba9453004a02bc304872b0daa34548c58355036e53a403f4025890a0014a99876f004a07643b04025815e18240078199015e009406d41998a0e082a0bac0e32a66043400280af29d21cac0ba866900d505d600180af0c121dbc9e3887110d2219c43288b710fe0f6c05285f70de21d943ba808e81c71b54057406785aa07640ee815f03320d2c73882ea806f01ac04880a8801f00dc889800f0006019c24281c328a653a404980db0256013c3b7838307020afc071817d23da4634247909f04a20a14047911506a21b2c05681451836) (ReplayFast.packedGroup 6 0x42941c88d5103fe022c047805f014a06bc035401f80160cbc00d8f3b04d6007c8048c4880670034a29800b065e006c30b803d243e3cec00d90e90aa600ca01ec88b0f3100ce001897b18910036a29800b065e000c00d803d0aa600340f180331cce185c01f81c100865394780897b1b0602bc36f86d5042900cea29801b007a002c02280c3000a34b40198047069a1fcc42e8831009a036c0cc809e809b16c402a830f0139011e031808a806700340f194530aa6004c7bd84d9064e0704019400d807a514c009800c8067360c1d3400d81da154c61f8f7b064e510c006800b065e000c00d8047014e00cc292400d80160114061800d069a4392019c5531ef60c9ca218c3f00160cbc022801b018600cc48b826b1da605ac792800d04e64392023c617007e07dc292925b0066103a01fc61712023c04621403d8026514c00185a7249a00f4076801328a6002c197801b0aa63dec193914927de3d147c582c5027500f610681ed02b232241dd80d48027514c005832f008a000c06185ab10ee004c07981ed014e34b400694e9069a510c8724013801e21dc0f181270762451c2a98013038203540ac81968027006c16684d303d600fc8e786af0c3a1b14135801f00660b5c80483e70d69003e0679058801b006c045808f11e2017a005c00b001e44540238009001a02c40278098801b003416a80270006445430b92ed0e0603cc00980e30b5e21dc35c85531f79003600d82d5222a001403280af001a013405d820501ee00f2032c01b0cd21f1c031c5b100bd0136002869900360b5488a871f008a030c30e800d017600f407b835104e900f601e800905aa015c02d85b10aa60ba4095848f1ca5011e007911500161c7c02280030036030c03d812d031a0b1402380050cd202bc30e820504ea040400d807b0016003c88a818d058a011c0028205000604b4026800b001e44540c681ed014e23c4064404d808e001402280c30b5e3e8c26a804d08aa51f405381e4809b141c2d79287196a1c8442281432819011e00180c325da1c0c07980af08aa4a1c4238998801f002c022801b001e00240368047009a018ca298901031a05cc0c9804280c70024040804500c501360238009010201140268063800a04841d9810f10d620d481880c8809b011c001800928a6067c6f9817502e610ec76740478036000c004807b04060814a72800500ea0104a29819f1be605d478081730876415c057400f80161c7c02280030036003c031810100f6020417a86eb0396001405782031e01003e01e804d001e062c023805702c2016a023c01b001e011c283804501860d44660404d8e3e011400d80c3009a047402780ff02b5013e00d80c30c0a0c441a8808a809b011402b809b00b6026428285b10625011e02f816100d5002e00d80710012013c03b804d101a02b40a28047001e002a023c047000a006c0478045018601542a98c2300c901360018009003601dc023800501b644540798055024610fa023c01b011e0114061871d040a1a6420e860704e9011607594530129006ea74801b009a08440028699010e02b4049872f008a011c02a80f10186463c130835502d62fb2022c0450186514c075804f03162ca4038815101b5021e043808905a2013410880050d32080c13680c30e5e0d640c780e70766043c084901b10c621ac43686d90dae029c1a78fd50fc2208c3e7845520b653fc17e8483091606c426f86e9088a093c3c3952a81cf011400d80c3013e039c04d8b2901f2062c04e40e7a8a6343404e4089810e0134104820f00360224073808105aa00440758261020a475430e86c302d6052c04f9211011b07a40b38034811301341018211000a1a64087886b106a218c7ea80870e5e022418780c88113463c13083550335021e0268211000a1a641018045003602a41d9810f10c621ac4328fd5104621f404380750112021400781d70a0a0362044c86f08aa045a043c699020e0214437808d0cb90136022801b0186013448480050d32022404980a9076647b403a8107010a021c26e887d0de2029c22a93a101b1041e04980c3001e514c083834f00ad041e2c787f50fe621444188296811301140618089001e514c08391ed031605840648b2900b5041ea29804f008a030c8f680db00e2421c0c54089811201548f680f181b6343403840898036022404e801b23da0204686809e8113013448480050d32021c1d9801b000603c4176805d05d647b4388871501121b4c0418fa10cf61a0c0838425077a10ca078c0870fc6242400283b3012a006c0618529106620848f68089014e1154241886f02e62e340584089916621f406186f1054605ca043c909064a0012026c07f015e1cac071804d010a024c47880d8809b0254022801b04da030c1cb91ed010206343b8835b06ba0e5c348865d09ba095c1fb887f0a3240dc38381cd039e1f942da94ff08860d4a022c01b0e3e1be469680ad042224240ab94e5015e015404986d504ad006e00d8d311a59006e04480030036115402691151a6200140a6814709aa53a447381130406021c14486c30c3a02bc8508681008a088c07840878006006c22a8089009a05340a384d511ce044c10194e9014e34c400291150186021c25183a9008a1d9c459886502610536a749442828f006c22a80a7011234c488a804d01d6030ca74821724a6))) (q (ReplayFast.packedGroup 6 0x427c9308049059a10ec2bb8ed6801f00043b683550702003c0c8801303c5003e000876d06aa0dfc1c080fb0016004406981e1001e074c00a82e90e2e0b6406b4015801600440078017002700040058011001e1db400180cd29d22ccc1aa8df500260dfc15882950c260fd402c8015088e10ec220845f0032028c0d480e508ae206400d80b90446102a00dc38b1ee1005600080110eda0d541bf82b10556087493040138002000c066842f01950046000876d06aa0e040e9924d00060dfc07d80d500220fe412a82cc802300043b6835507020dfc07d82cd0002493400180cd04aa0ba4388857708764982006c653253a272a005c245000100260668000800b003c24d4001a9d2000c008924d0e7a004c004800100fe00748f6800b05aa09dc39e820909dd000600d80150406002c0018149000203f4008873d00260024075924d015e001400688c5003e02d40e280ed00422104011814b2b12017c0d9805a8047002c0018149000a0044057800101fa005410180211faa510c97c8de08043218c483401f80d200ec80b4015802a0baa00dc0110016000c0a480250006002c008873d002600240808149000203f4a2180050e3a00cc00f8035027d005600580030002052400980110e7a002416a82d7249a2a4c38b89110066040407e80eb2886001438e81c501da04a408d813e8013002c0a48001001231140888a9705ca054a009c00b002249340018149005e2eec93980292a661abc00985a505c606846c18e610059004e0058003000205245dd810d000a0044057860924e6080ca99863110d6216c357924d005e06ac01480eb002600cc20e80b3069e4d5c0644013891e463c130883719d600b2008c00b0006000430e801b226a004400982d5055247b4802826123aa09dc104808d00ce00c429240138022006c0058013000600742898014803b002c0008149000a1c74086803301d604dc00e80210056058c0a5816919fa008c1a794e710c221543f490af004d00ae01980eb0b56451c011834f29ce218442a88fd004f03649ab8084804704f4040810b031a13746ff4021801604dc076887702de053c09e810b1c0500760058137000206ec81293f71f1a058c0a780ed027a0204727818c802b0044005800302920b649398029002a3b241bc81190ec206d40b681da802b002c0088003003a152400a401da4e60b64018861d000600043af81db003a4884aad86c30db6149200ec11f070603a408c4015805e020c0058003029249cc014801d002600440199135000210f48a488a9027202f405580228023006c89a800b000600042d28011188a044454b801505c6455408a820905ca05548a4843b086a205c21183790106344c208401b8016000c0a480011776493409b801b0b4a00246228a97002a0b940a9870f07a64b0c2a49105102e108c33e86db0dba07040ce89931151006e005800302922eec09b80130002006c01b880d0042009c02b805b013204ac2d88d3a804f002c009924d006e008416a802700060004406801b02922eec01e81cd008200ec0b1818102ca07ac0f480d5005609a48c6803f06da0dcc6a4403f807a002c00980370042000c0a48bbb0036000440681cd007e01060768d4f1ad601cca56403f8016076c3b0403d8016000c0008149002600f400240378036002c0018149000203f40098005020200cc01b803d81160bd404e40378016000c0a480050e3a00d60e680eb001621844508fd50f6e216c0c49357029603240ae80d901ba3aa2019c15f0131006e00580030002037c009801b003e16c404c402b806a0f5c037805080430b5495380ba8037002c00180010292001400980fd003603ac00f809903aa026a00fc00b0006052400080fd003d006e00d8096803f002c001800101be03ac0a48005003602442ae831f0139006e00580030002037c01b812b0292001438e808b024a04a49ab81850095004e242800a801b002c465800321d606ac017818b04d2019a005d4e900160cbc00d800d02020114061801f000a0b4c050887d0fbe004c03580f5127231bc34c841d0da6094434d401380160cbc00d800d0202011400f8d2d002602bc06183590205007e00980af00160cbc001801b0d4e007c1ac80210da601046f99279228619f490f82b52442109c46b40218016007c1ac801b065e510c0068101008a030c15188af116a1c7c3f28b8d01b5007e00d800b065e003408080c300ae024c30280d880271b54005804500361a441cb806b01260d3438f86fa801b514c009800d0aa653a400f8021016e00ca010c01b001a031406780d329d2007c01e81fd05d61c5401082ed003a04e4a29855300160cbc01f90a5297200ac1bc81a30a4a038201fc3d91b4d00f600680bf29d2007ca29855300264024019803d0e2a52e4624403da9d2007c17540338016006c02082ad05760ae4766839301ea090c1ac8f36803f003406780bf28a6002c197801b0aa6438409c8da70392372c1bc836b1b9e3fd409d817d06b202a41a6871f0abe0212006d4530036003406080d1006634b42a9801f0cde438409a8da7039200f4a748553003643a4005832f008a030c5348efb02760d641a680d92626021201ed4e91c7d007ea29801b0aa6003487480d10182031ca72801f007a312446a8232807b0034060801b21d200cca29855300160cbca72801f000a) (q (ReplayFast.packedGroup 5 0xcb4a7482ed0002184c000800d1c7e001c00280030022002c004805320de1db45c088c52166071c1b381b9070a2ea413680cb051610ec220842f15de004c00a800f0256038471681330baa297a009ce3102823382002c001002e004c008805300060014005876d019a0e042a581c9012a1f7200bc00100260044029800500162c743b68b33151d004e0008003001a001435481f9002e001a008c00300020334008800d0c9208cc00580131946006c00c8f89088e018400e88c5038d0076000800d0c9208cc7c4800712b2194c7158141047a31940bd401b800e001400c930e802700440068649000a004c36f80d109a6134409c933d1ead004e006864900350046006864904660044004801300371b7c4628a688027192400286df0a6612ac26684d11ea63d447a78039071e10ec1038f4d025e201a008cca3001a19241198007000a002c008800900363d6c71a82f900263e2200dc0070c9a194c00d8f891c56004e22380610282004a00dc00500160be42178f588023003432482330022002400cc007000a10bc218801900363d6c3268f588037001c00d864d07d23a5a00dc01b1f09006600c864d00370904672401983920cca008c00d0c9208cc003800500163e2496480110012111c2208061002617547b386531ef1004e002930f00263a3c1b7929c8027194c74c836f00f100360008013055e0e143cf80cd0006554400382bd00f24ad4217800d0002002c00280132aa2184c00180cd0a960abc1c281c90eda0af43cf92b50882025459980530fba386c58e40179eb2086411d823f123a3b148808f288027000400280cf0272389c3b683810f3e3682008c0530ee22c2a007c0010c26088c05c40058002002c1aa876d0c260e041bf81c901f653a400784552a06001400880130816005c15883f52592006200bc0010016184c3b6835507020724a74800f08aa0dfc07d80050022004c00c840b2a06005c1fa401980a609bc58e4017a592133436f40138002002c3b6835507020dfc07d800f000a0044a748b330c260c8c6b682c301710046000876d01c200043b6835506fe0e0407d800b20f20b34176800100161db41aa838106fe01748779553062e003c910909f238603bc17482d91b460004005876d06aa0e04812837f0c263ff407d84fd04da003ca8194e916660c8c1fa801306aa3c64a4087630021005602985b11639004e6b68f1f259201f2008c9591eda3c1c6b7400f80021db41aa837f0702002c00781bb2aa600446a581ee802300043b6800f000603342a5800b002208043b040118002000c066876d06aa0e04005800f20f2184c926837f01f60ba4176871105b2) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37406 : (runProg 6 (evenMask 217) (s37406,get4 s37406 0) p37406).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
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
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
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
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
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
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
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
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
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
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h44 h56 h63 h64 h74 h76 h84 h90 h94 h96 h107 h117 h118 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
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
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37406 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,Z4954,Z859,Z859⟩,⟨Z1814,Z5817,Z1814,Z1814⟩,⟨Z2504,(R Z7198 u44 44),Z2504,Z2504⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3829,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1101,Z5225,Z1101,Z1101⟩,⟨Z1942,Z6756,Z1942,Z1942⟩,⟨Z2664,Z7409,Z2664,Z2664⟩⟩,⟨⟨Z386,Z4226,Z386,Z386⟩,⟨(R Z1366 u28 28),Z5466,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2082 u120 120),(R Z6874 u44 44),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2940 57),Z7613,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z665,Z4524,Z665,Z665⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5665,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u62 Z2351 62),(R Z7040 u74 74),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3339,(R Z7766 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3675,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z924 20),Z4977,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1845,(R Z6061 u28 28),Z1845,Z1845⟩,⟨(R u121 Z2548 121),(R Z7244 u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z290,Z3873,Z290,Z290⟩,⟨(R u7 Z1143 7),Z5260,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1971 u118 118),(R Z6789 u44 44),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z7479 u44 44),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨Z493,Z4331,Z493,Z493⟩,⟨Z1390,Z5494,Z1390,Z1390⟩,⟨(R Z2157 u44 44),(R Z6894 u74 74),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3018,(R Z7650 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z707 7),(R Z4590 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),Z5696,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2390 126),(R Z7075 u74 74),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3428,(R Z7823 u44 44),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z980 20),Z5013,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1861,Z6705,Z1861,Z1861⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7268 u44 44),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z322 71),(R Z3939 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u20 Z1183 20),Z5285,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u71 Z2007 71),Z6815,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7519,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u12 Z551 12),Z4363,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1487,Z5537,Z1487,Z1487⟩,⟨(R Z2210 u44 44),Z6919,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7723 u44 44),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),Z4642,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1740,Z5730,Z1740,Z1740⟩,⟨Z2423,(R (R Z7124 u44 44) u74 74),Z2423,Z2423⟩,⟨Z3500,Z7852,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3767,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1058 117),Z5040,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1900 117),(R Z6737 u74 74),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2645,Z7296,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z339 7),Z4100,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),Z5429,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u56 Z2047 56),(R Z6845 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2879 56),Z7581,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z637,Z4416,Z637,Z637⟩,⟨(R u96 Z1580 96),Z5564,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2310,Z6984,Z2310,Z2310⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R Z7743 u28 28),(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R Z806 u76 76),Z4688,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1760,Z5768,Z1760,Z1760⟩,⟨Z2482,(R Z7165 u74 74),Z2482,Z2482⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3645,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u90 Z895 90),Z4959,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1818,Z5826,Z1818,Z1818⟩,⟨(R u57 Z2509 57),Z7210,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3833,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,Z5229,Z1108,Z1108⟩,⟨Z1948,Z6761,Z1948,Z1948⟩,⟨Z2668,(R Z7434 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z398 1),Z4246,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1372,(R Z5473 u107 107),Z1372,Z1372⟩,⟨(R u57 Z2091 57),(R Z6880 u44 44),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2947 57),(R Z7619 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z676,Z4535,Z676,Z676⟩,⟨(R u1 Z1663 1),(R Z5672 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2360 62),(R (R Z7049 u44 44) u74 74),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3375,(R Z7787 u44 44),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,Z4995,Z958,Z958⟩,⟨Z1849,Z6281,Z1849,Z1849⟩,⟨Z2566,(R Z7249 u28 28),Z2566,Z2566⟩⟩,⟨⟨Z294,Z3877,Z294,Z294⟩,⟨(R u7 Z1149 7),Z5266,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1976 u118 118),Z6795,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2700,Z7490,Z2700,Z2700⟩⟩,⟨⟨(R u12 Z500 12),Z4338,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u90 Z1424 90),Z5522,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2162 u44 44),(R Z6898 u74 74),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u57 Z3022 57),(R Z7688 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4601 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,Z5710,Z1712,Z1712⟩,⟨Z2396,(R Z7079 u74 74),Z2396,Z2396⟩,⟨Z3441,Z7831,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z989 20),Z5019,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1865,Z6718,Z1865,Z1865⟩,⟨Z2613,Z7276,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z327 71),Z4064,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u96 Z1210 96),Z5292,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u71 Z2016 71),Z6830,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7528 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z4382,(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5544,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2280,(R Z6936 u28 28),Z2280,Z2280⟩,⟨Z3107,(R Z7729 u44 44),Z3107,Z3107⟩⟩,⟨⟨Z758,Z4651,Z758,Z758⟩,⟨Z1746,Z5738,Z1746,Z1746⟩,⟨(R Z2449 u107 107),(R (R Z7132 u28 28) u74 74),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3508⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3780,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u117 Z1067 117),Z5208,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1909 117),(R Z6741 u74 74),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2649,Z7311,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z343 7),Z4115,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5446,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2057,(R Z6852 u44 44),Z2057,Z2057⟩,⟨(R u56 Z2888 56),(R Z7588 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z646,Z4476,Z646,Z646⟩,⟨(R u96 Z1637 96),Z5572,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2320 u61 61),(R Z6996 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7750 u28 28) u44 44),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z823 1),Z4922,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1764,Z5777,Z1764,Z1764⟩,⟨Z2488,Z7174,Z2488,Z2488⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3656,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 Z908 90),Z4967,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1824,Z5845,Z1824,Z1824⟩,⟨(R u57 Z2522 57),Z7222,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z267,Z3859,Z267,Z267⟩,⟨(R (R Z1127 u94 94) u118 118),Z5248,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1952,Z6770,Z1952,Z1952⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z7448 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R u65 Z427 65),Z4316,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1377,(R Z5479 u107 107),Z1377,Z1377⟩,⟨(R u121 Z2117 121),(R Z6886 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2957 121),(R Z7628 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z682,(R Z4554 u107 107),Z682,Z682⟩,⟨(R u1 Z1674 1),Z5680,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2367 62),(R Z7056 u74 74),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3382,(R Z7799 u44 44),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z967 u84 84),Z5002,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1853,Z6441,Z1853,Z1853⟩,⟨Z2582,(R Z7254 u28 28),Z2582,Z2582⟩⟩,⟨⟨Z298,Z3881,Z298,Z298⟩,⟨(R u71 Z1165 71),Z5271,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1986 7),Z6803,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7497 u44 44),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z531,Z4343,Z531,Z531⟩,⟨Z1450,Z5526,Z1450,Z1450⟩,⟨(R Z2183 u122 122),Z6902,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3032 57),(R Z7694 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4614 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1726,(R Z5717 u107 107),Z1726,Z1726⟩,⟨(R u63 Z2407 63),(R Z7088 u74 74),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3449,Z7842,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3756,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1023,(R Z5024 u107 107),Z1023,Z1023⟩,⟨Z1869,Z6726,Z1869,Z1869⟩,⟨Z2629,Z7285,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z331 71),Z4077,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),Z5301,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2022 71),Z6836,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2792 62),Z7559,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z621,Z4394,Z621,Z621⟩,⟨(R u62 Z1520 62),(R Z5551 u107 107),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6955 u44 44),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R Z3119 u122 122),(R Z7735 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z782 u32 32),Z4666,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1752,(R Z5754 u107 107),Z1752,Z1752⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7145 u74 74),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3519⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3786,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1079,(R Z5213 u107 107),Z1079,Z1079⟩,⟨Z1924,(R Z6745 u74 74),Z1924,Z1924⟩,⟨Z2656,Z7350,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z363 71),Z4205,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1352,Z5452,Z1352,Z1352⟩,⟨Z2069,Z6858,Z2069,Z2069⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7592 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z651,Z4490,Z651,Z651⟩,⟨(R u96 Z1641 96),(R Z5654 u107 107),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2332,Z7017,Z2332,Z2332⟩,⟨Z3317,(R Z7756 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z843 65),Z4927,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,(R Z5791 u107 107),Z1787,Z1787⟩,⟨Z2495,Z7180,Z2495,Z2495⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,Z4971,Z917,Z917⟩,⟨Z1831,Z6017,Z1831,Z1831⟩,⟨(R u121 Z2541 121),Z7235,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z286,Z3863,Z286,Z286⟩,⟨(R u7 Z1135 7),Z5253,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1959,(R Z6783 u28 28),Z1959,Z1959⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z7452 u28 28),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R Z436 u74 74),Z4324,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1386,Z5486,Z1386,Z1386⟩,⟨(R Z2131 u107 107),(R Z6890 u74 74),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7639 u44 44),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z702 u94 94),Z4571,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1694 65),Z5687,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2382 126),(R Z7070 u74 74),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3388,(R Z7813 u44 44),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z973 20),Z5006,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1857,Z6661,Z1857,Z1857⟩,⟨Z2590,(R Z7261 u44 44),Z2590,Z2590⟩⟩,⟨⟨(R u71 Z318 71),Z3885,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R Z5278 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1993 7),Z6809,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2761 117),Z7510,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4348,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1472 u61 61),(R Z5533 u107 107),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2188 u74 74) u122 122),Z6912,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u121 Z3048 121),Z7703,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z739 71),Z4625,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1732,(R Z5723 u107 107),Z1732,Z1732⟩,⟨(R u63 Z2413 63),(R Z7102 u74 74),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3458,Z7846,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3761,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1049 u53 53),Z5031,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1894 u53 53),(R Z6732 u74 74),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2640,Z7290,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z335 7),Z4083,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5421,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2041,(R Z6841 u28 28),Z2041,Z2041⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7564,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z629,Z4403,Z629,Z629⟩,⟨(R u63 Z1566 63),(R Z5557 u107 107),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2294 u76 76),Z6966,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u62 Z3192 62),(R Z7739 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u96 Z798 96),Z4675,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1756,Z5761,Z1756,Z1756⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R Z7154 u44 44) u74 74),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3528⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3823,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1090,Z5217,Z1090,Z1090⟩,⟨Z1931,Z6750,Z1931,Z1931⟩,⟨Z2660,Z7367,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z367 71),Z4213,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1362 u28 28),Z5458,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2078,(R Z6865 u44 44),Z2078,Z2078⟩,⟨(R u57 Z2935 57),(R Z7596 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z655,Z4506,Z655,Z655⟩,⟨(R u96 Z1651 96),Z5658,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2345 u125 125),(R Z7032 u44 44),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3328,(R Z7762 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z851 65),Z4931,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1792,(R Z5800 u107 107),Z1792,Z1792⟩,⟨Z2500,(R Z7192 u28 28),Z2500,Z2500⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,Z4955,Z864,Z864⟩,⟨(R Z1815 u107 107),Z5818,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2505,Z7199,Z2505,Z2505⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3830,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1102,(R Z5226 u107 107),Z1102,Z1102⟩,⟨Z1945,Z6757,Z1945,Z1945⟩,⟨Z2665,Z7412,Z2665,Z2665⟩⟩,⟨⟨Z387,Z4227,Z387,Z387⟩,⟨Z1367,Z5467,Z1367,Z1367⟩,⟨Z2083,Z6876,Z2083,Z2083⟩,⟨(R u57 Z2941 57),(R Z7614 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z666,Z4526,Z666,Z666⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5666,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u62 Z2354 62),(R Z7042 u74 74),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3341,(R Z7767 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3677,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z926 20),Z4991,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1846,(R Z6085 u44 44),Z1846,Z1846⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7245,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z291,Z3874,Z291,Z291⟩,⟨(R u7 Z1145 7),Z5261,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1973 u118 118),Z6790,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u20 Z2686 20),(R Z7483 u44 44),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u12 Z496 12),Z4332,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1391,Z5497,Z1391,Z1391⟩,⟨(R Z2159 u44 44),(R Z6895 u74 74),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7676,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4594 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),Z5700,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2391 126),(R Z7076 u74 74),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3430,Z7825,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z982 20),Z5014,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1862,(R Z6713 u74 74),Z1862,Z1862⟩,⟨(R Z2610 u122 122),Z7270,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 Z324 71),Z3947,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5286,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u71 Z2010 71),Z6816,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7520,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u12 Z557 12),Z4364,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1490,Z5540,Z1490,Z1490⟩,⟨(R Z2212 u44 44),Z6920,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7724,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z748 71),Z4643,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1741,Z5732,Z1741,Z1741⟩,⟨Z2429,(R Z7126 u74 74),Z2429,Z2429⟩,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3775,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1060,Z5042,Z1060,Z1060⟩,⟨Z1902,(R (R Z6738 u28 28) u74 74),Z1902,Z1902⟩,⟨Z2646,Z7298,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z340 7),Z4102,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),Z5443,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u56 Z2049 56),(R Z6846 u28 28),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u56 Z2881 56),(R Z7584 u44 44),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z638,Z4470,Z638,Z638⟩,⟨(R u96 Z1581 96),Z5566,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2316 u61 61),Z6987,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u63 Z3231 63),(R Z7745 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z811,Z4702,Z811,Z811⟩,⟨Z1761,Z5769,Z1761,Z1761⟩,⟨Z2484,(R (R Z7167 u44 44) u74 74),Z2484,Z2484⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z897,Z4960,Z897,Z897⟩,⟨Z1819,Z5830,Z1819,Z1819⟩,⟨(R u57 Z2515 57),Z7216,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3835,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,Z5230,Z1114,Z1114⟩,⟨Z1949,Z6762,Z1949,Z1949⟩,⟨(R u20 Z2670 20),Z7442,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u1 Z401 1),Z4247,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1373,(R Z5474 u107 107),Z1373,Z1373⟩,⟨(R u57 Z2095 57),Z6881,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7623 u44 44),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z677,Z4546,Z677,Z677⟩,⟨(R u1 Z1666 1),(R Z5673 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2362 62),(R Z7050 u74 74),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3376,(R Z7791 u44 44),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z961,Z4996,Z961,Z961⟩,⟨Z1850,Z6305,Z1850,Z1850⟩,⟨Z2570,(R Z7250 u28 28),Z2570,Z2570⟩⟩,⟨⟨Z295,Z3878,Z295,Z295⟩,⟨(R u71 Z1158 71),(R Z5268 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1977,(R Z6796 u28 28),Z1977,Z1977⟩,⟨Z2706,(R Z7491 u28 28),Z2706,Z2706⟩⟩,⟨⟨(R u12 Z503 12),Z4339,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u96 Z1427 96),(R Z5523 u107 107),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2163,(R Z6899 u74 74),Z2163,Z2163⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7690 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4602 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1717,Z5711,Z1717,Z1717⟩,⟨Z2401,(R Z7080 u74 74),Z2401,Z2401⟩,⟨Z3443,Z7832,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3741,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5021 u107 107),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1866,Z6720,Z1866,Z1866⟩,⟨Z2619,Z7278,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z328 71),Z4066,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u96 Z1222 96),Z5293,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u71 Z2018 71),Z6832,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7529 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z599,Z4383,Z599,Z599⟩,⟨(R (R Z1498 u94 94) u125 125),Z5545,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2282,Z6937,Z2282,Z2282⟩,⟨Z3116,Z7730,Z3116,Z3116⟩⟩,⟨⟨(R u12 Z765 12),Z4654,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1749,Z5741,Z1749,Z1749⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R (R Z7133 u28 28) u44 44) u74 74),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3510⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3782,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1070,Z5210,Z1070,Z1070⟩,⟨(R u117 Z1911 117),(R Z6742 u74 74),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2651,(R Z7322 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z344 7),Z4116,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5447,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2058,Z6854,Z2058,Z2058⟩,⟨(R u56 Z2890 56),(R Z7589 u28 28),(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨Z647,(R Z4478 u107 107),Z647,Z647⟩,⟨(R u96 Z1638 96),Z5575,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2321 u61 61),(R Z6998 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3302 126),(R Z7751 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z825 1),Z4923,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,Z5781,Z1765,Z1765⟩,⟨Z2489,Z7177,Z2489,Z2489⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3661,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,Z4968,Z909,Z909⟩,⟨Z1825,Z5855,Z1825,Z1825⟩,⟨(R Z2530 u53 53),(R Z7223 u44 44),(R Z2530 u53 53),(R Z2530 u53 53)⟩⟩,⟨⟨Z268,Z3860,Z268,Z268⟩,⟨(R (R Z1128 u94 94) u118 118),Z5250,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1954,Z6779,Z1954,Z1954⟩,⟨(R u20 Z2675 20),(R (R Z7449 u28 28) u44 44),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u65 Z428 65),Z4321,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1379,Z5481,Z1379,Z1379⟩,⟨(R u121 Z2119 121),(R Z6887 u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2961 121),(R Z7629 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z693,Z4558,Z693,Z693⟩,⟨(R u1 Z1675 1),Z5681,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 Z2368 62),(R Z7059 u74 74),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3384,Z7801,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3712,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z968 u84 84),(R Z5003 u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1854,Z6521,Z1854,Z1854⟩,⟨Z2584,(R Z7255 u28 28),Z2584,Z2584⟩⟩,⟨⟨(R u7 Z304 7),Z3882,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),Z5272,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1987 7),Z6804,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7498,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R Z540 u76 76),Z4344,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1461,Z5527,Z1461,Z1461⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z6907 u28 28),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u57 Z3033 57),(R Z7695 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4615 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,(R Z5718 u107 107),Z1729,Z1729⟩,⟨Z2408,(R Z7096 u74 74),Z2408,Z2408⟩,⟨Z3452,(R Z7843 u44 44),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z88,Z88⟩,⟨Z1028,(R Z5027 u107 107),Z1028,Z1028⟩,⟨Z1870,(R Z6727 u44 44),Z1870,Z1870⟩,⟨Z2632,(R Z7287 u44 44),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z332 71),Z4078,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5305,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u71 Z2023 71),Z6837,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2825,(R Z7561 u44 44),Z2825,Z2825⟩⟩,⟨⟨Z625,Z4395,Z625,Z625⟩,⟨(R (R Z1521 u26 26) u32 32),(R Z5552 u107 107),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6957,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R Z3120 u122 122),(R Z7736 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u96 Z787 96),Z4667,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1753,(R Z5755 u107 107),Z1753,Z1753⟩,⟨Z2454,(R (R Z7148 u44 44) u74 74),Z2454,Z2454⟩,Z3521⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3787,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1081,Z5214,Z1081,Z1081⟩,⟨Z1925,(R Z6746 u74 74),Z1925,Z1925⟩,⟨Z2657,(R Z7354 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z364 71),Z4206,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1355,Z5454,Z1355,Z1355⟩,⟨Z2071,(R Z6859 u44 44),Z2071,Z2071⟩,⟨(R (R u56 Z2900 56) u64 64),(R (R Z7593 u28 28) u44 44),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z652,Z4492,Z652,Z652⟩,⟨(R u96 Z1642 96),Z5655,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2336,(R Z7027 u44 44),Z2336,Z2336⟩,⟨Z3319,(R (R Z7759 u28 28) u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z845 65),(R Z4928 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,(R Z5794 u107 107),Z1788,Z1788⟩,⟨Z2497,Z7183,Z2497,Z2497⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3671,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z919 20),Z4972,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1834,Z6033,Z1834,Z1834⟩,⟨(R u121 Z2542 121),(R Z7238 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z287,Z3864,Z287,Z287⟩,⟨(R u7 Z1137 7),Z5256,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1961,Z6785,Z1961,Z1961⟩,⟨(R u20 Z2681 20),Z7458,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u12 Z444 12),Z4326,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1387,Z5488,Z1387,Z1387⟩,⟨Z2136,(R (R Z6891 u28 28) u74 74),Z2136,Z2136⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7641,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4582,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R u65 Z1695 65),Z5688,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2384 126),(R Z7071 u74 74),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3390,Z7818,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z974 20),Z5007,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1858,Z6677,Z1858,Z1858⟩,⟨Z2596,Z7262,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z319 71),Z3886,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R Z5279 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1995 7),Z6811,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2764 117),(R Z7512 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R Z545 u107 107),Z4350,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1473 u61 61),Z5534,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2204,Z6914,Z2204,Z2204⟩,⟨(R u121 Z3059 121),(R Z7714 u44 44),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z740 71),Z4627,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1734,Z5725,Z1734,Z1734⟩,⟨(R u63 Z2415 63),(R (R Z7103 u44 44) u74 74),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3469,(R Z7849 u44 44),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3762,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1053 117),Z5034,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1895 u53 53),(R Z6733 u74 74),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2642,Z7292,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z336 7),(R Z4086 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1274 121),Z5423,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u56 Z2042 56),(R Z6842 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u117 Z2863 117),(R Z7568 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z631,Z4413,Z631,Z631⟩,⟨(R u63 Z1571 63),Z5559,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2295,Z6969,Z2295,Z2295⟩,⟨(R u62 Z3193 62),(R Z7740 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z799,Z4676,Z799,Z799⟩,⟨Z1757,Z5762,Z1757,Z1757⟩,⟨(R Z2478 u64 64),(R Z7156 u74 74),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3531⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3826,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1098,Z5220,Z1098,Z1098⟩,⟨Z1935,Z6751,Z1935,Z1935⟩,⟨Z2661,Z7398,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z368 71),Z4215,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1363 u28 28),Z5459,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2079 u120 120),Z6867,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2936 57),(R Z7601 u44 44),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z657,Z4514,Z657,Z657⟩,⟨(R u96 Z1652 96),Z5661,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2346 u125 125),(R Z7037 u74 74),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3333,(R (R Z7763 u28 28) u44 44),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z853 65),Z4932,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1794,(R Z5802 u107 107),Z1794,Z1794⟩,⟨Z2501,Z7194,Z2501,Z2501⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z877 20),Z4956,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1816 u107 107),Z5821,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2506,Z7200,Z2506,Z2506⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3831,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,Z5227,Z1103,Z1103⟩,⟨Z1946,Z6759,Z1946,Z1946⟩,⟨Z2666,(R Z7413 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z389 1),Z4231,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1369,Z5468,Z1369,Z1369⟩,⟨(R u57 Z2086 57),(R Z6878 u44 44),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2945 57),Z7615,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z669,Z4528,Z669,Z669⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5667,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R u62 Z2356 62),(R (R Z7043 u28 28) u74 74),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3372,(R Z7768 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3689,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,Z4992,Z943,Z943⟩,⟨Z1847,(R Z6149 u74 74),Z1847,Z1847⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7246,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z292,Z3875,Z292,Z292⟩,⟨(R u7 Z1146 7),Z5262,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1974 u118 118),Z6791,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2694,(R Z7484 u44 44),Z2694,Z2694⟩⟩,⟨⟨(R u12 Z497 12),(R Z4334 u107 107),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1392,Z5501,Z1392,Z1392⟩,⟨(R Z2160 u44 44),(R Z6896 u74 74),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u57 Z3020 57),(R Z7682 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4596 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),(R Z5708 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2393 126),(R Z7077 u74 74),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3437,(R Z7828 u44 44),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3737,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z983 20),Z5015,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1863,Z6714,Z1863,Z1863⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7274 u44 44),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z325 71),Z3955,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5287,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u71 Z2012 71),(R Z6825 u44 44),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7522 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),Z4376,(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5542 u107 107),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2213 u44 44),Z6923,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7727 u44 44),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),Z4644,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1743,Z5733,Z1743,Z1743⟩,⟨Z2431,(R (R Z7128 u28 28) u74 74),Z2431,Z2431⟩,Z3503⟩⟩,⟨⟨⟨Z141,Z3776,Z141,Z141⟩,⟨(R u117 Z1062 117),Z5045,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1903 117),(R Z6739 u74 74),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2647,Z7304,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z341 7),Z4103,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 Z1316 90),Z5444,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u56 Z2050 56),(R Z6847 u28 28),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u56 Z2884 56),Z7585,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z641,Z4471,Z641,Z641⟩,⟨(R u96 Z1582 96),Z5567,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2318 u61 61),(R Z6988 u44 44),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7747 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4703,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1762,Z5772,Z1762,Z1762⟩,⟨Z2485,(R (R Z7168 u44 44) u74 74),Z2485,Z2485⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u90 Z899 90),Z4961,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1821,Z5838,Z1821,Z1821⟩,⟨(R u57 Z2516 57),(R Z7217 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3854,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5233,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1950,Z6765,Z1950,Z1950⟩,⟨(R u56 Z2671 56),(R Z7445 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u1 Z402 1),Z4248,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1375,(R Z5475 u107 107),Z1375,Z1375⟩,⟨(R u57 Z2099 57),(R Z6884 u74 74),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2955 121),Z7625,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z678,Z4547,Z678,Z678⟩,⟨(R u1 Z1668 1),(R Z5674 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u62 Z2364 62),(R Z7051 u74 74),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3378,(R Z7792 u44 44),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),Z4997,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1851,Z6329,Z1851,Z1851⟩,⟨Z2576,(R Z7252 u28 28),Z2576,Z2576⟩⟩,⟨⟨Z296,Z3879,Z296,Z296⟩,⟨(R u71 Z1161 71),Z5269,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1981 7),Z6801,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2713 u120 120),Z7494,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z509,Z4340,Z509,Z509⟩,⟨(R u96 (R u90 Z1433 90) 96),Z5524,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2164,(R Z6900 u74 74),Z2164,Z2164⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7692 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4603 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1720,Z5712,Z1720,Z1720⟩,⟨Z2402,(R Z7082 u74 74),Z2402,Z2402⟩,⟨Z3446,Z7834,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3752,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z5022 u107 107),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1867,Z6723,Z1867,Z1867⟩,⟨Z2620,(R Z7283 u44 44),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z329 71),Z4068,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5296,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u71 Z2019 71),Z6834,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2789 62),(R Z7535 u44 44),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z609,(R Z4386 u107 107),Z609,Z609⟩,⟨(R u62 Z1509 62),Z5546,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2285,Z6940,Z2285,Z2285⟩,⟨Z3117,(R Z7733 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u12 Z771 12),Z4655,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1750,Z5745,Z1750,Z1750⟩,⟨(R Z2451 u127 127),(R (R Z7134 u28 28) u74 74),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3512⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3783,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1076,Z5211,Z1076,Z1076⟩,⟨(R u117 Z1914 117),(R Z6743 u74 74),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2652,Z7330,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z361 71),Z4194,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5448,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2061,Z6856,Z2061,Z2061⟩,⟨(R u56 Z2894 56),(R Z7590 u28 28),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z649,Z4483,Z649,Z649⟩,⟨(R u96 Z1639 96),Z5579,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2325,(R Z6999 u28 28),Z2325,Z2325⟩,⟨(R u126 (R u96 Z3303 96) 126),(R Z7753 u28 28),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R u1 Z827 1),Z4925,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1773,(R Z5789 u107 107),Z1773,Z1773⟩,⟨Z2491,(R Z7178 u28 28),Z2491,Z2491⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3663,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u90 Z910 90),Z4969,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1828,(R Z5957 u74 74),Z1828,Z1828⟩,⟨(R u121 Z2535 121),Z7224,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z269,Z3861,Z269,Z269⟩,⟨Z1129,Z5251,Z1129,Z1129⟩,⟨Z1955,Z6780,Z1955,Z1955⟩,⟨(R u56 Z2677 56),(R Z7450 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u65 Z430 65),Z4322,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,Z5482,Z1384,Z1384⟩,⟨(R u121 Z2126 121),(R Z6888 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2962 121),Z7630,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4568,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u65 Z1689 65),Z5682,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2377 126),(R Z7068 u74 74),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3385,(R Z7808 u44 44),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,Z5004,Z969,Z969⟩,⟨Z1855,(R Z6557 u28 28),Z1855,Z1855⟩,⟨Z2585,(R Z7256 u28 28),Z2585,Z2585⟩⟩,⟨⟨(R u7 Z316 7),Z3883,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),Z5275,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1990 7),Z6807,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7499,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4346,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1469 u61 61),Z5530,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2186 u74 74) u122 122),Z6909,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u57 Z3034 57),(R Z7696 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4616 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1730,(R Z5719 u107 107),Z1730,Z1730⟩,⟨(R u63 Z2409 63),(R (R Z7097 u28 28) u74 74),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3454,(R Z7844 u44 44),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3759,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,Z5029,Z1044,Z1044⟩,⟨Z1871,Z6729,Z1871,Z1871⟩,⟨Z2633,(R Z7288 u44 44),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z333 71),Z4079,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5419,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2030,(R Z6839 u28 28),Z2030,Z2030⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7562 u44 44),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z626,Z4397,Z626,Z626⟩,⟨Z1553,(R Z5553 u107 107),Z1553,Z1553⟩,⟨(R (R Z2292 u76 76) u107 107),Z6960,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R Z3121 u122 122),(R (R Z7737 u28 28) u44 44),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z788,Z4668,Z788,Z788⟩,⟨Z1754,(R Z5756 u107 107),Z1754,Z1754⟩,⟨Z2463,(R Z7150 u74 74),Z2463,Z2463⟩,Z3524⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3789,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1082,Z5215,Z1082,Z1082⟩,⟨Z1928,(R Z6747 u74 74),Z1928,Z1928⟩,⟨Z2658,(R Z7357 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z365 71),Z4207,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1358,Z5456,Z1358,Z1358⟩,⟨Z2074,Z6861,Z2074,Z2074⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7594 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z653,Z4494,Z653,Z653⟩,⟨(R u96 Z1649 96),Z5656,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2342 u125 125),Z7029,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3321,(R Z7760 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z847 65),Z4929,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1790,(R Z5796 u107 107),Z1790,Z1790⟩,⟨Z2498,Z7185,Z2498,Z2498⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z921 20),Z4973,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1837,Z6041,Z1837,Z1837⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7240,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z288,Z3866,Z288,Z288⟩,⟨(R u7 Z1139 7),Z5258,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1965,Z6786,Z1965,Z1965⟩,⟨(R u56 Z2683 56),(R Z7470 u44 44),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u12 Z453 12),Z4328,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1388,Z5489,Z1388,Z1388⟩,⟨Z2145,(R Z6892 u74 74),Z2145,Z2145⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7647 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4583,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R u65 Z1698 65),Z5691,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2386 126),(R (R Z7072 u28 28) u74 74),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3425,Z7820,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3721,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z976 20),Z5010,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1859,Z6685,Z1859,Z1859⟩,⟨Z2602,Z7266,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z320 71),Z3915,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R Z5280 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1996 7),Z6813,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7515,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u12 Z547 12),Z4351,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1484,Z5535,Z1484,Z1484⟩,⟨Z2207,Z6915,Z2207,Z2207⟩,⟨(R (R Z3069 u107 107) u127 127),Z7716,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z742 71),Z4628,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1735,Z5726,Z1735,Z1735⟩,⟨(R u63 Z2418 63),(R Z7105 u74 74),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3473,(R Z7850 u44 44),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3763,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1054,Z5036,Z1054,Z1054⟩,⟨(R Z1897 u53 53),(R Z6734 u74 74),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2643,Z7294,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z337 7),Z4094,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),Z5424,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u56 Z2044 56),(R Z6843 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u117 Z2864 117),(R Z7578 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z632,Z4414,Z632,Z632⟩,⟨(R u63 Z1572 63),Z5560,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2299,(R Z6978 u44 44),Z2299,Z2299⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7741 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u96 Z800 96),Z4686,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1758,Z5763,Z1758,Z1758⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z7158 u74 74),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3533⟩⟩,⟨⟨⟨Z194,Z3827,Z194,Z194⟩,⟨Z1099,Z5223,Z1099,Z1099⟩,⟨Z1937,Z6753,Z1937,Z1937⟩,⟨Z2662,Z7400,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z369 71),(R Z4218 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1364 u28 28),Z5462,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2080 u120 120),Z6869,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2937 57),Z7603,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z663,Z4515,Z663,Z663⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5663 u107 107),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R Z2347 u125 125),(R Z7038 u74 74),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3335,(R (R Z7764 u28 28) u44 44),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z854 65),Z4935,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1797,(R Z5805 u107 107),Z1797,Z1797⟩,⟨Z2502,Z7195,Z2502,Z2502⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3644,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z880 20),Z4958,(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R Z1817 u107 107),Z5823,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2507,(R Z7205 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3832,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,Z5228,Z1105,Z1105⟩,⟨Z1947,(R Z6760 u44 44),Z1947,Z1947⟩,⟨(R u56 Z2667 56),Z7421,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u1 Z392 1),Z4235,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1370,Z5471,Z1370,Z1370⟩,⟨(R u57 Z2089 57),(R Z6879 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2946 57),Z7616,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z675,Z4534,Z675,Z675⟩,⟨Z1659,Z5670,Z1659,Z1659⟩,⟨(R u62 Z2358 62),(R Z7048 u74 74),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3373,(R Z7778 u44 44),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3690,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z956,Z4994,Z956,Z956⟩,⟨Z1848,Z6273,Z1848,Z1848⟩,⟨Z2560,(R Z7248 u28 28),Z2560,Z2560⟩⟩,⟨⟨Z293,Z3876,Z293,Z293⟩,⟨(R u7 Z1148 7),Z5263,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1975 u118 118),Z6793,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2695,(R Z7485 u44 44),Z2695,Z2695⟩⟩,⟨⟨(R u12 Z499 12),(R Z4335 u107 107),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z5521,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2161,(R (R Z6897 u44 44) u74 74),Z2161,Z2161⟩,⟨(R u57 Z3021 57),(R Z7683 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4600 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1706,Z5709,Z1706,Z1706⟩,⟨(R u126 Z2394 126),(R (R Z7078 u44 44) u74 74),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3439,Z7830,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3738,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z986 20),Z5016,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1864,Z6716,Z1864,Z1864⟩,⟨(R (R Z2612 u118 118) u122 122),Z7275,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z326 71),Z4062,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z5290,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u71 Z2013 71),(R Z6829 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7526 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),Z4380,(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5543,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2279,Z6934,Z2279,Z2279⟩,⟨Z3105,(R Z7728 u44 44),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z751 71),Z4650,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1744,Z5736,Z1744,Z1744⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z7130 u28 28) u74 74),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3505⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z3778,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u117 Z1064 117),Z5049,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1905 117),(R Z6740 u74 74),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2648,Z7308,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z342 7),Z4114,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5445 u107 107),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2052,Z6849,Z2052,Z2052⟩,⟨(R u56 Z2885 56),Z7586,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z644,Z4474,Z644,Z644⟩,⟨(R Z1605 u127 127),Z5570,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2319 u61 61),Z6990,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7749 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),Z4704,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1763,Z5774,Z1763,Z1763⟩,⟨Z2487,Z7173,Z2487,Z2487⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u90 Z907 90),Z4964,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1822,Z5841,Z1822,Z1822⟩,⟨(R u57 Z2521 57),Z7219,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z247,Z3858,Z247,Z247⟩,⟨(R (R Z1126 u94 94) u118 118),Z5247,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1951,(R Z6769 u28 28),Z1951,Z1951⟩,⟨(R u56 Z2672 56),(R Z7446 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u65 Z424 65),Z4314,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1376,(R Z5476 u107 107),Z1376,Z1376⟩,⟨(R u121 Z2115 121),(R Z6885 u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2956 121),(R Z7627 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z680,Z4548,Z680,Z680⟩,⟨(R u1 Z1672 1),(R Z5678 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2365 62),(R Z7055 u74 74),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3380,Z7798,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),Z5000,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1852,Z6337,Z1852,Z1852⟩,⟨Z2581,(R (R Z7253 u28 28) u44 44),Z2581,Z2581⟩⟩,⟨⟨Z297,Z3880,Z297,Z297⟩,⟨(R u71 Z1163 71),Z5270,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1984 7),(R Z6802 u44 44),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7496,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z519,Z4342,Z519,Z519⟩,⟨Z1447,Z5525,Z1447,Z1447⟩,⟨Z2173,Z6901,Z2173,Z2173⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7693 u28 28) u44 44),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4604 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1723,Z5715,Z1723,Z1723⟩,⟨(R u63 Z2404 63),(R Z7084 u74 74),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3447,(R Z7837 u44 44),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3753,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5023 u107 107),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1868,Z6725,Z1868,Z1868⟩,⟨Z2623,Z7284,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z330 71),Z4074,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,Z5298,Z1235,Z1235⟩,⟨(R u71 Z2021 71),(R Z6835 u44 44),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2790 62),(R Z7557 u44 44),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z620,Z4393,Z620,Z620⟩,⟨(R u62 Z1510 62),Z5549,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2289 u107 107),Z6943,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R Z3118 u122 122),(R Z7734 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u12 Z776 12),Z4665,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1751,(R Z5753 u107 107),Z1751,Z1751⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z7141 u44 44) u74 74),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3515⟩⟩,⟨⟨⟨Z180,Z3784,Z180,Z180⟩,⟨Z1077,Z5212,Z1077,Z1077⟩,⟨Z1919,(R (R Z6744 u44 44) u74 74),Z1919,Z1919⟩,⟨Z2655,Z7346,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z362 71),Z4200,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1341,Z5449,Z1341,Z1341⟩,⟨Z2067,Z6857,Z2067,Z2067⟩,⟨(R u56 Z2897 56),(R Z7591 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z650,Z4486,Z650,Z650⟩,⟨(R u96 Z1640 96),Z5653,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2330,(R Z7000 u28 28),Z2330,Z2330⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z7754 u28 28),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R u65 Z840 65),Z4926,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1779,(R Z5790 u107 107),Z1779,Z1779⟩,⟨Z2493,Z7179,Z2493,Z2493⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R Z4970 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1830,Z5961,Z1830,Z1830⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7225,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z270,Z3862,Z270,Z270⟩,⟨(R u7 Z1132 7),Z5252,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1957,Z6782,Z1957,Z1957⟩,⟨(R u56 Z2678 56),(R Z7451 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u65 Z431 65),Z4323,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1385,Z5483,Z1385,Z1385⟩,⟨(R u121 Z2128 121),(R Z6889 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2963 121),Z7631,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4570,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R u65 Z1692 65),Z5685,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2380 126),(R Z7069 u74 74),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3386,Z7810,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z35,Z3715,Z35,Z35⟩,⟨(R u20 Z971 20),Z5005,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1856,Z6641,Z1856,Z1856⟩,⟨Z2586,Z7258,Z2586,Z2586⟩⟩,⟨⟨(R u7 Z317 7),Z3884,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R Z5277 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1992 7),(R Z6808 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2758 117),(R Z7508 u44 44),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4347,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1470 u61 61),Z5532,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2187 u74 74) u122 122),Z6911,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u121 Z3046 121),(R Z7701 u44 44),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z736 71),Z4624,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1731,(R Z5720 u107 107),Z1731,Z1731⟩,⟨(R u63 Z2411 63),(R Z7100 u74 74),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3456,(R Z7845 u44 44),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3760,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1046 u53 53),Z5030,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1893,(R Z6731 u74 74),Z1893,Z1893⟩,⟨Z2635,(R Z7289 u44 44),Z2635,Z2635⟩⟩,⟨⟨Z334,Z4080,Z334,Z334⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5420,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u56 Z2038 56),(R Z6840 u28 28),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z7563 u44 44),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨Z628,Z4399,Z628,Z628⟩,⟨Z1564,(R Z5554 u107 107),Z1564,Z1564⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6961 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u62 Z3191 62),(R Z7738 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u96 Z794 96),Z4674,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1755,(R Z5759 u107 107),Z1755,Z1755⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z7153 u74 74),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3525⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3792,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1088,Z5216,Z1088,Z1088⟩,⟨Z1930,Z6749,Z1930,Z1930⟩,⟨Z2659,(R Z7359 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z366 71),Z4211,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1361,Z5457,Z1361,Z1361⟩,⟨(R Z2077 u120 120),Z6864,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7595 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z654,Z4495,Z654,Z654⟩,⟨(R u96 Z1650 96),Z5657,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2344 u125 125),(R Z7031 u44 44),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3326,(R Z7761 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z849 65),Z4930,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,(R Z5797 u107 107),Z1791,Z1791⟩,⟨Z2499,Z7191,Z2499,Z2499⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3674,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z922 20),Z4974,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1844 u44 44),Z6057,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u121 Z2547 121),Z7243,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z289,Z3868,Z289,Z289⟩,⟨(R u7 Z1141 7),(R Z5259 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1968,Z6788,Z1968,Z1968⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7472,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u12 Z455 12),Z4330,(R u12 Z455 12),(R u12 Z455 12)⟩,⟨Z1389,Z5492,Z1389,Z1389⟩,⟨Z2154,(R Z6893 u74 74),Z2154,Z2154⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7649 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z705,Z4584,Z705,Z705⟩,⟨(R u65 Z1700 65),Z5693,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2388 126),(R Z7073 u74 74),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3427,Z7822,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z977 20),(R Z5012 u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1860,(R Z6689 u44 44),Z1860,Z1860⟩,⟨(R (R Z2607 u118 118) u122 122),Z7267,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z321 71),Z3927,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R Z5283 u107 107),Z1182,Z1182⟩,⟨(R u7 Z1997 7),(R Z6814 u44 44),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7518 u44 44),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u12 Z548 12),Z4362,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1485,Z5536,Z1485,Z1485⟩,⟨Z2209,Z6918,Z2209,Z2209⟩,⟨Z3071,(R Z7719 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z745 71),Z4631,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1739,Z5727,Z1739,Z1739⟩,⟨(R u63 Z2420 63),(R Z7123 u74 74),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3475,(R Z7851 u44 44),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3764,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1056 117),Z5037,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1899,(R Z6735 u74 74),Z1899,Z1899⟩,⟨Z2644,Z7295,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z338 7),Z4096,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),Z5425,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u56 Z2046 56),(R (R Z6844 u28 28) u44 44),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7579,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z635,Z4415,Z635,Z635⟩,⟨(R Z1574 u32 32),Z5561,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2308,Z6980,Z2308,Z2308⟩,⟨(R u126 Z3202 126),(R Z7742 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u96 Z804 96),Z4687,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1759,Z5766,Z1759,Z1759⟩,⟨Z2481,(R (R Z7163 u44 44) u74 74),Z2481,Z2481⟩,Z3534⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3828,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1100,Z5224,Z1100,Z1100⟩,⟨Z1939,(R Z6754 u28 28),Z1939,Z1939⟩,⟨Z2663,(R Z7401 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z370 71),Z4223,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1365 u28 28),Z5465,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2081 u120 120),(R Z6870 u44 44),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2939 57),(R Z7608 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z664,(R Z4518 u107 107),Z664,Z664⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5664,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2348,(R Z7039 u74 74),Z2348,Z2348⟩,⟨Z3337,(R (R Z7765 u28 28) u44 44),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z856 65),Z4952,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1813 u107 107),(R Z5809 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2503,Z7197,Z2503,Z2503⟩,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37406 ok37406)
