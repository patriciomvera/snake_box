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
private def s22531 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 900805692481929244) (lf 548869) (lf 548869)) (node (lf 1333122667527847972) (lf 8191029983444245594120) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 101553310987325458780586000) (lf 7305658340891777351716) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3293455)) (node (node (lf 1155085) (lf 116554944118828) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 8560181037701221892104) (lf 1499191) (lf 1499191)) (node (lf 6241869909) (lf 936857586492899398) (lf 6241869909) (lf 6241869909)) (lf 3490125)) (node (node (lf 10182981046450943836164) (lf 1116994970222952506) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12752126112) (lf 999881586956746772) (lf 12752126112) (lf 12752126112)) (lf 135805726957799) (lf 3359103)) (node (node (lf 4228112407) (lf 1008922871475208276) (lf 4228112407) (lf 4228112407)) (node (lf 128106595147913) (lf 828753600967917590) (lf 128106595147913) (lf 128106595147913)) (lf 974931) (lf 1008916276754251848))) (node (node (node (lf 1597575) (lf 8265096193911231774748) (lf 1597575) (lf 1597575)) (node (lf 11068316686594672508964) (lf 7231844327605877866504) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14295916691) (lf 1071975469576732708) (lf 14295916691) (lf 14295916691)) (lf 3178785)) (node (node (lf 1302673) (lf 7379535399074901999670) (lf 1302673) (lf 1302673)) (node (lf 135802102669479) (lf 765688905285664780) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376087639) (lf 972891881472655422) (lf 6376087639) (lf 6376087639)) (lf 3440987)) (node (node (lf 2214780937) (lf 1116994970223149114) (lf 2214780937) (lf 2214780937)) (node (lf 1613893) (lf 118757993480212) (lf 1613893) (lf 1613893)) (lf 9076843046387410583718) (lf 954848888546885643)) (node (node (lf 10805829789) (lf 9150593986731289870426) (lf 10805829789) (lf 10805829789)) (node (lf 8560262142083443753096) (lf 1044936278686892054) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 2023543) (lf 119855827861590))) (node (node (node (lf 11074117765) (lf 9150620974244193681436) (lf 11074117765) (lf 11074117765)) (node (lf 11879702695) (lf 972868788104249352) (lf 11879702695) (lf 11879702695)) (node (lf 47834326425623) (lf 972881984257245222) (lf 47834326425623) (lf 47834326425623)) (lf 3440941)) (node (node (lf 5435957261) (lf 100062269636662) (lf 5435957261) (lf 5435957261)) (node (lf 2039993) (lf 7231799293808627335180) (lf 2039993) (lf 2039993)) (node (lf 123710025179297) (lf 8560289158177139441734) (lf 123710025179297) (lf 123710025179297)) (lf 3391845)) (node (node (lf 120409073868947) (lf 981894676641169480) (lf 120409073868947) (lf 120409073868947)) (node (lf 56630687899719) (lf 14497021972) (lf 56630687899719) (lf 56630687899719)) (lf 991337) (lf 9060401196)) (node (node (lf 11476983971) (lf 7231754255613330292744) (lf 11476983971) (lf 11476983971)) (node (lf 51132458639373) (lf 8560289131788860375062) (lf 51132458639373) (lf 51132458639373)) (lf 1693419988264583272) (lf 136348502524004))) (node (node (node (lf 598025) (lf 1116994970222805036) (lf 598025) (lf 598025)) (node (lf 1466419) (lf 999900281473581064) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 972881984928333872) (lf 1794139) (lf 1794139)) (lf 3178821)) (node (node (lf 14027202705) (lf 8486511180285328752694) (lf 14027202705) (lf 14027202705)) (node (lf 4228341815) (lf 972874285930905612) (lf 4228341815) (lf 4228341815)) (lf 57731139018789) (lf 3375481)) (node (node (lf 85837127663780156267462668) (lf 1008926169741606988) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57729796874311) (lf 122060286967828) (lf 57729796874311) (lf 57729796874311)) (lf 909415) (lf 1008906378532012043)) (node (node (lf 127005875364007) (lf 936823494652624904) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027448523) (lf 8560036935707285307424) (lf 14027448523) (lf 14027448523)) (lf 3318163) (lf 7379517370382741323804)))) (node (node (node (node (lf 548875) (lf 8265042150715703230492) (lf 548875) (lf 548875)) (node (lf 32438613270563) (lf 6125012661583527231496) (lf 32438613270563) (lf 32438613270563)) (node (lf 1008921229322158224) (lf 972870989006585892) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3277079)) (node (node (lf 81000834017446539126980612) (lf 6711590956) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437260579116744491030) (lf 972891877848776712) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510321741) (lf 936859785516154954) (lf 6510321741) (lf 6510321741)) (lf 3342673)) (node (node (lf 5838725143) (lf 9150539925943575281722) (lf 5838725143) (lf 5838725143)) (node (lf 5033730115) (lf 765696601867108372) (lf 5033730115) (lf 5033730115)) (lf 135805324288167) (lf 3473791)) (node (node (lf 10805829783) (lf 9150621005030519259220) (lf 10805829783) (lf 10805829783)) (node (lf 128107668906181) (lf 6494019608349008805910) (lf 128107668906181) (lf 128107668906181)) (lf 679987) (lf 116553870311435))) (node (node (node (lf 1335443) (lf 981870486714236956) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 8191075019440519381000) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 7305703377987562766374) (lf 46734814781461) (lf 46734814781461)) (lf 3211559)) (node (node (lf 1433739) (lf 8264979114614571089974) (lf 1433739) (lf 1433739)) (node (lf 135802505322663) (lf 882782497342128140) (lf 135802505322663) (lf 135802505322663)) (node (lf 123710025195679) (lf 972886384317087812) (lf 123710025195679) (lf 123710025195679)) (lf 3211615)) (node (node (lf 1269787) (lf 1008916274136842312) (lf 1269787) (lf 1269787)) (node (lf 97926090784102505085681668) (lf 792724797103849492) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7047274597) (lf 1116978478555529244)) (node (node (lf 15100813457) (lf 1117015860944076896) (lf 15100813457) (lf 15100813457)) (node (lf 12175202411205714526218) (lf 8191210135125922136086) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 8121147447) (lf 126450683002891))) (node (node (node (lf 73735) (lf 954863182198259756) (lf 73735) (lf 73735)) (node (lf 12819226795) (lf 7453250292487068925960) (lf 12819226795) (lf 12819226795)) (node (lf 12618104422856248672278) (lf 972891879862042662) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3408183)) (node (node (lf 3288604689) (lf 954863183272247350) (lf 3288604689) (lf 3288604689)) (node (lf 11584834533905444192282) (lf 8559964867118130970636) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123709958062240) (lf 1071975472529522768) (lf 123709958062240) (lf 123709958062240)) (lf 3408231)) (node (node (lf 8043618172539877081226) (lf 1117002666804543560) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 98531217821735768226848774) (lf 1044939574134423572) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 15638249672) (lf 126450682658827)) (node (node (lf 15235113123) (lf 8559919828922833928200) (lf 15235113123) (lf 15235113123)) (node (lf 12249052438445024641036) (lf 7010501423015074758682) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 136905708339384) (lf 819740897712635932))) (node (node (node (lf 109960357789828) (lf 981894675969933356) (lf 109960357789828) (lf 109960357789828)) (node (lf 1466531) (lf 972881982243979272) (lf 1466531) (lf 1466531)) (node (lf 12765570287955625000986) (lf 1071975470382039088) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3211591)) (node (node (lf 1812111379) (lf 9150620988537844842550) (lf 1812111379) (lf 1812111379)) (node (lf 11732412989545260630046) (lf 1044953870201847820) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 13134604255219358924836) (lf 3473785)) (node (node (lf 10738704538) (lf 123152013983820) (lf 10738704538) (lf 10738704538)) (node (lf 44535120437257) (lf 7010456384819777716246) (lf 44535120437257) (lf 44535120437257)) (lf 16040911023) (lf 1116992772206690358)) (node (node (lf 1035927981531652230) (lf 5682272789415183171592) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893198023) (lf 1044936279357980704) (lf 13893198023) (lf 13893198023)) (lf 3514795) (lf 8264961085922410414108)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85767678951452) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550791339) (lf 7231817306008113594376) (lf 12550791339) (lf 12550791339)) (node (lf 123159329702032) (lf 972874287541518372) (lf 123159329702032) (lf 123159329702032)) (lf 3522841)) (node (node (lf 79174300680324) (lf 119853479051308) (lf 79174300680324) (lf 79174300680324)) (node (lf 11437512784544503480342) (lf 1044953869933412360) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6241755165) (lf 1071971072872398928) (lf 6241755165) (lf 6241755165)) (lf 3473749)) (node (node (lf 100615985488019) (lf 1116994970223034426) (lf 100615985488019) (lf 100615985488019)) (node (lf 13356277955) (lf 936833390257324052) (lf 13356277955) (lf 13356277955)) (lf 127008828350631) (lf 126452897726475)) (node (node (lf 12819095707) (lf 123152013983830) (lf 12819095707) (lf 12819095707)) (node (lf 119311039013001) (lf 8191147084731138834454) (lf 119311039013001) (lf 119311039013001)) (lf 2023603) (lf 116557292945492))) (node (node (node (lf 1089541) (lf 8265123215508996046876) (lf 1089541) (lf 1089541)) (node (lf 7449485359) (lf 6493992579054663139336) (lf 7449485359) (lf 7449485359)) (node (lf 12544308434414017740820) (lf 882806693175001126) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3408169)) (node (node (lf 1695879) (lf 900819986804178998) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651925158) (lf 118756651204620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123160269275294) (lf 7674755370644922777670) (lf 123160269275294) (lf 123160269275294)) (lf 3375457)) (node (node (lf 85232590957989897477251082) (lf 954873077937373256) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 116561655931074) (lf 1044926379994693652) (lf 116561655931074) (lf 116561655931074)) (lf 860263) (lf 100064886702124)) (node (node (lf 2885984291) (lf 675616917771436044) (lf 2885984291) (lf 2885984291)) (node (lf 981897982089117834) (lf 972886381230080022) (lf 981897982089117834) (lf 981897982089117834)) (lf 7986798647) (lf 1117012563684425818))) (node (node (node (lf 1122439) (lf 900822184887795756) (lf 1122439) (lf 1122439)) (node (lf 16040583343) (lf 972874285662470152) (lf 16040583343) (lf 16040583343)) (node (lf 136903762026697) (lf 8781650069469870669862) (lf 136903762026697) (lf 136903762026697)) (lf 3359035)) (node (node (lf 10805715085) (lf 1008906378532274230) (lf 10805715085) (lf 10805715085)) (node (lf 104466155454618) (lf 8191075021639542636556) (lf 104466155454618) (lf 104466155454618)) (node (lf 1859683) (lf 8781695136252470034526) (lf 1859683) (lf 1859683)) (lf 3375473)) (node (node (lf 15944730714125) (lf 1008922871206674508) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486430125394151096454) (lf 1044942872669356052) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1958059) (lf 900819985864507399)) (node (node (lf 11074289796) (lf 738665108095533064) (lf 11074289796) (lf 11074289796)) (node (lf 6376005711) (lf 882806692369694746) (lf 6376005711) (lf 6376005711)) (lf 761917) (lf 954848888547016732))) (node (node (node (lf 106507) (lf 116553870311468) (lf 106507) (lf 106507)) (node (lf 12282388627) (lf 7674728314962298044424) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066955) (lf 909831590682116158) (lf 122610245066955) (lf 122610245066955)) (lf 3342663)) (node (node (lf 10403111059) (lf 8043681238323460374586) (lf 10403111059) (lf 10403111059)) (node (lf 860289795624386718) (lf 747680004065902612) (lf 860289795624386718) (lf 860289795624386718)) (lf 57731273252903) (lf 3219847)) (node (node (lf 1302559) (lf 136347495727180) (lf 1302559) (lf 1302559)) (node (lf 119310502125765) (lf 828750302432985110) (lf 119310502125765) (lf 119310502125765)) (lf 7449747505) (lf 954865384912748602)) (node (node (lf 7046750245) (lf 6493929528659879837704) (lf 7046750245) (lf 7046750245)) (node (lf 16040714439) (lf 972886381901168672) (lf 16040714439) (lf 16040714439)) (lf 3195149) (lf 837755297698627612)))) (node (node (node (node (lf 1335429) (lf 1035913683047907356) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 6051252706886319079432) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704933443) (lf 1044936279626416164) (lf 5704933443) (lf 5704933443)) (lf 3326235)) (node (node (lf 647215) (lf 1117015860944044076) (lf 647215) (lf 647215)) (node (lf 105015777091751) (lf 693631310173995020) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338135) (lf 1044957171689521246) (lf 6510338135) (lf 6510338135)) (lf 3424599)) (node (node (lf 100066162565254) (lf 1008908577824047162) (lf 100066162565254) (lf 100066162565254)) (node (lf 13624729795) (lf 792721498568917012) (lf 13624729795) (lf 13624729795)) (lf 135805189808295) (lf 900805692213133319)) (node (node (lf 14966841503) (lf 136347495727190) (lf 14966841503) (lf 14966841503)) (node (lf 7969930299079227113608) (lf 891813891356016662) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 135255098540210) (lf 1035944469373550603))) (node (node (node (lf 4630618117) (lf 1008892085149630492) (lf 4630618117) (lf 4630618117)) (node (lf 4228243495) (lf 6272640657369000624136) (lf 4228243495) (lf 4228243495)) (node (lf 118761551708356) (lf 118759605190694) (lf 118761551708356) (lf 118761551708356)) (lf 3244331)) (node (node (lf 7600842271574581133446) (lf 9150485880549023481910) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653868811560468630) (lf 6051207673089068548108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457348688) (lf 8191291226307494019142) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490145)) (node (node (lf 102814874558611) (lf 981894675970048072) (lf 102814874558611) (lf 102814874558611)) (node (lf 116561454579844) (lf 1044931877552914452) (lf 116561454579844) (lf 116561454579844)) (lf 8121032805) (lf 116553870049287)) (node (node (lf 11208532131) (lf 792716005641420822) (lf 11208532131) (lf 11208532131)) (node (lf 51132458688525) (lf 972891878788300822) (lf 51132458688525) (lf 51132458688525)) (lf 16577781943) (lf 1117015860944044039))) (node (node (node (lf 1122313) (lf 981886979388424236) (lf 1122313) (lf 1122313)) (node (lf 401455) (lf 891813890416492552) (lf 401455) (lf 401455)) (node (lf 136354476007636) (lf 118759605272624) (lf 136354476007636) (lf 136354476007636)) (lf 3309885)) (node (node (lf 11879456905) (lf 981884781036519478) (lf 11879456905) (lf 11879456905)) (node (lf 4094124061) (lf 8560036924712169029644) (lf 4094124061) (lf 4094124061)) (lf 1892579) (lf 3482023)) (node (node (lf 51129505521677) (lf 123151745466444) (lf 51129505521677) (lf 51129505521677)) (node (lf 1646665) (lf 1044943972181000212) (lf 1646665) (lf 1646665)) (lf 16040681643) (lf 954863182198259723)) (node (node (lf 6912663591) (lf 855758700151996424) (lf 6912663591) (lf 6912663591)) (node (lf 7449731147) (lf 6125057710773940551712) (lf 7449731147) (lf 7449731147)) (lf 210014640652350) (lf 85768618213404))) (node (node (node (lf 1155211) (lf 136347495530540) (lf 1155211) (lf 1155211)) (node (lf 12349489316) (lf 7453376393276635529224) (lf 12349489316) (lf 12349489316)) (node (lf 122060489244826) (lf 1044939579503476798) (lf 122060489244826) (lf 122060489244826)) (lf 3244363)) (node (node (lf 14161240211) (lf 954865381221695546) (lf 14161240211) (lf 14161240211)) (node (lf 12416589985) (lf 891795194289242132) (lf 12416589985) (lf 12416589985)) (lf 108203214782563847118798886) (lf 3441021)) (node (node (lf 6375612447) (lf 1035944469373567060) (lf 6375612447) (lf 6375612447)) (node (lf 128107132035271) (lf 8560009908611962896406) (lf 128107132035271) (lf 128107132035271)) (lf 202317522141232) (lf 1035930175722176523)) (node (node (lf 3288637449) (lf 7305586267904576503816) (lf 3288637449) (lf 3288637449)) (node (lf 5436448841) (lf 1044953871544025120) (lf 5436448841) (lf 5436448841)) (lf 3162383) (lf 8264979100320919928860))))) (node (node (node (node (node (lf 548871) (lf 7822320292945868685340) (lf 548871) (lf 548871)) (node (lf 1333122667527831560) (lf 8559964864919107715080) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 123709085573321) (lf 972868789983297572) (lf 123709085573321) (lf 123709085573321)) (lf 3326223)) (node (node (lf 42334217805837) (lf 1117009263874179116) (lf 42334217805837) (lf 42334217805837)) (node (lf 30239992635415) (lf 8781541966586139164680) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869901) (lf 118760544862278) (lf 6241869901) (lf 6241869901)) (lf 3178833)) (node (node (lf 1237015) (lf 954865381355978810) (lf 1237015) (lf 1237015)) (node (lf 12349472928) (lf 1044917583901540372) (lf 12349472928) (lf 12349472928)) (lf 131407277777095) (lf 3383707)) (node (node (lf 6375596055) (lf 8486511196778003169364) (lf 6375596055) (lf 6375596055)) (node (lf 119311039013061) (lf 972868789043773462) (lf 119311039013061) (lf 119311039013061)) (lf 974899) (lf 1035937874518523976))) (node (node (node (lf 1204363) (lf 954848889621086236) (lf 1204363) (lf 1204363)) (node (lf 11068262641749675245580) (lf 7305631303900850290696) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698569875) (lf 6494019617145101828134) (lf 14698569875) (lf 14698569875)) (lf 3211553)) (node (node (lf 1433745) (lf 837769591349788726) (lf 1433745) (lf 1433745)) (node (lf 135802102669463) (lf 792710503452540940) (lf 135802102669463) (lf 135802102669463)) (node (lf 6376054815) (lf 999917877283504190) (lf 6376054815) (lf 6376054815)) (lf 3473755)) (node (node (lf 2214764553) (lf 9150620990736868098106) (lf 2214764553) (lf 2214764553)) (node (lf 55531042086981) (lf 1044923081459761172) (lf 55531042086981) (lf 55531042086981)) (lf 9076870068535266164902) (lf 85770967367708)) (node (node (lf 15100813471) (lf 1035947767908565082) (lf 15100813471) (lf 15100813471)) (node (lf 1663051) (lf 1071957876451164182) (lf 1663051) (lf 1663051)) (lf 991351) (lf 123154362794070))) (node (node (node (lf 13221601413) (lf 837769590141796396) (lf 13221601413) (lf 13221601413)) (node (lf 12819243183) (lf 8560036922513145774088) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 972885282792177702) (lf 52232641372183) (lf 52232641372183)) (lf 3457325)) (node (node (lf 2214731785) (lf 1035927976699068470) (lf 2214731785) (lf 2214731785)) (node (lf 1531963) (lf 7453160222693544607756) (lf 1531963) (lf 1531963)) (node (lf 123710025113761) (lf 8781650087062056714310) (lf 123710025113761) (lf 123710025113761)) (lf 3424613)) (node (node (lf 6862900449933387776138) (lf 8486484168583169130568) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 56630687883331) (lf 122058139484180) (lf 56630687883331) (lf 56630687883331)) (lf 860233) (lf 119856096297004)) (node (node (lf 12013854883) (lf 7305541231908302716936) (lf 12013854883) (lf 12013854883)) (node (lf 12249052440094493458500) (lf 6493974574551758274586) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 206716307161204) (lf 136347495727115))) (node (node (node (lf 79174032212100) (lf 109956263641132) (lf 79174032212100) (lf 79174032212100)) (node (lf 3959873587) (lf 1044936277747367944) (lf 3959873587) (lf 3959873587)) (node (lf 52233044189211) (lf 972891880533131312) (lf 52233044189211) (lf 52233044189211)) (lf 3195205)) (node (node (lf 7674638256168252833928) (lf 9150593966940080570422) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228341807) (lf 999900281742016524) (lf 4228341807) (lf 4228341807)) (lf 13134604255219359170628) (lf 3408249)) (node (node (lf 85837127663781805736230924) (lf 119853479051340) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 44535120453641) (lf 127557845188628) (lf 44535120453641) (lf 44535120453641)) (lf 909391) (lf 100064618643510)) (node (node (lf 819750800901554310) (lf 118756382769160) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027448519) (lf 8560081971703559094304) (lf 14027448519) (lf 14027448519)) (lf 3350935) (lf 819740899189112860)))) (node (node (node (node (lf 286739) (lf 900805694092541980) (lf 286739) (lf 286739)) (node (lf 10994466657705893576714) (lf 6272586614173472079880) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912791167120) (lf 828759099465662500) (lf 114912791167120) (lf 114912791167120)) (lf 3293463)) (node (node (lf 86321394720901) (lf 126450683002924) (lf 86321394720901) (lf 86321394720901)) (node (lf 11437512784544503578662) (lf 8191291192222633558024) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321693) (lf 999910180299456586) (lf 6510321693) (lf 6510321693)) (lf 3375445)) (node (node (lf 5838921751) (lf 1008908577555529786) (lf 5838921751) (lf 5838921751)) (node (lf 5033746499) (lf 792718200033984532) (lf 5033746499) (lf 5033746499)) (lf 128108608413863) (lf 3506559)) (node (node (lf 12819112095) (lf 119853479051350) (lf 12819112095) (lf 12819112095)) (node (lf 119310502109321) (lf 828759098526138390) (lf 119310502109321) (lf 119310502109321)) (lf 13651122103079349665842) (lf 9060401228))) (node (node (node (lf 1597587) (lf 1008892084881113116) (lf 1597587) (lf 1597587)) (node (lf 3288719403) (lf 8560009900915381501960) (lf 3288719403) (lf 3288719403)) (node (lf 51132995510293) (lf 972874287675736102) (lf 51132995510293) (lf 51132995510293)) (lf 3227943)) (node (node (lf 1695883) (lf 837769592960401462) (lf 1695883) (lf 1695883)) (node (lf 135802505322647) (lf 891789696731086860) (lf 135802505322647) (lf 135802505322647)) (node (lf 123160269373646) (lf 8560181070686570725444) (lf 123160269373646) (lf 123160269373646)) (lf 3244383)) (node (node (lf 50031738724379) (lf 109957874286664) (lf 50031738724379) (lf 50031738724379)) (node (lf 97926681079912863791333380) (lf 101166210138132) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 66527500755045) (lf 1116978477548142603)) (node (node (lf 1008894837821505680) (lf 9150621011627589025888) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12175256455500821782538) (lf 7453367393773962166294) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 974951) (lf 136348502523990))) (node (node (node (lf 188423) (lf 1008906378532012076) (lf 188423) (lf 188423)) (node (lf 16040452267) (lf 8191120055436793167880) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856248573974) (lf 999917875672891430) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3424567)) (node (node (lf 5436088337) (lf 8486457137089800208438) (lf 5436088337) (lf 5436088337)) (node (lf 105015911276699) (lf 6051225687487578062860) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709957996704) (lf 8560289163674697580624) (lf 123709957996704) (lf 123709957996704)) (lf 3424615)) (node (node (lf 1286173) (lf 9150620998433449492552) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768159698950) (lf 891820483057057812) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 136355080093896) (lf 136347495268363)) (node (node (lf 8338730055520019054755) (lf 675614712372822024) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1695823) (lf 6272640667264605274138) (lf 1695823) (lf 1695823)) (lf 136905708208312) (lf 837755296490553372))) (node (node (node (lf 109960827576454) (lf 1008916274136809516) (lf 109960827576454) (lf 109960827576454)) (node (lf 1466515) (lf 8560145008904202862600) (lf 1466515) (lf 1466515)) (node (lf 12765570287955624935450) (lf 8560289146082511536176) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3227975)) (node (node (lf 1812127763) (lf 900822185156345914) (lf 1812127763) (lf 1812127763)) (node (lf 12819325111) (lf 8560289126291302236172) (lf 12819325111) (lf 12819325111)) (lf 1892455) (lf 3506553)) (node (node (lf 87971467575436) (lf 1035951066443415628) (lf 87971467575436) (lf 87971467575436)) (node (lf 57729259970569) (lf 8191048005539336503318) (lf 57729259970569) (lf 57729259970569)) (lf 131407076245678) (lf 1116992772475125814)) (node (node (lf 8486322024707295297670) (lf 6051207670890045292552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972619) (lf 1071957877122252832) (lf 14966972619) (lf 14966972619)) (lf 3547567) (lf 819740900799725596)))) (node (node (node (node (lf 1106053) (lf 981870486714155036) (lf 1106053) (lf 1106053)) (node (lf 12550758563) (lf 7305604282303086018568) (lf 12550758563) (lf 12550758563)) (node (lf 1728595) (lf 8191147092427720228900) (lf 1728595) (lf 1728595)) (lf 3162395)) (node (node (lf 85771571798154) (lf 1117012562409111596) (lf 85771571798154) (lf 85771571798154)) (node (lf 93696104730988573316399126) (lf 1071975467697684488) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1826911) (lf 122060287705182) (lf 1826911) (lf 1826911)) (lf 3490133)) (node (node (lf 819742003734659206) (lf 981886980059775034) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13624713411) (lf 118757590777876) (lf 13624713411) (lf 13624713411)) (lf 135805726941383) (lf 85771235459100)) (node (node (lf 14966579355) (lf 1035951066443415638) (lf 14966579355) (lf 14966579355)) (node (lf 128107132035209) (lf 8560081966206000955414) (lf 128107132035209) (lf 128107132035209)) (lf 1859795) (lf 981901276059746388))) (node (node (node (lf 872488965) (lf 981870487385358364) (lf 872488965) (lf 872488965)) (node (lf 3154468903) (lf 828752500516749320) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726246480931749908) (lf 891813892429758502) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3457321)) (node (node (lf 1433759) (lf 8043681236124437119030) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651925142) (lf 999876089398591500) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610177917086) (lf 8191264204709729747014) (lf 122610177917086) (lf 122610177917086)) (lf 3408225)) (node (node (lf 85232590957989897410068490) (lf 8265096218100487585864) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 954873085387358340) (lf 891809487940616212) (lf 954873085387358340) (lf 954873085387358340)) (lf 66527500755017) (lf 102263909990444)) (node (node (lf 2886000675) (lf 792710508083281932) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 8191246163922941165590) (lf 44535388921925) (lf 44535388921925)) (lf 7986667575) (lf 123154362826848))) (node (node (node (lf 1237127) (lf 102259682132012) (lf 1237127) (lf 1237127)) (node (lf 8781505959783715651750) (lf 8560081958509419560968) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 136904298930377) (lf 972874287944171562) (lf 136904298930377) (lf 136904298930377)) (lf 3391803)) (node (node (lf 11879456909) (lf 100062269718582) (lf 11879456909) (lf 11879456909)) (node (lf 104466155389082) (lf 7010501415318493364236) (lf 104466155389082) (lf 104466155389082)) (lf 6913040483) (lf 3408241)) (node (node (lf 18143888187405) (lf 116554944118860) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035937878814244998) (lf 909835981346619412) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1859755) (lf 900819990092513334)) (node (node (lf 1368103) (lf 747672307484491784) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 936849887898239002) (lf 7449747535) (lf 7449747535)) (lf 208914994659388) (lf 85767678689308))) (node (node (node (lf 221195) (lf 5771984940) (lf 221195) (lf 221195)) (node (lf 12550824099) (lf 972885280778911752) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066907) (lf 936853188446388286) (lf 122610245066907) (lf 122610245066907)) (lf 3457353)) (node (node (lf 12013723795) (lf 900822186766958650) (lf 12013723795) (lf 12013723795)) (node (lf 12819308721) (lf 765694402843820052) (lf 12819308721) (lf 12819308721)) (lf 56631493189671) (lf 3375485)) (node (node (lf 2214846491) (lf 1117019159478976588) (lf 2214846491) (lf 2214846491)) (node (lf 128106595147973) (lf 7231844335302459260950) (lf 128106595147973) (lf 128106595147973)) (lf 7047094321) (lf 102263641784378)) (node (node (lf 3288653833) (lf 828744803935240200) (lf 3288653833) (lf 3288653833)) (node (lf 16040845519) (lf 8560181050895361425440) (lf 16040845519) (lf 16040845519)) (lf 3244301) (lf 7822257242551085383708)))) (node (node (node (node (lf 1597573) (lf 1116978477548535836) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 6125039683181291503624) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 972881984123027492) (lf 6107619411) (lf 6107619411)) (lf 3440925)) (node (node (lf 81605370723245044590002182) (lf 126450683117612) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015777091735) (lf 720652908340871180) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690001951) (lf 1071978769453793374) (lf 53332690001951) (lf 53332690001951)) (lf 3490135)) (node (node (lf 819742003734659206) (lf 8486511182484352008250) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161600707) (lf 101165807435796) (lf 14161600707) (lf 14161600707)) (lf 9076870068535266394310) (lf 85767007469575)) (node (node (lf 1318945) (lf 1117019159478976598) (lf 1318945) (lf 1318945)) (node (lf 8560226109437932765320) (lf 936849887629803542) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 991349) (lf 1117009264881107028))) (node (node (node (lf 9463472261) (lf 9150593952646429409308) (lf 9463472261) (lf 9463472261)) (node (lf 7449468967) (lf 6494001586253917896712) (lf 7449468967) (lf 7449468967)) (node (lf 14497259730) (lf 999900283486847014) (lf 14497259730) (lf 14497259730)) (lf 3309867)) (node (node (lf 1187857) (lf 954863182198439990) (lf 1187857) (lf 1187857)) (node (lf 1515703) (lf 6272568601973985820684) (lf 1515703) (lf 1515703)) (node (lf 1585320401457348640) (lf 8560226107782356140102) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3514795)) (node (node (lf 120407060603027) (lf 109957874368584) (lf 120407060603027) (lf 120407060603027)) (node (lf 116561655931012) (lf 104465953177620) (lf 116561655931012) (lf 116561655931012)) (lf 860261) (lf 116557292929068)) (node (node (lf 11476967587) (lf 855766400424722454) (lf 11476967587) (lf 11476967587)) (node (lf 51132727140421) (lf 8560226081394077073430) (lf 51132727140421) (lf 51132727140421)) (lf 136356019617974) (lf 1117015861950873696))) (node (node (node (lf 73733) (lf 1008908577555300396) (lf 73733) (lf 73733)) (node (lf 401453) (lf 909828288926007304) (lf 401453) (lf 401453)) (node (lf 136354006204616) (lf 1044936280431722544) (lf 136354006204616) (lf 136354006204616)) (lf 3309887)) (node (node (lf 14026940553) (lf 8486484158687564480566) (lf 14026940553) (lf 14026940553)) (node (lf 4094009373) (lf 972870987395973132) (lf 4094009373) (lf 4094009373)) (lf 15504007363) (lf 3506545)) (node (node (lf 33537050976269) (lf 6711590988) (lf 33537050976269) (lf 33537050976269)) (node (lf 44535120453701) (lf 936859778536783892) (lf 44535120453701) (lf 44535120453701)) (lf 15235375275) (lf 100064618528822)) (node (node (lf 88859811120685952352403462) (lf 882780298318872584) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 6493992592248802672672) (lf 6375989319) (lf 6375989319)) (lf 210014640521278) (lf 1035913683047645212))) (node (node (node (lf 1269899) (lf 116554004594732) (lf 1269899) (lf 1269899)) (node (lf 1507506) (lf 7674737322161552801800) (lf 1507506) (lf 1507506)) (node (lf 122060489179290) (lf 1071961177267748926) (lf 122060489179290) (lf 122060489179290)) (lf 3342667)) (node (node (lf 945853788618670227) (lf 102260353368122) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 104465954111648) (lf 909809593067159572) (lf 104465954111648) (lf 104465954111648)) (lf 131407277777123) (lf 3473789)) (node (node (lf 2080595991) (lf 1117009263874195540) (lf 2080595991) (lf 2080595991)) (node (lf 114912455614601) (lf 6272631657866327261206) (lf 114912455614601) (lf 114912455614601)) (lf 202317119488048) (lf 1116994971229945914)) (node (node (lf 7046832165) (lf 7453160220494521352200) (lf 7046832165) (lf 7046832165)) (node (lf 6510223437) (lf 6272640672762163413028) (lf 6510223437) (lf 6510223437)) (lf 3211535) (lf 837755299309240348))))) (node (node (node (node (node (lf 155659) (lf 900805693153017884) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 8781325793804024987656) (lf 1400875) (lf 1400875)) (node (lf 123709085524113) (lf 8560036937906308562980) (lf 123709085524113) (lf 123709085524113)) (lf 3227925)) (node (node (lf 80999653353768227677749252) (lf 119852807929900) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638307581975) (lf 7674755336560062316552) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869853) (lf 999907981276201030) (lf 6241869853) (lf 6241869853)) (lf 3211601)) (node (node (lf 3691175955) (lf 8265096210403906191418) (lf 3691175955) (lf 3691175955)) (node (lf 1597507) (lf 1071939182068416532) (lf 1597507) (lf 1597507)) (lf 131407277777063) (lf 3408255)) (node (node (lf 6375858207) (lf 9150593983432754987092) (lf 6375858207) (lf 6375858207)) (node (lf 128107132035269) (lf 8191102048734865047574) (lf 128107132035269) (lf 128107132035269)) (lf 811091) (lf 1035937872303685643))) (node (node (node (lf 1335435) (lf 8486457122796149047324) (lf 1335435) (lf 1335435)) (node (lf 11068316686594672508940) (lf 7674566185375712411656) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 981901281160872082) (lf 828755801064947750) (lf 981901281160872082) (lf 981901281160872082)) (lf 3244321)) (node (node (lf 1695889) (lf 7822257256844736544822) (lf 1695889) (lf 1695889)) (node (lf 105015642841239) (lf 101164465160204) (lf 105015642841239) (lf 105015642841239)) (node (lf 105784551419033653416149022) (lf 1044953873557291070) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3490139)) (node (node (lf 153933775552532) (lf 954873077803089992) (lf 153933775552532) (lf 153933775552532)) (node (lf 55530505150469) (lf 891802890870751252) (lf 55530505150469) (lf 55530505150469)) (lf 9076870067985174806694) (lf 85770967482396)) (node (node (lf 10805813393) (lf 1117012562409193562) (lf 10805813393) (lf 10805813393)) (node (lf 50033081294923) (lf 7305766419586253045782) (lf 50033081294923) (lf 50033081294923)) (lf 8121147495) (lf 9060515926))) (node (node (node (lf 13221798021) (lf 900819985864507436) (lf 13221798021) (lf 13221798021)) (node (lf 16040468655) (lf 6494019600652427411464) (lf 16040468655) (lf 16040468655)) (node (lf 65426780905495) (lf 972886382303821862) (lf 65426780905495) (lf 65426780905495)) (lf 3506477)) (node (node (lf 3288473609) (lf 1116992771199696950) (lf 3288473609) (lf 3288473609)) (node (lf 34638576050203) (lf 7674521151578461880332) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622460577) (lf 8191291228506517274698) (lf 123709622460577) (lf 123709622460577)) (lf 3506533)) (node (node (lf 8043492070650799079562) (lf 9150566955237920948296) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 98530627489893313900199942) (lf 891817184522125332) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 136904835915977) (lf 123154362794028)) (node (node (lf 15235080355) (lf 7453115184498247565320) (lf 15235080355) (lf 15235080355)) (node (lf 12248998395249496195084) (lf 6272631660065350516762) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 136905775456473) (lf 136348770959460))) (node (node (node (lf 900799099506311300) (lf 954873077803057196) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1499315) (lf 1071957875511640072) (lf 1499315) (lf 1499315)) (node (lf 52232909840411) (lf 999917876343980080) (lf 52232909840411) (lf 52232909840411)) (lf 3342661)) (node (node (lf 1204243) (lf 1035927976699265078) (lf 1204243) (lf 1204243)) (node (lf 4228309039) (lf 972881982512414732) (lf 4228309039) (lf 4228309039)) (lf 13134604255219359170596) (lf 3424633)) (node (node (lf 88521223397517) (lf 1035947767908483148) (lf 88521223397517) (lf 88521223397517)) (node (lf 57729259986953) (lf 1044957166320730132) (lf 57729259986953) (lf 57729259986953)) (lf 909359) (lf 1035927978913873974)) (node (node (lf 1035923583015338118) (lf 999873890375335944) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966989007) (lf 891813892027105312) (lf 14966989007) (lf 14966989007)) (lf 3449251) (lf 7822239228152575868956)))) (node (node (node (node (lf 548883) (lf 9150485866255372320796) (lf 548883) (lf 548883)) (node (lf 10994520702000933650442) (lf 828747002958528520) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 123159329751184) (lf 7010555471708161441828) (lf 123159329751184) (lf 123159329751184)) (lf 3326231)) (node (node (lf 702640716170477700) (lf 136347495612460) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11437512784544503578646) (lf 8560226073697495678984) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241820749) (lf 118761215950928) (lf 6241820749) (lf 6241820749)) (lf 3391829)) (node (node (lf 47832446984211) (lf 102261292974138) (lf 47832446984211) (lf 47832446984211)) (node (lf 5570617411) (lf 855768595756695572) (lf 5570617411) (lf 5570617411)) (lf 131407143526599) (lf 9060401163)) (node (node (lf 14966595743) (lf 1035947767908483158) (lf 14966595743) (lf 14966595743)) (node (lf 128106595131529) (lf 7231916392896497319958) (lf 128106595131529) (lf 128106595131529)) (lf 2023651) (lf 126450682920971))) (node (node (node (lf 1597603) (lf 85768618557468) (lf 1597603) (lf 1597603)) (node (lf 3288719399) (lf 6125057697579801018376) (lf 3288719399) (lf 3288719399)) (node (lf 12544308438262509879364) (lf 8560081975002093977638) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3260711)) (node (node (lf 1302663) (lf 900819986133090358) (lf 1302663) (lf 1302663)) (node (lf 135801968320663) (lf 909804095509004300) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008928926708908190) (lf 8560226106682844512324) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3277151)) (node (node (lf 85231410240267290920763402) (lf 1035937872303718472) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111478853827) (lf 936839987327189012) (lf 117111478853827) (lf 117111478853827)) (lf 7047274597) (lf 1116978478823964700)) (node (node (lf 1335331) (lf 1117019159478976612) (lf 1335331) (lf 1335331)) (node (lf 12175256455500754599946) (lf 7674728322658879438870) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 974935) (lf 136348770959446))) (node (node (node (lf 319495) (lf 100062269456428) (lf 319495) (lf 319495)) (node (lf 12819226791) (lf 828759097586614280) (lf 12819226791) (lf 12819226791)) (node (lf 123709622493385) (lf 1044953871946678310) (lf 123709622493385) (lf 123709622493385)) (lf 3506487)) (node (node (lf 5436219409) (lf 9150539923744552026166) (lf 5436219409) (lf 5436219409)) (node (lf 105015911211163) (lf 6493947545257412608012) (lf 105015911211163) (lf 105015911211163)) (node (lf 1013431976446263456) (lf 1044957173837004894) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3457383)) (node (node (lf 18143888236565) (lf 116554004594764) (lf 18143888236565) (lf 18143888236565)) (node (lf 127007486189767) (lf 909834881834975252) (lf 127007486189767) (lf 127007486189767)) (lf 16644907208) (lf 136348770959404)) (node (node (lf 1351717) (lf 693629111150739464) (lf 1351717) (lf 1351717)) (node (lf 5436465227) (lf 828753601236353050) (lf 5436465227) (lf 5436465227)) (lf 1121531562716496056) (lf 900805692213264412))) (node (node (node (lf 109960827576452) (lf 109957874253868) (lf 109960827576452) (lf 109960827576452)) (node (lf 12550856883) (lf 7305793433487435923464) (lf 12550856883) (lf 12550856883)) (node (lf 12765561280206010400794) (lf 882809992917844030) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3260743)) (node (node (lf 3422740499) (lf 7822320309438543102010) (lf 3422740499) (lf 3422740499)) (node (lf 12819325103) (lf 693636807732150292) (lf 12819325103) (lf 12819325103)) (lf 61029942616135) (lf 3539321)) (node (node (lf 10537353356) (lf 1117015860944044108) (lf 10537353356) (lf 10537353356)) (node (lf 57729796874249) (lf 6051252714582900473878) (lf 57729796874249) (lf 57729796874249)) (lf 7449944145) (lf 954865384644313146)) (node (node (lf 3288653861) (lf 6124994647185017716744) (lf 3288653861) (lf 3288653861)) (node (lf 16040714443) (lf 8560145022098342395936) (lf 16040714443) (lf 16040714443)) (lf 3383707) (lf 9150404801462079504412)))) (node (node (node (node (lf 1138821) (lf 1008892084881031196) (lf 1138821) (lf 1138821)) (node (lf 837765199679471754) (lf 7674539163777948139528) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5839167571) (lf 8560081973902582349860) (lf 5839167571) (lf 5839167571)) (lf 3195163)) (node (node (lf 85771370446980) (lf 123152013983788) (lf 85771370446980) (lf 85771370446980)) (node (lf 105015777091763) (lf 8560289124092278980616) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332690034775) (lf 127557845844072) (lf 53332690034775) (lf 53332690034775)) (lf 3539285)) (node (node (lf 86871553228934) (lf 8486484160886587736122) (lf 86871553228934) (lf 86871553228934)) (node (lf 14161584323) (lf 999883785980035092) (lf 14161584323) (lf 14161584323)) (lf 135805726941351) (lf 819740903148535836)) (node (node (lf 12819095703) (lf 1117015860944044118) (lf 12819095703) (lf 12819095703)) (node (lf 128107668906121) (lf 855785094336987158) (lf 128107668906121) (lf 128107668906121)) (lf 1859763) (lf 116557293060180))) (node (node (node (lf 4630585349) (lf 8486484144393913319452) (lf 4630585349) (lf 4630585349)) (node (lf 4228243499) (lf 972867688592605192) (lf 4228243499) (lf 4228243499)) (node (lf 12544308438262509764628) (lf 909828290939273254) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3522857)) (node (node (lf 1695903) (lf 8265042165009354391606) (lf 1695903) (lf 1695903)) (node (lf 9076626847213796245654) (lf 1044912086343385100) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843297) (lf 8781560015069509140550) (lf 1843297) (lf 1843297)) (lf 3440993)) (node (node (lf 102815008792731) (lf 954873078876897352) (lf 102815008792731) (lf 102815008792731)) (node (lf 109964384813188) (lf 118759067353108) (lf 109964384813188) (lf 109964384813188)) (lf 8121032807) (lf 109955994976263)) (node (node (lf 3422871587) (lf 101164465954828) (lf 3422871587) (lf 3422871587)) (node (lf 44535388921869) (lf 8560181045397803286550) (lf 44535388921869) (lf 44535388921869)) (lf 16712130791) (lf 1035951068658057312))) (node (node (node (lf 1368199) (lf 954865381221548076) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 855785093397463048) (lf 1450033) (lf 1450033)) (node (lf 1117015867454554312) (lf 855785096081817648) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3506491)) (node (node (lf 14026940557) (lf 1116992771199778870) (lf 14026940557) (lf 14026940557)) (node (lf 102816283967642) (lf 972867688861040652) (lf 102816283967642) (lf 102816283967642)) (lf 6778806339) (lf 3441009)) (node (node (lf 33537319477269) (lf 1035944469373550668) (lf 33537319477269) (lf 33537319477269)) (node (lf 1035941177416278150) (lf 118760543928340) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1663147) (lf 100064618446902)) (node (node (lf 3691307043) (lf 792708304429285384) (lf 3691307043) (lf 3691307043)) (node (lf 5302214727) (lf 972881983451938842) (lf 5302214727) (lf 5302214727)) (lf 7449862207) (lf 981870486713892892))) (node (node (node (lf 352267) (lf 119852807847980) (lf 352267) (lf 352267)) (node (lf 12550824083) (lf 8191237149027105013768) (lf 12550824083) (lf 12550824083)) (node (lf 122610245001371) (lf 118760007991358) (lf 122610245001371) (lf 122610245001371)) (lf 3162443)) (node (node (lf 14161207443) (lf 8486403096093294919738) (lf 14161207443) (lf 14161207443)) (node (lf 12819308705) (lf 792716001010696212) (lf 12819308705) (lf 12819308705)) (lf 61029808136231) (lf 3391869)) (node (node (lf 2214846487) (lf 1008922871206690900) (lf 2214846487) (lf 2214846487)) (node (lf 110514274869385) (lf 7305631311597431685142) (lf 110514274869385) (lf 110514274869385)) (lf 202317522337872) (lf 981886982677020730)) (node (node (lf 7046832167) (lf 7010438362724686807048) (lf 7046832167) (lf 7046832167)) (node (lf 1712209) (lf 972891879459389472) (lf 1712209) (lf 1712209)) (lf 3260685) (lf 837755298369716252)))) (node (node (node (node (lf 1204359) (lf 954848888681562140) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 6493974564656153624584) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 999917875538673700) (lf 14698586323) (lf 14698586323)) (lf 3490077)) (node (node (lf 1187979) (lf 136347495727148) (lf 1187979) (lf 1187979)) (node (lf 135802505339063) (lf 738667307118788620) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510338127) (lf 1071984267011932264) (lf 6510338127) (lf 6510338127)) (lf 3359067)) (node (node (lf 2214780949) (lf 9150593969139103825978) (lf 2214780949) (lf 2214780949)) (node (lf 15235342531) (lf 882793492458504212) (lf 15235342531) (lf 15235342531)) (lf 9076870068535266394278) (lf 85770967285788)) (node (node (lf 6509830173) (lf 1008926170010091610) (lf 6509830173) (lf 6509830173)) (node (lf 8560262138234951729288) (lf 118759605059606) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 958565) (lf 1117009263874179083))) (node (node (node (lf 11074084997) (lf 1035913683048103964) (lf 11074084997) (lf 11074084997)) (node (lf 7449600047) (lf 828753600028393480) (lf 7449600047) (lf 7449600047)) (node (lf 14295908548) (lf 1044936279760633894) (lf 14295908548) (lf 14295908548)) (lf 3326251)) (node (node (lf 1140957193) (lf 981884780365316150) (lf 1140957193) (lf 1140957193)) (node (lf 16711622839) (lf 6493929530858903093260) (lf 16711622839) (lf 16711622839)) (node (lf 1585320401323032608) (lf 8781587036667273412678) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3539297)) (node (node (lf 120409073885339) (lf 1117002666804428872) (lf 120409073885339) (lf 120409073885339)) (node (lf 1630279) (lf 108863999754260) (lf 1630279) (lf 1630279)) (lf 8121032805) (lf 116553870049291)) (node (node (lf 12013838499) (lf 855771897982861344) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 999917874599149590) (lf 44535388872717) (lf 44535388872717)) (lf 2039929) (lf 1117015860944044043))) (node (node (node (lf 139273) (lf 102261292744748) (lf 139273) (lf 139273)) (node (lf 3288702993) (lf 936849886690279432) (lf 3288702993) (lf 3288702993)) (node (lf 136354476007624) (lf 1071957878195994672) (lf 136354476007624) (lf 136354476007624)) (lf 3350935)) (node (node (lf 11879587985) (lf 9150566945342316298294) (lf 11879587985) (lf 11879587985)) (node (lf 1423171021246398492) (lf 7010555458514021908492) (lf 1423171021246398492) (lf 1423171021246398492)) (lf 1859779) (lf 3359091)) (node (node (lf 85837127663781805736280084) (lf 126450683002956) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259987013) (lf 1044946171204288532) (lf 57729259987013) (lf 57729259987013)) (lf 130857051963562) (lf 100061329932299)) (node (node (lf 127005338427555) (lf 891787497707831304) (lf 127005338427555) (lf 127005338427555)) (node (lf 7449731143) (lf 6494001599448057430048) (lf 7449731143) (lf 7449731143)) (lf 3195139) (lf 1116978477548273692))) (node (node (node (lf 1400971) (lf 981901273039798316) (lf 1400971) (lf 1400971)) (node (lf 1458340) (lf 972886380290555912) (lf 1458340) (lf 1458340)) (node (lf 120410617757850) (lf 909834889216999492) (lf 120410617757850) (lf 120410617757850)) (lf 3391821)) (node (node (lf 5704425491) (lf 1008908577555447866) (lf 5704425491) (lf 5704425491)) (node (lf 12752191664) (lf 936831191234035732) (lf 12752191664) (lf 12752191664)) (lf 128108608643271) (lf 3506557)) (node (node (lf 4228112411) (lf 8265123246295321624660) (lf 4228112411) (lf 4228112411)) (node (lf 128107668906183) (lf 6493992586751244533782) (lf 128107668906183) (lf 128107668906183)) (lf 958547) (lf 1116994971498381370)) (node (node (lf 7046733833) (lf 7674521149379438624776) (lf 7046733833) (lf 7046733833)) (node (lf 6510223433) (lf 6494001601647080685604) (lf 6510223433) (lf 6510223433)) (lf 3244303) (lf 8486340029205837201436))))) (node (node (node (node (node (lf 286731) (lf 8043681221830785957916) (lf 286731) (lf 286731)) (node (lf 32438747504683) (lf 6051225685288554807304) (lf 32438747504683) (lf 32438747504683)) (node (lf 123159329751240) (lf 6494019616045590200356) (lf 123159329751240) (lf 123159329751240)) (lf 3227927)) (node (node (lf 81000833945388945089052676) (lf 123151745466412) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 65424633159703) (lf 8191264170624869285896) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321749) (lf 1071965575314260038) (lf 6510321749) (lf 6510321749)) (lf 3244369)) (node (node (lf 3691241495) (lf 954865382295502906) (lf 3691241495) (lf 3691241495)) (node (lf 4765294659) (lf 747682203089190932) (lf 4765294659) (lf 4765294659)) (lf 135805324288199) (lf 3441023)) (node (node (lf 10805829787) (lf 1117009263874310228) (lf 10805829787) (lf 10805829787)) (node (lf 114912455598217) (lf 8560036930209727168534) (lf 114912455598217) (lf 114912455598217)) (lf 811059) (lf 116557292929100))) (node (node (node (lf 1597579) (lf 9150539909450900865052) (lf 1597579) (lf 1597579)) (node (lf 11068316686594672459788) (lf 972865489569316872) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1744981) (lf 828759099599880230) (lf 1744981) (lf 1744981)) (lf 3326241)) (node (node (lf 1302667) (lf 8043618185729653817398) (lf 1302667) (lf 1302667)) (node (lf 105015642742935) (lf 855760899175251980) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025195727) (lf 7674737355146901635140) (lf 123710025195727) (lf 123710025195727)) (lf 3162463)) (node (node (lf 153933775552520) (lf 981894675969966152) (lf 153933775552520) (lf 153933775552520)) (node (lf 55531042021381) (lf 999889283538255892) (lf 55531042021381) (lf 55531042021381)) (lf 1908841) (lf 1035913683047514123)) (node (node (lf 15100813469) (lf 9150621008329054142554) (lf 15100813469) (lf 15100813469)) (node (lf 99739700883462732043010058) (lf 972881983183503382) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8121147479) (lf 126452897726550))) (node (node (node (lf 1105927) (lf 100060658843692) (lf 1105927) (lf 1105927)) (node (lf 11745452199) (lf 7305676339897124077576) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856248672326) (lf 8191246172719034187814) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3359031)) (node (node (lf 5435957257) (lf 8265096208204882935862) (lf 5435957257) (lf 5435957257)) (node (lf 11584834534455804051482) (lf 8191029985643268849676) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123709958062288) (lf 1044953874765250640) (lf 123709958062288) (lf 123709958062288)) (lf 3539301)) (node (node (lf 8043618172539944263818) (lf 1008916274405441608) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 98531217785703672605851654) (lf 118760006991892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16644907238) (lf 6711246859)) (node (node (lf 12013887651) (lf 7674476113383164837896) (lf 12013887651) (lf 12013887651)) (node (lf 12249052440094493458444) (lf 6493992588950267789338) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 136904835801273) (lf 1117019159478976523))) (node (node (node (lf 900799099506311300) (lf 109956934729772) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1532083) (lf 7305766411889671651336) (lf 1532083) (lf 1532083)) (node (lf 12765570287955625001034) (lf 1044953872617766960) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3162439)) (node (node (lf 1543675923) (lf 1116992771199893558) (lf 1543675923) (lf 1543675923)) (node (lf 4228309023) (lf 7674737324360576057356) (lf 4228309023) (lf 4228309023)) (lf 107598678058756990325784612) (lf 3449251)) (node (node (lf 87971467575436) (lf 1117012562409111628) (lf 87971467575436) (lf 87971467575436)) (node (lf 57729796874309) (lf 6051225692985136201750) (lf 57729796874309) (lf 57729796874309)) (lf 16040911055) (lf 1035927976698888203)) (node (node (lf 1035927981061849222) (lf 1044909887320129544) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040730831) (lf 118759605141536) (lf 16040730831) (lf 16040730831)) (lf 3482023) (lf 8043600157037493141532)))) (node (node (node (node (lf 548899) (lf 954848888547278876) (lf 548899) (lf 548899)) (node (lf 102816082649251) (lf 7010456377123196321800) (lf 102816082649251) (lf 102816082649251)) (node (lf 1008921229322158224) (lf 7305703376888051138596) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3490073)) (node (node (lf 702640716170477700) (lf 1008926169741606956) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11437512780695877238806) (lf 999917873659625480) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241820701) (lf 999913478834339920) (lf 6241820701) (lf 6241820701)) (lf 3424597)) (node (node (lf 84023517546408279781031942) (lf 1035930175722405946) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 6644359235) (lf 891797393312530452) (lf 6644359235) (lf 6644359235)) (lf 131407143526567) (lf 123154362793995)) (node (node (lf 10671579287) (lf 1117012562409111638) (lf 10671579287) (lf 10671579287)) (node (lf 128107668971721) (lf 972874286601994262) (lf 128107668971721) (lf 128107668971721)) (lf 2023635) (lf 136347495530507))) (node (node (node (lf 7158066364012550996100) (lf 1116978477548617756) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228259887) (lf 6272631650169745866760) (lf 4228259887) (lf 4228259887)) (node (lf 12544308438262509879316) (lf 855785095410728998) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3309863)) (node (node (lf 1433735) (lf 7822320307239519846454) (lf 1433735) (lf 1433735)) (node (lf 7010591510958326464662) (lf 936825693675880460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123160269373598) (lf 1044953873959944260) (lf 123160269373598) (lf 123160269373598)) (lf 3318163)) (node (node (lf 85232590831888008332066826) (lf 1117002666804346952) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111478853765) (lf 118758396182548) (lf 117111478853765) (lf 117111478853765)) (lf 8121032807) (lf 100064618266668)) (node (node (lf 2617548835) (lf 74774642589704) (lf 2617548835) (lf 2617548835)) (node (lf 14698537163) (lf 8560172038198548529174) (lf 14698537163) (lf 14698537163)) (lf 974903) (lf 1035947767908483083))) (node (node (node (lf 581639) (lf 1116992771199516716) (lf 581639) (lf 581639)) (node (lf 16040452263) (lf 7305703361494888349704) (lf 16040452263) (lf 16040452263)) (node (lf 136904298930389) (lf 8560289140584953397286) (lf 136904298930389) (lf 136904298930389)) (lf 3522871)) (node (node (lf 9731940489) (lf 981884780365398070) (lf 9731940489) (lf 9731940489)) (node (lf 104466155454634) (lf 6493974566855176880140) (lf 104466155454634) (lf 104466155454634)) (node (lf 123709555343520) (lf 1071984269159415912) (lf 123709555343520) (lf 123709555343520)) (lf 3285391)) (node (node (lf 18143888236557) (lf 981901273039798348) (lf 18143888236557) (lf 18143888236557)) (node (lf 927851487757353094) (lf 936856480001851412) (lf 927851487757353094) (lf 927851487757353094)) (lf 1958091) (lf 837769595577647158)) (node (node (lf 6778363941) (lf 720650709317615624) (lf 6778363941) (lf 6778363941)) (node (lf 5436465223) (lf 6494019610548032061466) (lf 5436465223) (lf 5436465223)) (lf 958557) (lf 85767007600668))) (node (node (node (lf 1138699) (lf 1117002666804314156) (lf 1138699) (lf 1138699)) (node (lf 12282388643) (lf 7453367386077380771848) (lf 12282388643) (lf 12282388643)) (node (lf 12765570287405265141786) (lf 891817192172601406) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3293511)) (node (node (lf 5570224147) (lf 900822185827434554) (lf 5570224147) (lf 5570224147)) (node (lf 12819325087) (lf 738672804676943892) (lf 12819325087) (lf 12819325087)) (lf 61029942616103) (lf 3187075)) (node (node (lf 10738704524) (lf 126450683117644) (lf 10738704524) (lf 10738704524)) (node (lf 12101532530700077006856) (lf 6493974572352735019030) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 7449944113) (lf 954865381221548043)) (node (node (lf 2617548809) (lf 6272568599774962565128) (lf 2617548809) (lf 2617548809)) (node (lf 14966972615) (lf 8560172043696106668064) (lf 14966972615) (lf 14966972615)) (lf 3178765) (lf 7379535384781250838556)))) (node (node (node (node (lf 1204357) (lf 85768618475548) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 8191047997842755108872) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 855785095276511268) (lf 6107603027) (lf 6107603027)) (lf 3277083)) (node (node (lf 253969) (lf 1035951066443415596) (lf 253969) (lf 253969)) (node (lf 101717107957927) (lf 675616911396077580) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510338139) (lf 130856380727406) (lf 6510338139) (lf 6510338139)) (lf 3359063)) (node (node (lf 100065692762246) (lf 9150566947541339553850) (lf 100065692762246) (lf 100065692762246)) (node (lf 15235326147) (lf 738678302235164692) (lf 15235326147) (lf 15235326147)) (lf 131407143297191) (lf 837755301926486044)) (node (node (lf 14966579351) (lf 126450683117654) (lf 14966579351) (lf 14966579351)) (node (lf 8560262142083443769540) (lf 882806692101259286) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1728691) (lf 1035944471588290644))) (node (node (node (lf 1409392645) (lf 9150566931048665137180) (lf 1409392645) (lf 1409392645)) (node (lf 7449468971) (lf 8560027915313891016712) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530437) (lf 936849888703545382) (lf 119311307530437) (lf 119311307530437)) (lf 3195179)) (node (node (lf 1695919) (lf 900819987743703094) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651826838) (lf 1071933684510261260) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332689952801) (lf 972891882009526342) (lf 53332689952801) (lf 53332689952801)) (lf 3473761)) (node (node (lf 120407194837147) (lf 9150539933640156676168) (lf 120407194837147) (lf 120407194837147)) (node (lf 954873085387358340) (lf 999895880608120852) (lf 954873085387358340) (lf 954873085387358340)) (lf 7047274569) (lf 109955994976267)) (node (node (lf 6644097059) (lf 114357061681172) (lf 6644097059) (lf 6644097059)) (node (lf 42336231399437) (lf 7674755344256643710998) (lf 42336231399437) (lf 42336231399437)) (lf 16712130743) (lf 1035951066443415563))) (node (node (node (lf 1630343) (lf 102260353220652) (lf 1630343) (lf 1630343)) (node (lf 3288719405) (lf 882806691161735176) (lf 3288719405) (lf 3288719405)) (node (lf 123159866671304) (lf 891813893100847152) (lf 123159866671304) (lf 123159866671304)) (lf 3522875)) (node (node (lf 10805715081) (lf 8265123229802647207990) (lf 10805715081) (lf 10805715081)) (node (lf 4094124077) (lf 828753600296828940) (lf 4094124077) (lf 4094124077)) (lf 6778806307) (lf 3457393)) (node (node (lf 33537319477261) (lf 1117009263874179148) (lf 33537319477261) (lf 33537319477261)) (node (lf 1035941177349128326) (lf 999907975236206612) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16040878251) (lf 954863185621057590)) (node (node (lf 6912532515) (lf 101164196724744) (lf 6912532515) (lf 6912532515)) (node (lf 6375989323) (lf 8191210137324945391642) (lf 6375989323) (lf 6375989323)) (lf 210014640652382) (lf 1008892084880769052))) (node (node (node (lf 614411) (lf 123151745384492) (lf 614411) (lf 614411)) (node (lf 12416606373) (lf 8560172030501967134728) (lf 12416606373) (lf 12416606373)) (node (lf 122060489244874) (lf 999903583229689918) (lf 122060489244874) (lf 122060489244874)) (lf 3195211)) (node (node (lf 12013756563) (lf 9150485882748046737466) (lf 12013756563) (lf 12013756563)) (node (lf 12819243169) (lf 101165136265236) (lf 12819243169) (lf 12819243169)) (lf 65427854647335) (lf 3416479)) (node (node (lf 4228128799) (lf 116554944135252) (lf 4228128799) (lf 4228128799)) (node (lf 119311039013063) (lf 972865490508840982) (lf 119311039013063) (lf 119311039013063)) (lf 202317522337840) (lf 1008908580172857402)) (node (node (lf 7046750217) (lf 7231799291609604079624) (lf 7046750217) (lf 7046750217)) (node (lf 5436465225) (lf 999917875270238240) (lf 5436465225) (lf 5436465225)) (lf 3326221) (lf 8043618171436002656284)))) (node (node (node (node (lf 1335431) (lf 8043735265026314502172) (lf 1335431) (lf 1335431)) (node (lf 33538393350157) (lf 828750301493461000) (lf 33538393350157) (lf 33538393350157)) (node (lf 14295916739) (lf 1044953871812460580) (lf 14295916739) (lf 14295916739)) (lf 3522845)) (node (node (lf 1187975) (lf 1117019159478976556) (lf 1187975) (lf 1187975)) (node (lf 101717107859607) (lf 747674506507747340) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338079) (lf 972886383914434622) (lf 6510338079) (lf 6510338079)) (lf 3391835)) (node (node (lf 1543675913) (lf 1035930175722520634) (lf 1543675913) (lf 1543675913)) (node (lf 14161633475) (lf 891800691847462932) (lf 14161633475) (lf 14161633475)) (lf 8781695141208057757862) (lf 85767007469579)) (node (node (lf 10625756950164884652048) (lf 8486511200076538052698) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8560262142083443769480) (lf 999900282413105174) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 958549) (lf 1117009265149542484))) (node (node (node (lf 13221568645) (lf 1116978477548732444) (lf 13221568645) (lf 13221568645)) (node (lf 11879702699) (lf 7305658325498614562824) (lf 11879702699) (lf 11879702699)) (node (lf 14497259716) (lf 1071957877524906022) (lf 14497259716) (lf 14497259716)) (lf 3391789)) (node (node (lf 2214731789) (lf 1008906378532192310) (lf 2214731789) (lf 2214731789)) (node (lf 16711622839) (lf 828744804203675660) (lf 16711622839) (lf 16711622839)) (node (lf 123710025179345) (lf 1044953874094161990) (lf 123710025179345) (lf 123710025179345)) (lf 3375461)) (node (node (lf 120409073901723) (lf 8265123239698251857992) (lf 120409073901723) (lf 120409073901723)) (node (lf 47834058006599) (lf 114361557975060) (lf 47834058006599) (lf 47834058006599)) (lf 8121032777) (lf 116557561364524)) (node (node (lf 15235063971) (lf 630578715964833800) (lf 15235063971) (lf 15235063971)) (node (lf 51132727140365) (lf 1044953870872936470) (lf 51132727140365) (lf 51132727140365)) (lf 1693419988264583272) (lf 126450683117579))) (node (node (node (lf 4899086345) (lf 1035930175722176556) (lf 4899086345) (lf 4899086345)) (node (lf 11879694480) (lf 118759604944904) (lf 11879694480) (lf 11879694480)) (node (lf 1117015867454554312) (lf 7305766433879904206896) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3547567)) (node (node (lf 14027071633) (lf 1008906378800791606) (lf 14027071633) (lf 14027071633)) (node (lf 1564735) (lf 7231916387398939181068) (lf 1564735) (lf 1564735)) (lf 1859747) (lf 3252619)) (node (node (lf 85837127663781805736280076) (lf 136347495612492) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 40136939708425) (lf 1044949469739221012) (lf 40136939708425) (lf 40136939708425)) (lf 1957999) (lf 1008906381149601846)) (node (node (lf 127005875298467) (lf 909801896485748744) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 828753601639006240) (lf 7449862223) (lf 7449862223)) (lf 3227907) (lf 6863008536317934354460))) (node (node (node (lf 1663115) (lf 1008922871206674476) (lf 1663115) (lf 1663115)) (node (lf 1507492) (lf 8191246156226359771144) (lf 1507492) (lf 1507492)) (node (lf 6510321755) (lf 999906881764573252) (lf 6510321755) (lf 6510321755)) (lf 3457357)) (node (node (lf 5704491029) (lf 102261292892218) (lf 5704491029) (lf 5704491029)) (node (lf 12752191648) (lf 118757322309652) (lf 12752191648) (lf 12752191648)) (lf 128108608643239) (lf 3539325)) (node (node (lf 6375596059) (lf 9150566961834990714964) (lf 6375596059) (lf 6375596059)) (node (lf 119310502125705) (lf 6494001593950499291158) (lf 119310502125705) (lf 119310502125705)) (lf 974947) (lf 109960223178824)) (node (node (lf 7046832137) (lf 972859992011096072) (lf 7046832137) (lf 7046832137)) (node (lf 5436416017) (lf 828753601907441700) (lf 5436416017) (lf 5436416017)) (lf 3260687) (lf 9150422815860589019164))))))
set_option maxRecDepth 524288 in
private def p22531 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10c62cf8430886b167c21a44338b3e10ca217c59f085d083603a820c875b01dc1d6442d8b3e10b2274c59d09d1138e2ce84e289cb167427246bb8dce1b2a34cc6e70d31192e373864a8d731b9c361467d8dee1bca33ac6f70cf918fe37b863e80231b7c00846058dbe18122fcc6ef0bf1197e37786748caf197c32b46358cbe18d230fc65f0c3d184632f86108d5f1aec35c46a58d761a92349c6bb0d251a0635d86808c3b1aec30e46898db21b3233fc6d90cfd19ce36c86728b171c0c2c5465d8cba1a22332c65d0cc90b7635782dc8d5b1b3c35645dd8de21772331c6f10cc5174e37f85d28deb1bf42e946f38dea174a36ec6f30ba5196637d85d28bbf1be42e9458b8dba162a16ec65905b900462ef80108bbb17740084dc5858a05f411a82e8825b05cc0964dab87c636aa6c1c0551b05348603e8d20876301fc1d8409580f20252048c0790121078e02a81e283d701540f541e780aa079a0f2c05503c907a602a81e8842b01f410a4cf380fa33ca1a8c05706a1046e029811a80d70144035409380f2024a08ac0530229019e028806699b701ec66d414580f605120a1c07b02850d4e02b835286ab015c1aa4d0b8632342a67ec03d19f9340606d8d0080cb00fc032411780a6045a096c07301d2053409644dd89ba00ba6e1c0d1011f01e4047411380a606240894dc1831a13040d5435780ae0d5a32dc6af0cb5221624c88848cf7197433d46138dde184a6dfc07b032636ba6dec24104bd36ee0c480b89b7306e40e845ff81420294259409b8bfe026a6b6c03b00a235b26dbc03d1a0936d601e8d1a9b670e040334db181c20f8c05c4daf81c235961f280b880c7007c00c80629a93359404441138226005c6a4406d807e01b26d6c0750c0d178e02480770bc636526d5c05506f2142c1aa4da986160eb26d3c0e11b4919de37886769b4b01f411f80b89b47015412080b89b430da42004d9b82fa01cc6cd4d9f814a367605b825e9b3703ac14286069b3300cc0444d95879a01241858d949b2f01246cac363068d180e301809a9b270284059825e9b23066c18045f98bf2026a6a8c011013635442ee463b8d5e18ea6c7c053032e0452338c65d0ce135966b2809a8bf717ec04d4d5b858a026c6ad812c9abf06e46af4d8d88fe106c24a84688daf015436b4d8b9afe080431986e89aff166c6bf46538dee194a6c4c2bb0565361e344865d0bed023603c80d3011936160e6827c9b0709040f145c18b8236062e986e30dee1bd2319c6d90c6518b6316819e8b87166c20b84810b8517a62f486928daf090436b4411882212ea6bfc5a30b811a7e37b869e8dcb1b9c37246018c02026a34dc69b0d761c2a346c6f70d1935f60d383009af716b424c85da9af306441784d778a5633c26bac26305c20b1a6b9c3e70171356602981951ab1346601e8d189ae306cc27a81da8c571b7c3154d6f832a0a6c08cc053023135b606780628c0f012c04d8607021d194638186509ad702d417845f18de217c267ac5db0e03174c67a87009ad3337c35f408d8082023231bc6f10c6d359e0d383029acb17e437785ee8bc719c404d85e30c0517f62fe809a8cd71b7c335462f8c5e1abc3374d638616110c1a54d01807a34026b0c07f07c202e2303c6070dbe17f26afc24d00aa0a640f146178d9e185a30ac6f10c2935761f584b28ccf1bbc3334d5b8c2a354637885fa8c5b026c6a88620828f01ec0a346098c121b3c31645e18bc218ba6acc29b0225355e069825e9aab18bc04d85e10c01354e1c58068829301ec07881489aa31bbc2fc4d4f8142028c1784d4d80aa093436bc1b903c501a602880688bcf179c36b4d4b8b46176467085be870f00fc1c34d4981ae018a672c07b0291193e2d18ce48bd717ac3274d47838607142cc4d4583a60a2a2e1c42f0d26170c2f4c5e90dd5350e245819d09753506095815c8bdb1b842f687011a7f168c2ed4d3d84ca09ea69dc5b7057e172a69cc1bb1a6f01040e84d358b5e176a323c7030c8d34ce05b84b09a6312e4697c68d0dee1aca696c59b0b8534ae085828c8d1f1b9c347460f8bd2183a32ac6a50d76195234ec7030d3934a60d384ce8bcb1794325828c9a4f1a2c34bc7030d2d34962d98d2382161122690c24904291b4638087030da1347e2df86b58972104637286e70d69101e20380a5082134762cf8415085906f60de81bb05a9346e02880d900c53466028839500d1345e05280b503550d3e02b834e9a2b19b4689c6cf0c1113f627e85070b3134462ce84e91a1f174c36186e70df134360de81bf0b31342e02b83e9069d34261f980b89a0f063425645cd8b6a1732682c0d71a070144031406581ae01441c580648d4f1bbc3534d0180a20e4c0334cff8a9a15242da859899fb014406c806699f701441c6806699ef09142b544af80fe0c4c67b44ab895e02d42554cf980a20f8c1bd8350870f014406d838700c933de1f083b099eb1c0c3794cf383820852678c59b0b821394677c6e30d831bdc3604ced8442190e2e986430db21bea675c47f08d133a620184050171339e2cd85a30a421494293855f19cb1704671c5d919c31b8466fc7030e0133762cd85a70b85336e07c814499b3164c2c785210a36093c0f14cd78b3616a42e1441f883e10840174cd588fe125420d8466878712241e14cd383b208022dfc59b0b7d) (ReplayFast.packedGroup 6 0x2b340e88ad2959b086c10b8adc95972b340e88aca959b01e403d821b042e2b32569cad3043230325e1c59b0f591ec605480a7013a097c17883008f5b3604696477d834e05aa3b5c6e51c0110be20b842e8e9b01fc03d8bc28e5b16cc69544138efa393c3a68b670e5a04ac3d8876b00fe01ec23d847d0f5a124c209841d0f3e2f1624785b3021603fc2248d27085d2b2e03c807d00f62b2c5e28219178d2f0e20e847c96cf01e403d816c940f005401281d08e9b005401281d11caa1d3404e8079002a01f403d8d031cb22b2c5e48b67178a281c10c82f305ea04845e14e59839e1f1227dc4fb0b31395e2f385749cab0b843b546ed851a1bb42df47018e021762729c5a91ca52b965a3815115c917962f287069ca70a3469686ed8bd61bb2728c49708d117a62f4842e9c9f008c053811a9c07380c2ef4e239c4610b22e0c59b0b81393612381c103c9392e1208e468393010c04841c7838e07242cc4e498d3e1acc25d4e4783720792206c4b101421032722c4c10961390e0ff8c3c9c830a9408d4e3f8b56176271ec0dd1c77062c05c4e3988f212ba71bc0dd1c6b063405c4e3387e20d52718c23f04bd38be1f1840a9c5b08fc715c1bb0429317e17c82f518bd38a629c84e919de16fa713c3b507662aa2712c5771c43179c3744e1787621572708c1f3153d160e0f98b828523037c0688aae85130a242c182909bf311941d34df78d5e1bd23e3c24d03c51efe07380eb15311ede022802e8f5f08ac0d8821704151ea61ee84ed068d1e660c780f102351e361668d208f0b034c048477985d609b4167476785c2335c67085da8e4f090c178471199be175a351c4d309c911b620a842e88d712646bd83c789761abc38543c58d1e1c1a037c46b08da1a0430e86a300de1c9c039807700e2057c0cd83c50e221edc26783f5078e1e32388c61d0e210f16351846d0c3a01c4037872700e605843408e1700de1c9c1e287c7089e03fc3cc47118d4601bc708872688db1a8c235846d0de91a8e037872709221e32236c59d0f7d11ae0378727078a1f1c16c8779086b0b041e4c26704f501be1e487b7078a1f1c236871100de10d21e4c3c90f5e01cc03b847f08d61a8c33f8df888db0f243d783c50f8e01cc03b846d0f6e11fc24b846b0d421a9434f86990e161acc25d819b0f52106c6bd8d2505be1d9c15f82fe88db0f143e383c90f5e01cc03b81a7089e1ea43cc85ad094211b4352870b0bb60b0416f82fe8e93107421c43c987921d246fb87b68e930f241e287c70f0a38843cc43c98e920f2470bcdf90f6d0f263a483c88f0b113c33a43c9878a1f1c03b80710f7e1e341e383c907f20c8c3c2879908a619d23a4c67f0f7e167470b8748886b069c16084cf09920c0c6d782fe8677388c21a43318662006c19d46598cb2179c2bd4e238d261bd270bce170cb13886246878c9c3b125c23f84ba8ceb107421d43c5878a1b8c6bf853d0f7d0f1634f867500ee0f143db8e210f32387421e832107861e32710c675090e37e66fc878c9c3f1a3436084e30b0a10b21e2c7bf0cea01dc038878d078a1e64246832307910f1634f867500ee01c470e843d08760c8422683c507f21e1270ec07300ee104c20e87af0f5211be250846e9c37107421e4e1984ce09f270bc2db05ae1c9c3bc8e1584ce04f4709c27b02d20bd41684e1180e601c40ce815e9c1f04f40b64e0d892611e2705c5390b7d382616f82d09c0f187437a4e05827a11e2235c49708d5380e347842e9c03168c6964dff883a11da236c48108d937f60cd84ca9bf7099c1674df980ee01c46fa4df789121e326fac3fb078d35e66c686a117af1b94696446d882e11b2124c249059a35e25d4c07901a202e25b5c31106e20d3a5b4cb6902f62ea25b4cb6b16d2060c5eb4b6b830205f40c28b6a975305fc0be8ba89be717c43344d65831a037c6b24d158096110c36c8d15021d0ba6300865b05d137c601d808e9bdf11cc66d4ded8486097a6f5c0f704ce050a6f4c0d919f700fc67d4de7866a0ce41c4843a9bcb0744134827a9b670c446d94de38286051c07c84769bc3097c05b840a9bbf0e440354cc5833212c2658c0e104bd137626f84dc8a27144c1e883db1961144e66283cf1965143628685130b31377623084b2863b0c7418d85989ab701d411a8d5a9bb70f8c1a84dd984ca09e26ebc3ef06ad37561e885f89ab335646e9c0171a053746122825e9b77014c6dd4dcf85de02e26d7c243033236ba6e6c1991a11372e18383449b9312342e94d0984a234226e3c3ef06a936ce1f7834e9b630ef40434da987c60d3a6d0c5c70a99366e01683349b3334340e84d978886043a6b8c26705a9358e27583569a9300f4681470389e21bfe18383468dfb065408c431781aa024218ac317062a166237dc04101211be60bf85f88def1bd435784b8856f171c2a542af855e164415b462f8c5e0d1a379c0711a91178e1ea85e28de3031c6d046ef80ee36a2373c2391b351b7e0278d708db30f5c6b146cf80ae36ca366c0571b611b2e1e78d968d8701c46cc44e78b3a139a044c0710111082e03a820a825f01cc097413380e604ca1a3c04f068d02160388084875301dc1d44345809e0d121a5c04f06950d260278348826301cc09841db809a076a087c04b021d0e9e03b83a6875701dc1d5408780e2021a1e1c3fb0785)) (q (ReplayFast.packedGroup 6 0x103c030805f050513de05880af0ad5111602b8051144228941ad8a228813015c02883f914da29ec1b38a8087f30ccc53b835b15190d064e3835b13810036030805f0682003414184c506b203be24980ee86670d8458f428380a21e5c4f040ef8882132a02fc341001a0d64058809f00a603bc02f828306c60d945818b5f081213140908b22850701441ac802100260ccc058809f00a6272c52b89e708862784204844f09ed017e1a084450b8e149c1ac800d01de0f6c058809f00aa014c02383f906c6102c57e8b2d136e060c221870d0f5635fc02f86e90506395a1fcc05101de003402989cb08861e2c1ac80b1013e014420583f913c12cfe54f89cf83e62a8a4d7c3590a99111629f84448e23131472f444580ae01444eb8b3d06c62cfa1a0c341088a1c440f98b348e230154597464f83e63162222c05113c50d0622283410a7f0d64220434180ae0d04641836319191116222800c89ef14fc3d544f399520dac65f44e786be0d94657444589260be426483591cbe1114273805300a2289c54489ff096e110c3d144e780a60d8c5fa8121177111161ac8e5f00ae11145d88cb6888b015c0288a7c888302c404f840a885f09540f98c00873717b46bf434180a2297a19bca85076e271a187c481085d0c360108013066d0a1e1ac845c836b16fc38886e0801b0034077c05700a201844ee400d80c20032076c6750965003602889e506b200341cd845d13c50036028805513a6014c4e589d70162011c5a589cf02ea278c25f89e10f2e295c1e7836106b6032c2e3800d0682110422280ed036a03bc03b807313be27340dbc4751a5506d6028805513a608e411689d905e62752077c1750c02178407740ed80a2278c4eb85c700aa274c4d781af036e03b435f86e109ce16fc3e040ef8216076a076c1b7036a162a006c05100aa274c02989cb135e011c38687ab05060a1c11c82850bfa181c335800d01da03bc1a584f709e62dd2143c051135e193a141c4f5047617f4335834b001a0c3c1868607050e0a0c5bac5bf0b161b825a5c4c113c52c7e1ae8a708a4719dc314451f8a46163428f4b1b80ae014c5ba811f163d115621b845487fb0ff43af4a5780ae01444f3836113b91a2e2d984150d1610c24edc05700a60144501836113f114de02b80510a6e0d0454047a780a2295a3cbc0570f2e0d8c1b48b4a8f2f015c02889dd06b6276a3c1c05300a22c6a1cdce810736171c7364105820e04146a847659be6021a3a9c11f16550e6e7408c4707ea015c028877f0ea611441cd8321058217242d085b519a239f4627876509e232623b2c7650f2e1ed43d38487082a042c737477f8b6e0afc2e447538ea6311c02b82c119a231441b18c848ea7015c02a80530ea61dfc16085c90b6a33443c18b85176613c45e0477f82161dfa5d8c05700a60d8c5d8812117e13a061608e809803015c02a8051147e30040fc8c289d0f07b40f78a50988f0b046234e858ebe07643da4c47988e3a0605880ad0962324a623ccd1188d2c6e57b8b1b13ae014c0288b71823a27ca58dc05315ee014450f4af7963604840918af696372c6c08f8b709cf7076c304810e99a302c405684b09983047c5cd4c47988e0b047424c5180a22982623c0ad016212c47438053188e0b0473d8e810eca1df43d34c4f80aa0b0461d4c47816202bc02b805509d615ac6608c4f188e13b46284cc199a233042778cc299a313c427a8cd09d0f171c1c78c8e9d0b397c6474e83990a13d464d4e8180ae015473fc5b509b2148273ec057190939ee2db85c89cf304f40b44e619cc234925f6c28517d939de090812315f939d650d81f5143939ce0fb81ff17b939c659c89d503ee2ca2737c4491a4e10b2736c0131bca09fa735c05700a601445cc8a5902422f92734c1f303de302a733c05500a6099415a4e6580ae014452c8e6383e6315a730c6970d61397e058809f081d39761ca806a9cb7340c00c81e29cb315642ad851a9cab063c08a4d53807e354a1a8c3f106a1393e2858e4697c72f8c0f98be09b03091c12f4d2b86260ec2611c0e902a204ba239c47319c930366a381e2980f11940994bfb82f603ac0874bcf8096060c3004bcb85ea0b3a5e4c23303b51e560c0810e8e4b1e5407f8724978f014c08a80230171009602a81e5004a02e25d6c6e30d82138a56ec26b04f92b4e0218094959b0bf412a857695971ae436a4ac18b6a1722345c68b148b1a5c2244a39891e03fc2364a2f839e13a2505c4130152029c04e82f104be0bf23d8c7b1158a0ecc56047b1876a0edc5d6477d82162e7a3a6c3fb0ded1d0e6fb84ba8e7f165c13d47339a22073413f47318d2610b238bc67d0e271b8c6bf44138582104c38b87330e622d9c38982d90b521df439f874d0e8612145e1477d85b2123c3be812b0b361dd23bec5a900fe01ec3a1847b09261d9a3bac5d30cae35d23a7c5a3178510e622684388e671ccc38bc2c108261ec43a78b670e2d1dc603c807b0ef91c5e38b82db0b52166c3ba8771091e1eb23bac5a90e9a1dd424282db1785281e2cd82e10c9d1ec600a80250f620be46828a07159602a401281e300fa01ec5e58bcf03e6282a503c0151a0a0be4054802503c601f45668a07145e291451c81f9184529160f781ed148928be054802503c601f45fd8c0703e628ba566c2f505f201e400a8025058a) (q (ReplayFast.packedGroup 6 0x39562d785d89c8b096c704422184b60882207c5af081d38fe1f584b084eb09d4167464f9872193c52f4e3d822a0aba717cbcb02dd355e11f8d5685a70b44169807d04e9388e03d807d05a509d61398275005d1d36244874c9c3f06941804e099c4a35fa703c5210a3a0fc41a74df78932350a3a1c19d0e851a6635086991a4937ce34c86a098af125c62b4df1891211fc4b14def9bde120c23f896c9bdf268424489669bcf269423f89a89b83128424b89949b6325a4241899c9aef12844c84d5b882234b26accd591036122441d4d598922122c4b64d479a8e122424588169a8f25a424888389a831074022843c9a2b34fc0948e088e631cc43624cbf864632fa687c417197d34261918e1e99e71204246848712c1338635c86a289e703642794cd183da2a7a660c4990bad169626985a51aed32fe2cf8e22996f042c34a8611024932ae0208094995309b417582d08c3f174c041861f02c520866548cab101e12244104cab891612444a84ca9891a121c2478814994f209c248895699330f842634c8d99de35fa389ce1f0e25321624c87429907343c2724c5f8b6a149262cc5ad094233d262bc4991315314616f85da989f15842978d4a988f0acc607c18f01e20512603c5390e2d3006703816297eb16ac2b085d697c72b942bb81ed09f1264e25089928b8703fc2e14bd5830e0c022f6c5ed1a592f26292851d0a8a0d3a5e2c5611c7d2f0637185be97770e3c1bb851e8ecf16bc3b34bb9808a379a295c17d1ab500862958020976739cc5f1440d87ca10325d8c1831a29178e06385e293b70fd44ed49af80f226ba29fc2d90a7d13ce1208e5a86670d9419944e789ce13ca5d6c17f180d2e160608db096ef03847174b75848638f25afc41517892d2e0c68e4488df106c2374b2d87b20eb2377c3d50ddd1b7e11b86de8db3013c36c4a3f838628fa58fc0450e2111061e68440881300dc2044b1b8312045257ec0f11ca92b9629486a29597121c23646cf81b23562361c0d90d9d02f605e86c288e7064c23943f989fe0fe2545c1931bdd2a261238cf2950b0fbc5b54a8387f612e253ac44d098d299e0d384ca94bb06e40f142258c86089252bc52d039e1a8a523c24103d128fe14b81e6946f06e40f34a298af638846bf4a2584ce0b42049c0d50125288e0d98bc890271204247848d102528465728bd493b70d8c1b549c78a8615044a449c393120c8c4b949b7959615da239c0f908e526be02880cf1a111e9e0678df08f2f1f3c3ec83230fa11c460dd81d08a97107423c453f890a35020dac5a3036911161888da888830c241d983a686a3140c1a842ad8a3e146c156811a881f15842ec87070c961aec145858709f10fe62c685931a8e0db612081e48683036472e428380d601a4052805f80360d3a010c5a509a62eb42df400d80420034141805e850f048c5bb428386b20a0c029836308822ee2141c05300a227fa010c53f004103be23289fa8043014c028800d081e0d6401089fd1b42276a010c05f001a014c207836306ca2eec2e3800d00be0d940298363135e2eea006c00d023e017c1b68283001a103c08e828707f20d64028845b087a107407784450982152c1ad8a7508861e841ad80b1013e014401080130f160ec453783b508ca0d045088165011d152e26080b1015a0144010801d151629c422187a10f160ec45428465076e28541a08165028903be1ac8051098a12fc0778a28850f0a1c1fcc35900a2171c1fc83f50e22152c1ae8a208e1b120420b842c8a9701445468711145514de2eb8ce11a5910be5218a5303da28da1fecdf709790c3625f82b988c212b2141c00d023e014402f8359050629cc1ad844115110a0e028800d023a289c02a8a41081e0d642208a8905060bd4534828506b20154029830d08760ff42c7859705710a0e1ac8441016202b414184c6881f0034028840f085e047c52f442f881e014c5ce440f801a1e0c028805f06b2014c20789f306c61c44660440f801a047c1b680510f06017c1ac87a706b61c4452e436d80260d64010833480bf0db402f800d00a6015c08f8b9887ef0bdc62b436d80be0fdc17c8013003e0744207436b86da0da41b58cba86db329c1b68caa87ef017c1fb8b1a881f10bc02b8c0103de303a1fbc05f0246003202fc05700a200340298a5913f2017c1fb840e8813054c05f808687ef015c0288a7d00a627e407383590a6e0fdc72f8a7a87ef014402b805313f20bd4533818100aa28fc17c8a4f045a0a1420480cd07ee181c3738071142605944e1453780a2015c02989f901ce29f40d3840980aa015c0288a3f00a627e4056809f1b8206ac53f82f905ea13140c18a4f14ce29ec11680cd050a0f44386860680bf014402b805f14f90a0e076830c80bf014402b828314f6017c006805313f2039c52c810b023a042451184c114fe10241e8805500ae014451f854b0a6e08b411c8c5e8a6f1e5c02a805700a228fc0578047003e026c2fe86170c5614dc5238215058615542a88a791506301c2ea8a13059a299a3cbc05700a201d403b8a470aaa29e22a5c05700a2033417c8a4e8a6f06cc119835903b613ac2a5853688130d642e3844f061a1022141c05f00a2015c02989f9001a0a0c207c11d14450a0e0288057098a29f202fc05100ae2964028805706b229f4160845c801b0d64058809f001a) (ReplayFast.packedGroup 6 0x54c5888afd1cee27744f083611deb15344f34e77824239dc1b18af89de700ac00b833496232c3c588836313993bc613182c682b3055c0ac874e9ddf36946fd4b7f832e04624eacb7f18362752776caed02422732775c19b13ad3b8e0cd803f1dc6036c267844d00d12b9e1e983dd15cd3ba608e8aa49dc7066c7714ee7870e133a772cc33050a31ba771c03f070e019c1c584ce8ccb19942fb4ddf81b6377a74ec1c1048e078a742ca5d007a028c6814e7f831205a2733c119022e028400b806686330fa418c8356877f0efc1134e4587be0f4c25c4e21809601341474c99894e326423b46c7882a1b1a704c59d0b8215fc6414dd987d60ec2354c4a5025e1854354452f8ac214bc5034bc58ac21a8c5e286c1159b0b7c3698acc9ad3246417088de978b2f146b48ae49b2f0aec69e4d5b85b219f238bc59b05b2124438b4b218576376233fc0451641195632a8468878712341e1867f1a3917962d785e51a6928fe51f83571d3a00b415081e6995b0f541858344982703a40b9812e97c7060c6cb4b7f8246048457a4a838a7215ea52cc5ad0bca35ea527cb95088631ba3ddcc7b09ea31ba3dac48915051ece71883008f470d7c6564781806a126424b87a08eb712643ad475f890e356a3a2ce210b7d1c3e08f85e9823a28aa2bbca3d09ea296227bc3890879128e0298051160607dc4e542bf8bd216fa01ac035057e015c02a84a31cfe1eea251c4f709461d7a27bc2bf00aa014c13285b905760ad201ac2bf006a140427b875f0576399a27bc2bf001a1e042a287bb09471ecc29d80350abe16a469686e90bce3b8c2bb42bf89ee00d60068781006a1eec25187b50a621ecc006878109461ed42d5856100aa1c1c5e282df057e3a141608c3e857f015402982bf055d1c1e26987050e0e1c2436086bb0bce2f8a251c05700aa151428f4035806a1ed42b080470e89043615d82ae808f150472240358a8202c405780ad013e004c00f87b309623b8c70480350baa097c0e88745039e304a01ac05500ae1ecc2a085a31afe1b8466f864709b21e8c29285b9008e1d7c7718e090ac6159437485e70af61c3c057809f00a601442ed84a304be293c5bf81d50a8207bc0638cf11c5217ec2c384d5006a0a3408685dc9dc7096c3a24e918a2e3b2a4d7c199135d2dde1bc8b76820b012c0824e378b3a19f2687c1cd09d12d061228e3694fb2d0452f811f173929ce24b8d3489cf139c5398a7d152130862c7859101f530762408d0e9837048c08e89f08a2b14542cc4933834e05ba494c933090e12344944b71983630746104af7830e3392169cdc11d22268209cc02f02720b4a50fcc1f152207bc62649d795ee287c5b889d698a701ec03e82d4981330244c2848912ad3026243848d12d92c8603f8b2095b706641684ad595aa314c570821b18212b5656a8217043a2b6a56acad50432302260ec5d518393b8601f80689dbf194c7344b8580722e1276ec2f514492c86189802e850f0a1c5908edb93c6048457f4ed983b2260a513c25105e10a1e513828713fd289e08e811f144d3b5e18f83b09dab09340f24ed39c7e11f2760c59b0e2d39a616b8d7494fb0d7453e4c9798ea324c2ea8c96968f3b045a3426f8b7209bc2cc4a4d862230a2519ca4d146639a45ff4ed1856a3b3e07a8598985309a4135802e84df09bc6144ec580860c5a526cec5149933366678ca50baa3332614c271005d2dfe614844316fd293e527844313e13b36501844315013b2e12781e499c7168c67145378b4614da764c58108593b1e56e827d04d200ba762c1f903da28f2761ca6318b607cc61e4751892e1d42760cba7023e29a2526cc271cd229322dbc5b71d753afe09486989d67168c7594ebb84e20ac23bbcebb184e07dc52647738eee12643b94ebd83b226aa62cc48318b13aee0fa81ff1479373e1768dce9d7304f423e4eb787d6131a75acc4d18ce07cc5484c658942106c6914c4b98ca312c0f98a8e9883318453481f318813a3674686dc9c9316b434d85d68b67120420a8e490b653ace2d685af11a93ac633b86849d5f124c3454ead882e106c4bd4eab91ce1a644cc4ea9827a0b42753c481082e3a962508d149d470cd401681d08d371a6c2244ea1882e345637186e10d3e337c68a84688bdb168c2f64c8d991a13923b5cd7b0ed61c1a522ca450dc136366dc851c99a7361c20046c78bd235fa2d9c5b30216363423446358d8e18d46694e9f8b3e33d2724c12902d10f1e1e385da99ab11fc7248cd49d17047c5c74885892e22126f9c5af19e91af630886bc89f3076427c4d8d9be611223a8ce8b1cbd0a4e02682930ea11a6620d84950d32363274ec31d06ad30361278c0c9d373a6c5124ce399c634b274dc13d05ea05a26bcc5a71af13a6616f8dfa9d2f3a2425c4e619cc212e274ac52f0ac2391225dc11d09753a4e12d85769d2312644c74e5187f634fe2a08bd784b628a2350c497090e168c5eb86a10e0e394469f81291d1f0b7c51242bd857a34f2746c69d08d10ff61fd83fc9a6334c43864e8b8d421a3c3864e898d5e1b6a740ce5b1cfb010c0b64e73883612546924e6f8372148272bc49309711eb62d387ac8d2333cc72b467f8cfe1a4235ac6b51a59397e20b8cea9cb705a40b680d10121395e72b848908fe253a72bc951090625f2499c925091224ca728c4171ca1)))) (q (q (ReplayFast.packedGroup 6 0x2aa2077c67101dd150e29d87c480f701f403d8d708a6736d418144f988ea341a257c13d1951035606a83e10815112e0d384c8888b199c330443783321322217c6470db9109e10981d0877316c427c4279849a35340e1c1e3038609e215ac2b1056a06547688114874b00646cd436f84d209e219fc3f316810b8e0c98ada854710bc15181f303de3052151cc0503f230b2103c0490096013c4fc419f896e067a0dbc5a7092a347a0acc5ad0d36176a0a9c041062d04b62a3808518d5040663784f1185d03be0bb80cb0c0503b60768c1918b607b461e40ed81da07ec0f88c2681db302c0fa8bfe81c7006c03340858a82021205fc7450af5021629d8531135900de52f812117390036771819b001a133c26486ad050d003607680bf1dc6054c01b8427096a04740ac8071010a12fc542800d15fa2dfc6c780e501c605cc0cf86250c0a0402071ca13141a285402783cf05360a7c5078a0902ee08e4316400d817e02040cd84b513fa27e44eb83cf01de05dc0b989f513d20bcc03d80e3183604b44fd83b5081217dc32e8401001a15c46e68a04825b0fac0db40ef806e02fc0cf86230c2a17c404383b513f60fac695846108ea308c4f44085886e113407680bf1dc6054c0408933006e12d408e8159033601c42658445025a28044fc89d702f2013c1ed819f0c46188430a85f10bf2021407789e905c6081c4f782a313ea08f41178a0513aa0f9c69d42a383220b346f14207846a08644fa82f313a9071e14e8b4881df28040948c131c7203ba096c44d0336132c222843701da02fc7718153006e12d40ac807115fa38e419f8173033e188c31086150be2304c0968087010a081c151804f0bf2071c52d846514c10a8e53f846514f1081e1d28a8707b629e20e3c2c30452081c0e38a4b08ca29220e3c2150052071c1518116867f02fc7718afd01da056401b8153096a109c50b8a0d02f2067c31286050202039415d811685c70f8469d855513e208644f74159824603b60cd8ee302a603b4267844d089e05640308ee3033603b4267844d09960cfc17189ca867f3bcc6c742e39dc6054c0cd80ed099e113422781590996040c4f08a8513ba0d844f38da11dd505660cd84cb092602044998805101a05642a08ef482b31c6405f8071096a04840ac819f0c42169c2f685371c0208f437085f90d2e0f74225415982ee17b2076cee3010224cc0a980ed02b20b8c19f817302f22bcc57e8b14867f02fc7718153010224cc0cd80ed02b200cc17184c9089a113c40683f5096a067c31185f11a7e0212171c121097e1ab457f415983360cfc26489e5089a10dc222880513ba110c4e58afd139a152c71c8b07100d03b61fa819b017e3b8c040893302a60c8425a80ed15fa2a2c22784bf02b22bcc0cf82e30c4a18844e589e50cd61a9c1ed8443105e12942d184611a5a12bc37489df0ce61b64299836e85c705641b28afd06b204842a68b0282b32bf41ac844513ba048457c40ed86b211140cd80bf1dc602044998153096a05640b9819f0c4618542f880ed13ba00cc043808505c613242a58b57089e12bc1dc8b5285c712fc5aa40ed817e054c25a8ee302b205cc0cf86230cee03b4171833f897e278a171c54b13ca12bc1ed89df02630c2c23283ac81db04c405f8153096a3b8c0cd815902e6067c31185f10c2a0d6404089330066021c04280ed0992152c22784af02422c140b98b0107722bea076c4bf07ca06640764131817e054c25a8ee302b205cc0cf86230c2a0d6409882e30a8612fc76d42e385c603ac0978461095e2bb425f89e306ca2d8a171c9cb06ca2c0a098c04f017e054c25a8ee302b205cc0cf86230c2a18841ac8445010224cc03886ad0a96150c25789d915da20a4098833f05c617e2576caed06ca2794583c46513bd2bb65b2846516b91ab625f81970876108408a454383361324227854c8383070428281e4877311941dc883702620b5c3a7415986b2111405f8071096a27345878049162612fc58a817907b6067c31085f91dda2c145838b0c82a7066c0a5814f02a605645458b1282b3150c588815906b22c240a78153096a10dc25f86ad160a04845764b05832a3bcc08a46ad82a62bf43568af382f205d458046ad95fa0d64222814b02a61ab40908b0107b62be2356cafd06b211143568af3160a2c941b281ff167a0bcc5994b0583222d1423b83e1062634ec5dc8b04964b2d942218b58960b2c142218b3303f22c92582cb3703f22c9a579c19106b22be41b28b03168a11dc1f083131a762ee457a81f915dd1ab60c88afd00920d6405f807102422c045a2846108ee12941f086ad1a76026c57a822b04622bcc2ac8b048a8705640cd8ee30296053c0a989cd1516113c2a14d8188c205122a1c3590a863bd25a4c1c71a412a2e2648a8b08752c26771814b02b20d64588819b1cee132421b8b091b2234ec05a83e108ee2d16779814493b327645a2836516912c2e27f85989613053c0a9806113992c1e1178239046a2c2c5838b0901c2360273bc19b162205641ac83e5060234ee070840a82b339dc21d844d02b234ea77bc0a1016a102a73bc19b02a6053c0a5843709922a2c5894d3b82a6053c0a58ee3033639dc2278d3b099210ec5bf8a8b1dd92c460cd84cf089a113c0ac8b111cef21bc041892e96233b8c0cd84cf09962a14226844f029e) (q (ReplayFast.packedGroup 6 0x2a7c0268171016a02cc1e786e7152e06540c78189154e2a6454d823900e6032c2fe866b0e0626fc1b18b2715622ca455b8a7f068e07dc1838ab507122aa2594c703162626fa593c063153e1c0c4df8ab103ee2a946d08ab48e071c0c59b49f586b6372a381c113155e0f3c3738a97031e2a64039817100c62a7c02681891536032c0ca8aa7047217f4335838b15611b9e0898aaf079e018c54f804d02e22ac43738a9b019627d42218ab30332064c5538a99047201cc2fe866b024226fc59b838b86b20e541c58ab50e062aa24fac113155e1b9c54d80cb079e018c54f804d02e2028409089bf164e2a9c0c88a9900e627d459485fd0cd60d241ac806a965327d40898aaf0dce2a6c5938aa703322acc25b83cf019604844df8ab100c62a7c11d8233045a2adc5508aa316520d641c58349155219ac34384010ab20eda594c6e71536048435689be93eb1b9c54d8121137e2ac40318a9f014227d2593c113155e1b9c54d83cf019604844df8ab100c62a7c0508239000e27d62788e5d15691b9e0898aaf079e018c54f89f5030e06340c589bf15322acc55380c708861b9a089c063153e2c9c4df8b29156a044c5948ab500c62cee0fa8a9e966f02840354b33954a0bcc4e74b27964e2ad4594cab1071e3bda593c06303ee2a7a592c121152d031606480c5161f2a6c4fe89be8f7f279455341df8a16079202fc0b501420dfc02f806680c7018c54b80a10166077c4df8d03003227a40f141df80c62a5c0598b13156e2a94587829f14b9018e05981df0502018c4df8b130242018455b8a9b161e061c0c681b91c8e1efc5598e9109d62aac5f1844307b61834338834883bf028405981e3003206e468189bf16262c3c55b406380c602840ef806b072a2ac20efc1df02062ad414c8aa303f6352454e4063814202cc03181e4962b0f7455b4b0f953a07e45878aa296272c4c0908a97032a2a9c0cb850096272a6c0c58aa7031a1402588c44306912c3e0508dd0961b26fc584c1ff15452c1e14081e2960b2abc07081f9154527be68189be8f53145c331c3f106ad176e0ca811a872f08ac11b8aa3156e03841f38da28533036412081e51a0616e454b89fd15360a9c55a8031007a00fc2ed8aa505322a9c5828aa9156a2abc1b389fd1536032c02580d900d60e5c1bf8aab079e0c1c3d486690cd6198c524832b154239641db4397955e2ad41cb851713dd2c166ef8ab083fb07f454e8aa5053e1b5a57fc0dd1b750c261e68309075127f655289fd156a36dc54e81fb15fd2c062ea8ab681c70dec0718cf88227044c5514afb83ea2a8a4fec9fd13eb2a7c57d81ed13e92bfe17c8aa295f736dc54e4af980162abc1278ab7149702dc05985d51566292c258400b84822a8c12789fa800f06040258285000a17f4303862b0016076a002c005000e39ea579c1db0c122fea153c17502ee2a5c1538aa695db07f455a4ae781e63b3a56dc121137d2af65568319155528260908a08957307fc55a4a8b8332156423e84b2950f03645518381156a07d40fd8a9f154a357c54e4a7f89d615aa53cc05101b202e252fc363155e292e25f8ab0949301d411a85fc93c30f3c1e683d107a62aac5568ab3156e01fc18c833f13c22a8a3dbc22d04662a8c6d38aa0862b0c543db47a9868e1ea427584f1156e2a7c0318eca945b033402783cd00ee17f40e08a138ae62ad215cca150196013c1e6807706822a8c0e082b9149217f21a0c34115610ae61e6830b0cd60d1c27580cb009e01dc0e082b9156605e425b85f90d06284c2b88a2c85730ae4524c17502e62a5c51dcafd15310ae60e0804f00ee0f3406585fb0cee17e415c8ab0945b2adc50bc0a3014a15aa15cc3951a322a745168aab142e12d46a9806b1552028405282b9088128b66e3850b19a1285e1e686831aa62aa4713835b08010706114822b045a08c45508a9f03822ada50ac35b155200fc1ac806894270f3c2008cfb1c4d283e1798aa49413046c54b4a05953a28060fd8aa293fb27f455b824f0a0a079400c8d0493fb27c455180d700d60e4c4fc49fb8ae22ada4fcc571155d27d655189f185f22a924f7c56d156d27a614f8aa493cb0a64552406d86160c245558aa906ea01b24f1c1f503da07cc55a8a9d137e15c46808aae93c3145c2818a9f13bf07d455a49dd937e391c367c1f9153918be0b8811881df03bc55a811383e236d454e40ef8d5a0d646f48aa907020e4c5558ae709ea0c1c3178de91552036403a823b009a13d436f83dd060e0a040898a9b154a1b3c553806b06b20e4c1a380ef155d14062ea8ab289f7140427d437386e60d4210dc1ff03f2307a10bc9dd0436085c55e49dd957208645be49d99c4e2d3a1dbc9d916b60edc55749d9877a0ecc55649d3808a0ce24e6cbdf1702048451e482985aa064416748058eee3b0a3bfcbb31cea28aa3a2cb7917da2f82311ce710c46279c0f98b308c5b03dc0a146238c5a07d44e942a385461dfc311874505461dfc3118a308eff0a8c0fd81fd03e228ea3a2c1f514591c361e2870c8e330d8c1ad8a768d5b036403546a7891e12444aa43fd89120ff234dc3fb097919ce226843a8a8715042a1462d83ee07fc59446258b22165428d436b823e2cea1b2c52706ca0daa2a1c5430a4e1dfc2fb462383ee07fc0fe8bfc8c0b106c23445f780f6282a2edca9d09c2) (ReplayFast.packedGroup 6 0x2e413880fb084617fa005c029001609344f281e2801701b40948c210052026c55a800b0dce03145578aa31b062ca413882b3137e0be40618a9a80172a9c04d8ab50a0a2adc27f817300ce2aac1ee800b005205f4550823d0586085211ec06d152e01cc0bd809900960ba20bec06d152e01cc0bd80990096180432d8dc48017002c5258aae82e7019c5558ab707ba01b454b817b00e6012c04c80e5005600a41408397154603140f18e9d0bf602dc5508615058a04cc2308e16813704a40338aab00da0074011805f0a4e05cc127809b07960f3c11e80b8813701b403381290a4e05cc12785010a1e2a5c0bd80731556012c04c80e50056005c00e80230052017c04d8d1302fa2f8c55983f30966108c13781e282e73084312851b0b2603ea033c06d152e019c0b98a9f154a0a145538a8b13de14420b9c9ef137e05cc03382810052142c6c18b09156927be033828100da2a5c01489f1154e0a1454f89ef03c60dec0058aae93e327bc0b9801d0046017c1a68381150e2ad405c8243049a2cec55149ef802e01a21f4c06d152e0074011805f07d105ce015817306ad0fa66d780e1154e368c1428a9e82e7019c140802b005202dc0f58a9f06a627bc4f889be80cf00ac0b983e307e22abc55b8ab100ce0d4c1be8b4480cf05cc1f78ab300da2a5c1e5818307c62abc373809907d22ab403b8ab1009618042f083f1156e029400b84eb069a019c4df8aa50ada2ad428585c7153e116c51181ef08422a8454e8b1f087905ce0158173069d27c60fb89e196822ad20b9c06d152e00744f789bf156204841bb837d15362abc55a89e102e62c224f7c37f156105ce0368a970096026401589ef0482090c11f8a9f154e2a840c0807502e617f43738aaf069e0ddc55846098c12288a4f7c06d152e0074011805f0f5302e453c80dd0a3326fc27dc12115350e5e120817d80522c1a0b9c62b1ac6288a07ac28103cd01b603680f5156e093c54f801701460914551813183e627ba07ac13100da03c454c807301ea03cc04c8173154608fc1208aa1153e05f41cb80ef137e07dc55a84fb09fa2aaa27dca9f009a0f742fd80c313e10e5e0be806d02e62a8c1208a9f009a03c454c823f154204c403980990a3217ec077805d137d05f60788a9900da05cc5518243154e08fc55082c504822a7c0d980990c6e08320b9c9e3153e05cc4df802901e603d40ff8ab5154a0a7c0f38509161505ce03680a31ba504c603680b701e22a6400e802302e605f454d8aa713fa2dd41268b3f137d01b60988aa7072e2a7c5078023072e2a7c03689e9156a03d407984fb0ad501b60988aa7072e2a7c02680f1153201cc04c83cb142a01b455587a9156e0fcc1f68ab3155a05fc232830b169e180a036c397153e28541e580a502622a9c02680f1153201cc04c83ef07d20fc45598aad156e05fc23286030cf62cb40368abd966626fa545c2f3154528560988aa7072e2a7c2808a0f956e1ea64f18427941e2a8a098c397153e01340788a9900e602640be84270a021ea41e583f107e60fb43018aab15662ab433d81308f53109c1cb8a9f01ea03cc01187a909f62ad44f4c05f03ea07dc5518a79137d1ea62b584268aaf2a8c288c1f3137d140600e802300be02ec37380b907ce2aba213c01d0046017c55b842701761b9c05c8aaf07ca1402213cab70a22140428c802b1bae2aac5bf8397153e13d402680f1153201cc04c817d0c02178400b82811446076c55081af13c62a7455184271c5914661ee83d91579144602f85110b720462288c0f501e613642cc439793d2155a11dc5110a32166204cc229005208ec04c81e2847b2abc07080db1619026611e8ab70f522aac11d809901ca008c02f828104e2285427585050ace0eac55a80f508462a5c2598ab317c62ec43068aad0ce215645888aa106c20e5c5574a15847608a43dbc02903c908f611d82290052078c11e8a15154d1ea611d87b70f7e08ec015823d0f522ada50ac9e504751ede11d82290aaf00a40f1451586c628544df43ad83ca0eae287851484772a7c1198aa104722a9c5a982cd0aae08ec55b805f07562acc545842309650eae54f8233154208ec55b8559155a08e45538b53059a2a641618557003a1edc557809901ca11945d686190cf60eb41d5830b1c4e2aac5b58ab096a72a7c11c8aa704662a840148d208aaf2a7c1198aa1045a2a8c11c8aa704762adc114805f16a60bc417b827115360bcc2ab8ed105563ba454b4b5384762adc1f68aad07e22aac18583f3156608cc5508239154e026407282c3059a2a642328bad0c322d3e33d83ac8f6f08ec55b805f07ce1eda1cbc39704662a7a5a4c02d0cc60d4c55b8b41168b15b455a4b4186fa2ac2579c23b088613d457946cd87a60f741ec8aaf15562ab403f86cc967b0f4c11e85fc94772a9c0c08a9702fa28ea59bc05f022927c64f88a9a8d870fc402f824514f200542a186c315690ade27584f1156a0e5415b4b29872603840354b27848a35ca589c1ed03ea2a746808ab4961f278c5514a7f941e2a9a381c0db00d5065602f8229046229e4551411383e207d454e8cfd1545018e2f08a2280bf018c4df81131556017c558406380c62a7c0ca811315562c4c55b8503154a2ac41be82b68dcf031c0658b0e832b07dc55a417180ea01dc55085591559044e0898aaf00c6))) (q (ReplayFast.packedGroup 6 0x3de0988ab701ee2aac1c08351003601a207bc131156e0d0455181c1021e2abc37389fd153603ec54b817500960f3c55883951dd23b8468c8aa9153a05c42fe866b01ee03e415b8a9e82e301d455081ed153e1414726413186822a8c4fc810f87261c0a084c3ed048a29e207dc005166d03e61e7835b0dfd03de1e7806b1aa601a40518aa900320d6c18381e509d60d1a061c9fd15360fb455682b91425026e0fd8a9c8133392c54e8aed1692077a012c05f07de026c12080990049026e1f78aa306ae00b476589fa8133291c04bc0dd153601b6552829f1649007603680db137e00745518ab507ce384405185050ad501b600e8aa3156a0f9c02f8067153e07cc58989be80cf093c282802480c70c441b9401d956a0f9c070800f8816002e1c78ab08013038459340058056019c555800b153200141e583db07aa2acc55684750761001e557829101b61462002c007156e026c54f8005156600740118009153627f419f85568013018c0038ab702e20014559800901362a7c0338aab00da2a5c0258099002e05d409085fd137e19ac0bd400780da2a5c00b80971546001c54d81211a3626fa003c063000a2acc04b8aa3001e01b454b809b153e002404c8067155613d400382c4812f026c4f18a9e80c7003c04d8a9f00ce2aac0368a970132018c0618ab709ea001c5538243161d018e05b800f01362a7c0028ab300ce2aac0368a9701ca025c37380c5155e2a8c1f48245047e043c55b8aa10c1613d403140c3801e026c54f806d152e0264072825104962a9c5508181050a36b2007c09b153e001455980671556017c558800f0dce03140048aaf154602dc25f83e9048a08fc2568ab7154213d4511852301ed003e0368a9701362a7c007817503022a6c55389fd137e07cc17b8aa2801f026c54f8aa5001e2a9c5588a8b03da07cc0fa80fb1539003e0338aab00da2a5c558809b153e0014559804b01320a1407c8109156e05c41f985fd0bf619ac007834301362a7c0338aab00da2a5c02580e5002e075c2ee805b018626fa007c06d152e026402585fd0c5619ac04d8a9f00ce2aac01181db13d2003c0d78ab5068e2a740308d19137d042607c809b153e0014559800b1532019c555806d152e012c04c801d09ea04242fe866b0c56278c0ed8aa3001e06bc6df8347153a2abc1b18db5137d04260028ab300162a6400e802300be01dc55683eb08ea17fc05c40f981f22a8c051809b153e005c09840f981362a7c0338aab00da2a5c0258099048a08fc55b8aa109ea01d46aa8a2281370014559809b048e2a8403a809904822a8c062806d152e012c1268aa70302180c33d80f7016e017c25940f780162a640338aab08c211d43778aac81370014559800b153203e407b806d152e0264072801d004600a402f80090212026c55b83ab02e20fcc0f580b90502181c0ba8a9b035212c204dc1090136019c555806d152e0394014823d137e0d8c3db84eb069219b468981e305021e543df410981360014559800b1532019c555806d152e02640148ab1021209bc55b823d137e048454d84c102fa2ab418685e284df002c54c80f901ee00a41d6423d80162a6407c806d0056005c00e80230052078c0f2826f09fe0a642b88aa282fb0fac27c409b800a2acc0368a97003a008c02f8aaf1aca0f9454d80b901b62b6a004c01d0046017c05d86e701720f9455740058052001454f817d049a2c1c0028a9f02fa09340368a970306019c555844300162a6407c80f7013203940148be30c1a19c404d860700ea01dc0048aa1155a0d2c27581eb0ab60aa42cc409b8052026a0bec005153e00a4553817d047a031455182410137026c186c4eb03c908f65538067155603940368a9702fa060c22180990c0e05c4580417d800a2a7c140802915f2078a002c06d152e0014142836d154d00160be8aa300ce2aac11e8ab709ea0c340368a970306110c04c80e501360014303436d82fa109a186c067155601b454b80e5047e090c5508aa7050a18245f1423d82fa2a8c0368a970306019c555844301320394122850102e2181c11e828505d32a6c162c2f7154d08f60be8aa3048a14040368a970306019c55584430132039430380f51dd105f60368a970306019c555804b0132005c06281f3137e278c55b81710c0619c40bdcab101870e2c034400b80162a7c0618173954604ce0f68a9d03e607d455880fb937e346455a40c381862adc0368a97003a008c02f82450a021ea40618ab700da2a5c0bd807300ce2aac025809907960fb41f983e70c062ab45598aaf0ce20c2c22185150689030e0058a9f161e03ec05b80671556002c54f806d152e05ec072805f047e090c5508aa703660b141428af30dbe030c5598ab10c521b9c30a8aaf061a04ca07dc0671556002c54f84f500da2a5c0b980c5013603ec551417380162a7c587806d152e002c54f80c301f72a9407ac28505e62a9a061c06715560f740368a9702f60264039804b0c0619c430085e100162a7c27a81db13c6003c0d78aa3068e2a741ac806119fa26fa04dc067155601b454b80e5003a008c02f80bb0dce02e455783e507c22acc5d88aac801700a4005809b018a0db4551409b8252002c04d80290186091c1268aa1154e03d40be40c380161eda04dc067155601b400e80230052017c1e583dd07b62adc559824f03d6) (q (ReplayFast.packedGroup 6 0x261288e3a80030f4406083b508ca04bc30c86170cf617d41d38001010d001e0658dd4800b00140038a9f045a08e453f8aa2800f001400e8aa7045e001c5514005801200140338aab00160294051809d00be03843668aaf156e009454f89e9156a140c67b4009800a00240b98a9e8013002c00489bf001e2a74582802580ce2aac00489bf07a20f4c5598ab70a2e0092033c0fb152e002c00483cf00d9003e0dc800b014600244df81e5001e2a8c0ff8ab51c9e141458a8aaa801f002c051805f01c21b345578ab7079e145c5554005800a003c54f801d93ca03ec54b800b001226fc6a68a9d03f20072007c00500122af2002c0fb152e002c00489bf000a0072003c009137e002c07d8007152d00160028009137e07e40f9800f153a06e454f400f8016028c00489bf03e6078c54f4005954e003c54f80fb152e002c00489bf000a0076551800781ba13ea002c00500ea2a8407d8a97001600244df8067001226fc0ff8ab501323932002c0fb152e060400580bb014600244df80490bfa19ac003801d000a2a8c55481ff03f22ad454e8e4f1c8e2aac27580f8800f03ec54b8007001501b64df8067852213ea002c009137e002c04f809d000a00745518aa5052e0a8436781b9062900760058009012e26fa007c0fb152e002c00489bf02422a6c06e89ce8017003c0058133153d002e007801d049e2adc4fc800f001226fc03381ff00162ad2033c00f001226fc55c80671b562aaa033c009137e019c007806d146e1b3a036c009137e01b454d8aa51562171c262845c80cf00741278ab7048e2a8403a824d154e08a405b80a900aa003c28481dd00fa2aa418384eb07ba031400489bf0092001402f81f9153a2a940138aa906be0d1c33581150bfa060454b402784ee0c5200ec055001e031400489bf0092017c0338aaf1ac22ab403b802715560f5418581ff03f22ad400e8a9d154a2adc7238d5f14ba0a7c14b82a1046213ac27f8aa7152e16640c085fd0cd60d1c36c835906be2acc5588aa914be171c22a402780ce2abc02a805f07c602e40138543156a142c1bc8dda80cf003c00489bf1572003c03380998a0a27ea033c00f00122772007c009137e2a8c04d8ab5001e019c55780c3153e090428580988187019c5578aa3001e015c02f80e301860f4c1e68ab7155a091403f80b881872a8c061817b154208cc0338aaf0dce00244df804901de01d42fe862b1446180431d81b304be090c10682e1154d03be5528aa305e628ea071cd9d1545019e551809b156a2ddc007c09b156a3674007806680fb0e1420540679b3a2aac061805f155e038c5568067154201f46d28da3153e014c54b8009137e03bc2f1823914fd03be0ba818105d1019e55580c3001226fc55780e3155a365433785e100ce2a7c1198a2301de178c140862f152d019e10280e31b3a026c55a805f07f2019c2ae40e3955e367402f807f1b462a7c55580c301c62adc12280b900a62a5c0778559154103be1e78009137e1b9c0248aa505e62a9c51d8285149218ac51140e3879e00244df86e70092001402f8aa505f20bcc54d8aa702ee38c45508a490c561b7c1408a08818736f454f84eb01362ad46e88ab709ea2aac2a489e1013700244df809b153e07f454b8aa505f213ea04dc00903ee26fa004c0f509d6042404d80091545026e08480e3156e03dc55a854300a2017c04d8aaf07ce03ba04dc10901362aac0718ab701ee2ad42a1805100be044c12780c30171042607a84eb01362aac0718ab701ee2ad42a189fd1536014400280a301b2036c5518aaf079e0d840848a9f03f62a74552803d14ba06e414b82a7005e0eac182831f068e2ab43358a2c821303dc55a80a50146150c4f440f581ee2ad42a180f5153e042405180a513d1044e54f80f713bd042604d8aab01ee2ad407a8a9f09e22bec004c09b1556038c55b80f7156a150c4fe8a9b00a2017c004824502122abc05c8aad0dce0f3c1b083f306162acc1a384b70cd61a1c2008e27021f00fc68140f581c62adc1278ecb1c8e006454e8d0301ee2ad406c8a00813703dc55a80e3156e1b0c551809b021e03dc55a80e3156e1b0c55180f50146391c59d410f81ee2ad40718ab70d862a8c28b8b3a81eb038c55b86c315460fc407b8ab50a86014402f80ef8172093c59d40e381ee2ad407784eb09da2aac08980db01c503be0988aaf021e2aac1ee80f7156a0e1c554835d060e0d1c33785e102e22a7c0be80db13c62a8c7188aa101de2a9407a8a9682fb036c07b8ab5144607d4550817b9c622a8a0b8c17b00de043c55583dd01ee2ad40988aaf070e2aa41ae8307068e19c402789fd15363934550823702fa0a9c30180c51546392c0b8417d81ee2ad45238a37140905ee0878aab07ba03dc55a8131155e0e1c554835d060e0d1c335804f0abe150c4fe8a9b00a2001402f851f02f600f40dc802f09b6146c15685b9152e1b5c74e8d4d02ea2a8c5508aa7018a29220bdc55f01ee043c28f817181ee2ad40988aaf01b636f4502413181ee2d12087c10f01ee2ad41f181138ada2aba087c0f7156a150c0288005021e2a8c0fa81fb153e2a74552803d037200bc18d8277047628fa087c0f7156a150c0ca89fd1536014402f80d91b4a29e46d18aa104862a7c03a81b301de2a9c0268113152e05dc1bd8285155e076c373862b1679) (ReplayFast.packedGroup 6 0x14ec3e04519889a1e6c02a80530b0614645c3838f14ce1ca407f8af08b0711343cd805300a2280c1c78a670e5203fc4e54519889a1e6c02981f308322e4c1c78af514ce03fc3944419815e027c12f4107815e027c02a805300a2160c28c810708321eaa28cc4c10f05041e66b844d06b202bc04f805500a60144083841982162e044f981f304be2e2a083c6eb0c1e1b8c34684b500ae014c3c885d90bb6041c20c8b99050a1462083c107173e05e409245db80a6014407f89d7034e1c8a20cc4b508322d0a28cce6b0a320bdc73245d980ae01540298051170230cc51e8c3b020e047c20cc3db0831168651787408b07014c0288a7c8af31c9402f855a8adf165c21d455b8f0e1e2c51c871c8aaf3a2c59a44a580aa014c2c18b8e8863014c028811d0246280a097c0eb025d106618784a50d5619ac6e58345083210c2097c461025d150e2cb843c8a47099c75445218e7e10f228cc05700aa014c7728ba48a2f01540288c4a8a2b07e45204447888e2e9a288c41d19b5143e16b82d90fb90d861b08a8d0f4632ea285c5950b22165c2908c0d0c4914260228de48a0b0b5c16c87cc8a0302dc178436193b60d8454044ff90860b6c3ef44fb876a02f227cc56d0ae631a2222c53b138d03e61de803906b60c1c07c8445065511c623883eb1dad136e650857118c112b66cb8e8488df16742cf898681130f341da84011b0e0222233c44d087d115620f843c888f328c2218c9e83fb1ec40fe8ac3077a2eda1b9c80f103620444098372831b02940c6442d9d9a2a521b5c36b14a901ce03986f885970644165862c884f12442468802882324ac248880a87ff163c23c43f9994e123c246881a87df0b6c42a43e9999215bc63143e39b6e09fa1eec075045617f21d8c1e50a490b1e329869f058e162467543ad87f615ea1d5c6551de108e6591870f16f1040e24981030bc908d611c823518490e5e07985da87270b846bd438b85c234d21c3c5ad19810d861b08718870b07cc721430987660c220c7c3cf13e905260c7814886e7167c3d6429380960a4a1b6c5b517910d762d68c6486af12246fa431b86220c6c21e43519272126449f434b80860d1e18983348687361427441df8dea307435281df08cd0d06244869a8267042c099433b8dba1944778432985ba180218fc49905c233d2182c10b06090c762088cdc862b10542d384871a5a1d7c37186e10d1a1a5c236811d08910c362a28ac0831b028425840c3831a030a182c2e104c62962174c5610e0e2fd2172c2630e590b162cf8e02857f29142df42b9890a04ac74642b79c4a16fa156c5d90da215e2098c59f02610aa607f82be854f0b6c2ef42a1883a35046cc429f85b6020c2488643044d05f612d817c853304f472d42178b3a167c49a41fb83f6085c55d429789323492148c24304be0284393426f82162e5212ec2e110c1092e1fd8862848f00e41948665010d08f6259813d05e108ee16d82d910c108ce02b8a4c845b167c19d421d94e20ed453741fd8f622eaa0fdc081042e2dec10e8b8883d7030401987651b29079618e834e83bf0ecc37b41d787ae37e20e0c04102d906ce29c8d4a835f06bc0d98a1d03de2f720d9c1f903da286a0d7cbdb143207cc5ec4195859a11ca0c0c029002e0742034c03d00d105f629d8561136e295a0bdc2d9178505ce1fd857482e30c8c27141339afe049430786ea8263123c07f8e02822722641fd887880ff01fc1f58e348213125466a40f78ada15c463540f5931a12644cf40c39a2e12c204bca8f15261754534406d95fa0aca033c3ef198900de01b8be6804b13ac2c785910b4201b404b8067018603dc08480251c021b8c36080f51339042620d84a11c0217b429b86e30dd21b8407d82df05ce0b9434f85e70d2e120c16884470252013c1ee846f00ee0c2c1d486790cf619ac3018969068e0ffc12e8a8281f7106c75240f78186163c2c88067004a223c70085910836128468a848310ed030e2c78097087a221c70086e30d820c844c8853d145d019e04b806d0b6a163c061890b04c60b8403385a10b1e10ec21e83710712380467186e10abe191c6a2851e8187030c04b8cdd0dc6246436080f58a7a01f2061c0c500d9025e07a858f018616440368097004a031448c40f58186025c2dc8591133a128470085ed1ad22604753899c81df31341428bbe8187264404bc5a1012e1b8c705409780da030c0628097110d038e24985e4818701b404b80c30d1a16442c780e301de017c2c8858f004a23f2077c0251215038e4438e0100da038c250888e81c7105437086970b42348a061c5a112ea038c061897c81c725d42c8858f004a2414062c2e104c6026e0858e52812f025c04d895081873804370869718c9026e04b865300da163c04d80c31c6e031447e8cf31cd20b840948e0d0bd903162c8858f004a33ca061ce0100da164416b827b0186258447e813d1d35030e37086970b42319204dc959012f14f404b89750133123468440979afe1b84346806d0b42017c0e78cf10b0a161c34b86470b42163c0858c65051a11244be82e109263814482406d8b7223442a08d7f0dc61b0434688df00fa231c02f806c80fb16442c7843d04fa0c84687406d8b7222fa033c45d0875017e20a8323091a10b2012ce051d720b8c71f401d802e396a007cd411c31002e1e881850bf1))))) (q (q (q (ReplayFast.packedGroup 6 0x85c17081b083df04ac2428774836316a42df839b0b821b8c24986531de204a4231854b0bea201a073c0d5006222dc21685a30fc2170424888ac81ab111406a821700ca00c42d485bf0b821b8c32982e1073635d42498463025205a42a581a706a1035610b803100ca06c42168d7f1d821b8c31f80d505be211407381ee81ab0e6c24980d503df22d424488ac81ab24cc53380d50c1506c630b88b680cb00c421880650fde22842d485c1092223aa032c8a10b5223cc2188031042e18a46bf86e30d8218fc03e885100ca0b7c22e80e7926635f40408255039e089a032c61f189e23c447a841d09b2166413084bc806300c428286248063085c30a86190c4a0b5c170826316ce16a429c8d7f1a960e6c37186e10aca124c36086530c8e0a4c3178869083a19d42a58dff087a04a4189834b06420b240b784e909c60d0c03a81b10416019426a856f0c7200c40088e53051607bc0738ef48c5f12844334625842e185430c84311afe189437188f10d82107421e8321145e214225ecd7f0dc2191c2d48d4b07360a2c2af849303a612f46ff4629811e10fc0e685fc8c4b35fc370869706ba23ba30fc39b094223ba30cc8f30c2f031449d461591420b5c4224217842e185430b8949126e1864246892e8c331bd4349893d00be24ba30bc4450c2e185410b86191afe1b8c30f88031ab6109e21389248c3f12bc760461991da1fbc2478ec08c2f111430b86150c32187c45780c51261187e76085a3013222b4170845b00a624a230cc9351d821234495461791e623b421886168c2b1854222861905ae21b443285a301320b5c431461991e623b430bc8a10b520264475461591ee0b5c437405380a60e6a306c8af094a22b2305c8b9116622c4250839a8c13159c2b480b88c0f18d452b45fd864238a22fac4850922249a2f0c48310010cde0c48118815f02bc19b83b3077a27120fdc1fb02d91776060824681ab03546ff45db9afe1b8c360826704fa0734274832108ba10fa2ecc59d0b4a301c4968483128506de23f81b68b43111464a4431886223da1d8c5930b2e0ec20a2c1450302386222ac1a9099d004e009845480ff004c03f40278026009a2c1c0130cfd002600980088b03004c7774275802609d219fc013067d04e600981388af3004c6e7456f802630a22adc0131d8d150e0098b748a33004c5d445178026373205cc013017113760098ce8805f004c017441f8026107a26dc01319b1130e29d8a2e897b342c29244af891e123440044a58a72174419180990afe160439884e2813302645e044a3892637f2224c6b90b0a1392218c53911e510b629c88b888332b4c21e4095812a010470c4299801e0a62207c13d0383070472d43c78b32004c26e421d9d1205ca0fdcaf702dd06be1668146821b2b9c08a40af843a270204fc2c104fd004e00982c11cd9015e2948bc480ab1d4c51e40518b9600d62c8827a803f10541624013815e027c12f803500aa0144009801f03a2153415140538926112a01ac03500ae014c08683890267150c13e410d806a014c04740b185b61702056c1f3170d015e028841900aa0a8c029c013003e074201ac057015a027c01a81ab026500d608680530266015c01a80b1015a116425881af0f0212bc3ad41af8a2e0be4649410d8266015c0868035016202b422c84b10f5606bc24c82f90a2d043602b80350266066c02985af19ae1b8437586970d5e387422c810d0f0210b43d0410d80aa014409e85231dba0bdc327405383f6015402983c70eda103c2f6876705be04343ab440f878e015c01a84990f210f1e02b803503f604cc0cd83c70b461d7c6cb875a878f015c01a848703f604cc0cd85a90ebe015c1e382e10ee50f1e02b81fb19c6157c24980af015a0a0417883c708b2325a1e3c1fb00ae00d466b8ce30266066c37586af097a0fd405780ad05020bc417c845909b507ee099819b00ae00d43cd877b090e07ec15d87690b5e0b841e384990f550e7e0ec8531081d07ee02b81af806a02c4056845909621eac24c8c928267015c22c81fa811f15bc13e40579b2e015c0478715034e1d8c057809f00aa014c0288013003e097c39781d104b6073c0d78b7d024228c2047c133015e027c12f843100ae0e7c15d80af013e097c009814b011e015c397825b01fe1d5c3aa844d01062b821cfc0af013e097c1cf843180aa0144009801f03a228ca1cfc2bb03361da4397859b05b61d54248861e826702bc04f825f00ae0c0c15d872f05b61da42a087550b4612442e0410784b602fa02bc1330926015c22684c1020e0e7a216c10b0892106c20a8792820f02bc04f81070bd90e7e24980af013e1eac3cd810b082a0564083c2df04be0c0202bc1070266015c02881fb09860e7c1cc852706421eac3d28cd719de16820fdc05300a20a1a083c10700a601442164133820e04cc0fd87ab0216132417c805300a212944ff41fb80a601440fd842d821627fc25282f9050d07ee66b86e5085a29d40fd442d8a8216a41fa80bf04b61d02099c107089a146466b86e5026607ec1fa8d3f0e8107ee3c8859b14ce1c8c24782a70e8104ce66b86e30d1a11340858541085a0e3c1c48a670996066c17c8133013e014c009801f0ab6023c0fe85550af207440fd873a885b015c02a805300a22e1c21681f317260be45bc8431094514663d5810b0a32) (q (ReplayFast.packedGroup 6 0x282c00d86a900120db2199c33306c10f961f284c888270aec03d841286a7164c2c784ae81c303846f0431b887a0c6c2c7859306a60d3c70380b714b90036515800d13911b9e0348ee102651b7e12d88928db3266425089a48da30aec2ad8e1908251b3e034827e87d30fa46678c670ae2331a366c443190d1b0e51c80ff196d1ab64ca819d105d1aae08588e28d5302dc6b545018332140466246a79d2e15ea01ac0350b911a962b08c87187e13c464e444982161a92174c49905d101461608050854f042c5c041318b3e0b6c0e782a7089204c2352cba3173615c45c5429186060a4417f44318862259423f896a8d3712242418491106119fe3e8849110e1138e47f84910ff510b621687e309061f9a219c6c10d1a138c2c284328cf3123443b4671891223e2337c48912b519b623a81931ab919966a68e9d1bf5196e13f85090a4119560e788528ca304643cc8e7e8b332efc08c8e6703122d8c548812317f100be2de802e85d316ac174419f8196067a237cb670b3106be0c881ae872f166c23742a5854a0e5a2c0c5790b01193e0bf86a885d314ec17441eb876a07aa003c179000d00060bf8000833f05e40cf42759c4609d21f7c64f05b20fba327c7f305ae1f42321c2d90f910ec62c783b08c7337c46d846358a6610e2317cb670c5304cc288827c8c4b047c5df461f85c20b92299c32f083f107c33944f99b6e14ca1f4c4f907d1186641c82db1129185e30b87fb05b6217230bc2d705b21f6230ac88105b6208a203c44d080e119a2ecc1190dfa062417f4427889a19d215cc41b09420ae2208cdfd02490dce21384910821086e409821b092212144a743298bb21a9c194421b8ba2204c10d83728c1b230424887ea8c170b640f744db8b4e16a446942b189b614e415844db8a72136a14dcc57053517d65128dfb026a084405c45e1827e178423d859705c5178609f847c8bb7241c24688fe8527136c15840f581ea125c4c9408181020a4c4b442b18562208a2ecc6a7104917062e087db05b2217a2e0c2db05ae1ff22ccc52104f61446197832d0add141628288bf091a231a282c489090e22ea231c4630916124445f44db891e123440b44bd84d209f2257ce6f09b5118e3f184890fd1117e22f88bb09221f9222fc48f091a1f8a22ac83d092225ba218c4830912267a1b2c0b703c50cce1b2833314da0d9c53d442d8922121445e44279066120c40b4411890a258a203cd291d8a24ca1c1c04102dd0c5618a896b091a260a1a8cd9306010d2e1208cb08653123440c422d864608b218ac48709122552164c02d00360742159c4990d690ac62488952853735dc4ce4293891a2602144c1a1026e05a2132c43b070610f2125c2651b11086e241881e83c30be40b741118b720ac415981e102222f1a0dacafd1449055e132829b04f501b6136806d05a1050626e8455017103de13682eb188e32a2077c4990629033620a81308127133c26484a909b90206244848712a500be222802e80a72a4450f821b1b06319a017c081006200bc76082c9005e3b040188d7f0102014c04980cd083a003c70c8ea3087903362fa85e1100d024e257842680a7099c37186c10526014c2af854d08b609f403e8299039a24cc2ec804109b23632017cd7f0dc602042e8802f080e024c2a6845d198e03340d888011ca22022066c24b10d5024e01780810062176c0188081005e15340a584070586117c3068cc7192a024c2af857118ce0bcc29184ab1999024e2d182b71a9606d402380cd045e0b9c1e887370e6a0ca2017c0810b46024c3148031079200c40408d7f0dc2191c1a583510dd2179c20880930a9a157c03d826701de0b7c2ea8dfb144a08441098e9d0aa615543cc80f704be0be43568d57014203843a28511028a16640a0800f0b7600bc28f83110512055c564812113910a2640080af024207f207bc3010982131407b8cca81df168c1cd849301de37ec51285551bfe051405081870f6503be17a8d6f09960fd46ef80bf04b6219c085828903e6280a049c031010235fc1a583510a9a116c04982df1bf6289474e879901dd024e64a839b194a124c17982f518ce2fe4266825b01261f340ab8ae8882301ec2d182b71a9606d42ba825505be124c1fa8dfb144a0c0410881a30352051405c83af098e37fc22d435184ce014c22d827d053224cc0a98041012217fc5334053834e168c02984cf05be0fd46be8255017d0a4e2d182b71a960954149434b8ba2099c371884503621f843068299116603ec4584343833a0d02164c5db125102062228080858f15e413a40819afe1b8c31f8031058e21b4760841104ce09f41e481cd04b608841138205010238ba163c03104ce35fc2e882c7126a21b416d880b0532250407d893a858f17446bf88b7006221b416d880b0592124c16342c984ce1b8466f8d3505be148c7508940858f38544a086a1128e24cc53381531c310a4e16f8d7c842f0b641708a73092e04ac163870483630b6c71b40e385ae38da018c2170062252445c88f70b3a038c40682d903de251449e80e78216098c17080e70e5901961708cdf0ca2019469a40e78c92179432980658926019477840e3842e00c447b88b904c60b8407389450cea117420e843d126624f41a5810b01c637fa073c93d01ab042c25085e480cb04a42a54031888a039c06a80650062) (ReplayFast.packedGroup 6 0x4ce16d88768263112c1c78a668257083c1634021804204c413e823b072e0fe437a86930266165c11d839707f21bd434985d30cae17ac759812b05620dbc1708d7519ea04a470641338ffe242451c89108263008413e82690b2e002431a823b0262167447389991242039c27841319ab21b7437a86af026204ac03281ef11aa37dc47141318ffe24446fb891c804304cc010817b0a7a04c46bf86e10c8e1b8c32980090b460ae422f824b04350ae63a783ef0e2610a422b82d905ae1e5a010c17b00420ca422f85a50a5e073c26240218b462f0c1f7802109fd05ee30b82930e9d04ce13e80090a2204ca098c13102f500862e080210b4a14bc1918654856325ec30f88cc826300242d1813108be0a4c1588cd70dc61b8432986470497136441085d1088a098c1708a071aea1d9c145855f0252124c0e983ff19ce14741bc837d098d04c63a783ef0c2e14e469686c70dc610cc1918811026221ca0bdc21b0b461d3c1f784ff0c2e14e469686c70dc61b84219869706460d7c0bd881083df0e943f6412b890a04ac41f88370fda20bc40d859d05c23162095ceb30256167436e864703de235415c88dc83df098c17081ef0a120a32095c24b11ce269436c857d05c204ac1d5435f86be0b6c42c835d10ad0d7e3fa835d0fed085e4178911042e23520fdc2a104f9010613e8181038207ec020835e857f169c15f46e7807e3414773435386a629aa36bc25b044506de3eb87d5036e1f4a368c26705aa20a40a2401d82760072326c489090e21c20e4c09103921932367c0410f09193e46f88c7013222fa326c0410265190e0c08adc8c4b21d47398872880f101c004460f90aa23e472889048c17274c13e45e98b52098c37644ff89fe0b5c32145e183b224522e5c53b1241121624288370906206a242c491090a259a252c903094a23ea2e2c19d0dd61abc1a045b586460f0a19ac1cf06690dbe46a8a390fd9079e0f38a3706dd168626e84ce8a6f2234041895e8a43183c32644f189e22694490812b107d143e07187f8856f096c15b421d843a0d0224ec1fb093a3a02285c7dd09162262284c10b131d141e44189570106209a278c9a91d562692276c9d51632287408f8b6e89cf27440908aee898b1f2c2478854895f208433e449d80860d7a22dc8c9091a230222bc53901320aa43f84445888a1fcc24888f8888b123c04c87f0876f123448243a581ce20ba1b1ce45093a14da199c0eb0c9d08962468cbe815f124404182248037006c057811f03f904fe09f83330bc100c6018836286cb0194370435f83f602440508ce4866b167464143338aaa0b52198ced308f10a8e09a82a28637298c5f4812117410a8e1778a248477143c11d87fe849720fc4d289210c16239a11ccb9b18e60a1461b423396c6189454840e18106089a018c23902460484581401b876e27645a6400d85f21452004c0090dce0032009c6171d81003612582c1057600340148269022e004c19a801b037206ec018802f10de37ec5e5825b05e627543bf406185b63b02009c00d074a092c160800d088a153401680130012092c00d82c1001a153422281b9057600a408b845d06360ccc262833301c2188c3bf8457023a0d7c501401b8496003401680190da1004e65784e7095e2a42006c24b05820aec198800d00261114018802f036a199445c893d02162c0c5018b87024607cc5bc82f91725004e12582c10576116a006c00d002601140e8400d801a023c004400d8012092c15d801306620b04222845d04fa018400d80430466079c15182f9001908ce2ca85910a16381c1b28b6a80c3104c13e82bb0466142c0f382a305f21e14006c0610019116e70c803086c3073c14f435394060a145214013802604cc0044013801210fc19a824b0582002420980130576005c08b845d063610f41a9836088af2ebc5a8811d17dd0d862228361005e21bc4a4817d12950d8619984c506c20d7c1b1c9e70bd2280a1afc35f176a2d6408e8bf286c32ebc53b811f16a10cd6125833185821532141cca905d62bf4157424b84fe14242908008806f00dc51e41ed87f61a9a04fc045066901a603484ef09e2321a034cc3309da30fa029c3bd1591002600480690d9e3b84141806b164212f41608e190146036406d845b0062153422281e3183e014c0f68c6680a73114621835b189100260048b21097a027c22d824b088a014a125c54d013f002404f403798660d8c61b4009801200dc1258d97086a199422d83c905f2111475a424b84960b0400481b508b60a1a0dacd6f0369092e1e48008806f002421a854c8013002412585a1006e0be415d845b088a00c45488c6703e6313451b8e9d14ba1364127855d1a160cc427340378012092c01b82bb08b611142838a90806f115c1b080368b43115c004824b0b41115e004845b04970b0401a40098a9a0b0400485cb0b1e16442c68cfe80131bdc12582c105fa152422b81a90011092e17c8e2d0a9a15242da83610b960bdc06e85c504961b5c6e8854909b2317c685855c8df30b0418146f78a9a0b041b082c113ad1bbe6c187c70601145628a8e87146a07cc60845159856145460145578dde07cc2ab46ef965e047c5c1459998ee2e7c1428c3a8a0f2d8c08f8598895f0da46d48cc683cb141c0f2436d814602cc0d543619a7a1762004cd9704f616541338d4d1bca))) (q (ReplayFast.packedGroup 6 0x134437186e10dd61b0434b86af09d20c8402d846f087e01f413b8e1b0082199402e85bd004212ac004846f04ee01040e081cd0b4a02645e582f902ca15440828547086203d4760812d043e2baa02ec0210cca004470d81c10ca200242378277087e07342d285f700ba02640cd8db7179605941a08555112e15445dd801a81330b241c1816f0e2200bc0e482df014a06cc2af8e1680bb017443b405b802216f401081cd1afe1b8c36084e906421a34646857f05920604004845900b6032404c81331afe1b8c34680c9020e193c4ac80c511f9041e077848701c623ea04cc09901de21ca02dc5bd0022008422c81cd1afe1b8c36084e9064232342bf82c903020024083805b0267099c2de8d7f0dd218cc5eb825b07ea080c02c83a10732151c27e8e150849016e438809900b621ec24482b2820f00840e680111afe1b8c36084e90dc2337c31f8c8d09aa15fc00483590296183c08382d701c62f5c12d822707761772083c09910920e4c43d41058a4a0df428e40fd9a9e387a04dc54d0a8e0d341cc409990fe026443b405d8c4a211a017c02f0271016e1fd8870805f084c13a40118a7a00840e6802f0022168c67885bf0b0a1b8437586970d5e017402d809b05b60ae204dc09b0fc5017601081cd0022168c2df86e30d8213a4370869719e2135c2c2802f1c12118c02e848b01370a5c408405d90ee2564062820c80b704cc40a402f8a7a00446bf86e90bce00bc34d8ec100ba099c04d805b011e06da04dc6e10d2e026c16d884b110e0d74447409b906203ec415405d9afe1bac35786e90bce017404781b7110a350a02ec69b1d8235fc371805d0e2e0b6c42d405d8d36143c0db402f804207346bf86e30d8213a419080110b4633c426a84d7064a0c8c70d8d7f0b0e16143718021039a166c25783331afe1bac357805d05b60d0c43f40118a7a00840088009039a35fc37186c109d20c842334011805e00840e684b50b4633c42c284d509ae026c2e8801105b60aa44384011804207346bf86e30d8213a437486330d1a168c38f871b101e1e5c19382b704b6158c05f82030de21a1c408801101fa11b204dc021039a35fc37186c109d21b8432386e90c6618fc01785a319e2135c26a8587001212d47048107063e09c471082b704b608842b18565044e080c03a803901821bc408286831ca60b9c2fc402f8a7a00840e683610b5216fc37186c109d20c840048359005e00840e683610b5216fc37186c109d20d8c7048323064a0c8467884d709aa161c2c28021039a32ac0c083ef04ce16a42df805d05b6026c43e80fb10f5026e13385f7001204fc08d887b0136042c16f8dfb0422155426e81fc80bb16a42df86e90c661c843e882b704b6158c2b2820300ba207408283e501350d8e19085a900120d641dd802f020f041c1384361801200840e6831f1c1200241ac81cd0b4638a41908323005e0cce42482db0fc90c7e01081cd08be10b422687490b4617f2017c467005d06de3eb83fb036d0b7612d8360858f0fd42498a7484e319fc246848f0f9d04461388110828f16b418f4145828a051a154c48f0551055e0ab86fc857f096c14f424787f602fa0b9c2e30961032624683231d920262010cb210a82002401085f70c51016e2e28d7e804317dc02d8247019200840b988bb1c3223e4062894c82e735fc37186c1019228bc0e7863f02e617441e0825b044d05ce6bf86e301921ba42f380e3011e386448240219afe1b8c3608a2f0ca60c8c010814b02e6141424084871c3223f45038767018a39a417085e907be0cca0b9cd7f0dc6038c70c88fd01de23ea064cd7f0dd61abc1d2887f109221c432683631d820afc0648855018a21ea064c14b0e721cf443f8d7f0dd61abc37485e705860b740b987b5075a0d042b2849f0192180215fc87106861f4215ccdf710e5091e02d83790102091c76082d71c3223fa123c05b1d820b5c7288e191231023e12d83ac80b7023c6bf86e90c661b8c31f86c10b4600241ac83ab058e073c5178cf109aa0ffc15c814b00b6174412d8203044e28a41dd80c7048d016e1d58d7f0dc61b0451782b90b46073c67884d709aa1614374863301c63b0402d876f11f22294192825b008e158c05f82030aca0fd406382bf0949016e1d58d7f0dd218cc2d1825b008e158c05f8429040615941fa80c70f1222ec02d894d057f299c0828493057d10a66bf86e30c7e168c12d80bf07ea0ef453386d70926081474c839a87ff0eac1638d7f0dc6073c3608a2f05720ffc2158651034e24cc58b8d6d09cd08366bf86e90c661b8c31f825b008e2f5c11082030ac6159410686f10cba18f21ffcd7f0dc61b0451783230b46073c67885870b0a1b8432380e31c32228c47d804702161cb41f2c5d5057d0b1e16388c912ee031470c8906858f0b1c246845b12b6031470c85da858f00242fb80211d820b5c70c88ab121a042c20a82bf092604c416343ab86f20eac1d2c3a5108e21cc0628e1910a50eae424887b018a386442a43a58b4602621bcc84d1112031470c885c86df0c8c274435f84261b42047c009089a023a194c84d0a5e2172163c1a7126605a46b6879900610ae62fb80208563094418040218b7a3864010408981820222157c3e5099d092e22685a0841f1de46548e4d041d086e0d38168841f303c15741ef83120aba0cbc1970a95) (q (ReplayFast.packedGroup 6 0x2b5c06e8c270066086404e40338142028c05280db186e12dc5ef851915ae035c51e8033009203746138c3907a200dc05d80bd0be619ac1c282590de6126c0c78349186213ac1c485488017036c61b84b717be037461380a10146029428c8ad701ae28f41e8803706160ed412d84fb0be617bc335865f195a12541d3400781b630dc61d8037009630cc0318ad7000e2f7c06b80dd147a309c019803f186a002c12b8088807f035c51e80dd184e021c06d8c3707a200dc05d803f08021a142f88201017900fe06e8c2701ae28f4038804f01b630dc1e880bb014a02841de855918623094695822b007e18dc31d85fb179e05fc5c08bcd01e2045201fc21904560c4c10587af035a2ffc2c1842317720e12003c071009e036c61b83d1006e02ec0a480070d0602042008a3d076a0ef406c8c351862309c01f8573187a0e341a34149810e036c61b83d1006e020451e80d9184e08bc1158c2f184a060c34386850cd619dc2ac8c3506160ed465681d7074e110c5e6846117020b340a44183806e036c61b80bb08020ed42ac8c34810f30fc0438c2701b203740ed408781b615c461b4063809630cc61d80db186e034c613808700c615c461f4063986a033c51e80db186e30ec0c180631861060e0ff868501bf19dc1844063986a03445ef817901a6309c0678a3d01b630dc06f8c250456018c2f140df8086034c0678711146502762b8809c810f03445ef817901a6309c02780db186e0f4405d85730ae230f461f8559184a0f7406f866b010d037e1838c311872010c1c48346810f036c61b80d3184e15c461f80cf147a1b2c031c4eb142d012e61d804b00c630d40438a3d01b2037c613408780c630d406f8c2701ba021a06fc2310456027606f8c3e80c7036c61b83d1013a1a1433b85f100c6309c06980dd15ae2f7c1da805c80c7036c61b822f046208ac6178c3f184a060c56b81af1862018c1c28209147906be2208b8508c211940a581af17990826052831106ea0d3a0c1c255019e201461f80db186e018c1848c30813b00dc06d8c37017610041da83b315ae30c40698c270462089a025c00315ae034c61380db186e15c42b98c3f187a140c50b400381b630dc61d83d1006e02ec052807100062e0402581830bf20822001c0db186e30ec1e880bb014a028c04e800317be035c57f8a3d184e0124112807380e62bf45e642278ae630fc0318c3c844b00dc06d8c3701761a0c2008571070a0ef461f80631861002e51e80330092309c03880db186e0f4401b80bb01460ed4044840104321a0c5198c2500e6002c7158bcd059a30ba001c07101b630dc61d83d10336089432f80070006089c61a83b50751089e0248a3d01b6342c18c837f0702133461e85cd0a821ee2112c03701b630dc05d80a504131a0c20083bd18622dac61c40379872036c61b80a5006e082461e83670449082601b8359041a00dc0528c3f041208965b58c3084431754617420981b630dc1b48a3d01b215c4613403786b2036c61b803718660d6c7708c308403086406fc5591849036e06d80df03b728f4043cbdf0103048c595405d88122caa00ec01d00ba00bc040405d80ba096c00e85410b7a20840a585d1050201b414b8021044a1b8c37481cd0c7e18cc2f382210406089c1008e930af608dc10480c700660b9c04385f30c5615840ed401d98120c941608009061a0c54410869100ba007414481150b9e020415e84d314ae14140f386bf04c616c40ec858b06660a9c246841512b10a9e19982a712e90cce2438489054e2532198c53b04b6073c3034325981210d4112431f9b2e00ba16ec2c1061a002214bcd7f1811089611283b711f908962438670813325cc44f8099108226b40a3c59d05b9026644f8099028e17442038989135a02140e789c3052e1b143498d1d1335051e04c8407131225cc4cd8415044a26b204ccd9711d2002404c89ab113e051c4918325063e26b2192c62f053207044cd8ebf134d0c7e13389ab1312270c18f82df1d520b444d381290ea10c7e6cb88e9063e38544d3431f8e1a29ca0a3cd9711d20b5c0a3859d1359051e0a3899a85d7326c3668ba28507068c51382fc84db26bc0b741b388c212aa0d2c1a5017101b63bc821304da01b40d9828280db16e417582bb00d903de17582bb01ed0c3e6c98bd485070aec14142ed834e35f43c6816a85cf17441df42b994aa30bc0fb8c78856f2afc1428ad684bb097442742b588a60022159c675087610fc210849c8553296c530846514190a5e35189c309d109d624c8487082a0e1c72487050e161a3435784bb08d909c62ce86c10c7e19f451783c1044d083e0ff8eb1088108362818e3283ff0f341d986f083fb02846f541ef89da00c4311877f03fe07d408e89ec83930f9c2b5407d8b1e01f20dfc4f7087506de61983db187506ce7268ed5059d065e693830e826704cc17f40f7841e16e407b4139959634bc6fb413383de0322096c899033a1f72083ce7d087903f6197843c819316dc71e4099935612244b9407d8b26165c15a405b95fa065c02d405d8c9a19e443f405b883a0cc2017c53d0b7a0084008805b00ba17dc16481a7070615bc38882d5027a0a8c0e881bf080e0604004802f05da13742128a671b32376425985bb0ace157202ec1a7070624cc04886cf01f9016e01081cd002217dc0048c8d1afe) (ReplayFast.packedGroup 6 0x1de17b880480eb1dc40d380090546101420185790b020c02038c59f1b9101be16d80f0805f01bc0178d2d0b4601ba017cd9700de00bc3a386e30c7e01d40e6807080eb0084037407180e201d436b406f80de01dc079c2b500a101de03b872b0e961e3c0a387c280ef1d2c03787c300e201d40e7825b0a76088c32084070d721e741b7878e80df01dc028800905820b7415e845103ce01bc01c87610eb203cc3ae40778f861ef43c7807700e20d5c34086db0a76023c3a540f99b2e0042079c56104e9036e2b080da81e3134c296833481db12b425e84f3095a3a746b6805903a609f413080ed03361bba076c05115aa032c0748eb30216049c290828e81d32234017888881cb2d845de811d17ed038619b8b7f099101766c9805c81b71c0433e8acc81b3106c73040d78aae2942068c3fb1cc1033e5b98a21023e2c72065c84d005e213a064c6b31bed02f6299843e81770b8472a405598a60152054c0a90255028603d85f4813f3af4471409d9726294c08f8b388113022448e831f1231018e16d806281130b7448d82c1057a22a4043c1e70071020632386be80fb14dc41740798d562652027c04f109d01ce29d84e880d70cdc37e830080d301a41eb83df196901a665983d91985018e24885de80bb0bbc18040558af20b3a027c1cf11cd012e16d808301c2058430e864480931cfc3394043833208f201fc47719c900e60ec8000806729940f98c5c805700ac15e8032806f15dc5324033918e00cc76c802b0582008a019c2dd0057260418f89848047079c000400b860637b417f4007820231e2001c3711a15000601c8001186e377c61c40018006001c000803317be068c3d38a3d1b862cac00b811f022a2e02001c0011ada00cc5ef8003000e06ac0c4800a800f00040198bdf165600ac51e811f170230e40c480070046055c08c807d026610f422c40238086000c0114007800200ac00180071862010c011c6fb0f0a28ca003c00100662f7c0b28bcd005628f461c84c1187612d40038c3508ca083a003c03317be00040158a3d018e2cac0b28bcd01d2052c0118c33079e013c2aa81c1184a28cc2958006805735b40004023800235b45958a3d00662f7c08f8b8118722c6c015800906fa30f4011866300b9008e0198bdf147a047c5c081891872046458d800906fa000403c8003069a04442a18804801701545c04001800230e2003c2f7185d00060038c31001600fc56b803317be000c0c48119022a2bf4595802301ca2f340a88037147a012c61c806308ba130461d8001186a012461f806905560882034c2f71d75018e0c48063023101762b68c3e806f00cc5ef8189022a005c01b404b809630cc0198bdf16562b5c57e8bcd02a200fc0c48115004604640038c31000630e41c48c3d0a82017461a804900d2147c04c806385ee032202ec53103d5012e0198bdf16562b5c57e8bcd02a2062408a80e5000e30c402583711871012e6d98d0b1876000461a4049848a0fb46dd403f800e30c401f8c3d00120e2461c403f8006001c618810f0eed001e001800706b20da40358a3c800f001c01cca3d165600cc5ef811f1702062469e8118800f2b5c01b8015002e00f45ff803f187a138400380ed007230cc1bf8c3880730ef401c803317be0cf418380f9065601a4330833f0cce30ec0c7844316362e0201fc00300d60e5461c4033806600fa01bc0031a0500ce57e8081147a000c61c8dd31aa630c45e68b2b029a363c61d800706b20e441bf8c37036e032c25b80371ada2b5a003c06b0007000c0038bcd009600cc56b4007800e000c0a581fc8007001c0018bdf00922e0406b8054809303cc58d4003800e02840018c2f00c600fe5c0811d165500de1de8cd31709000e01f8c3b01b630dc0248ad7033e00fc61d817901b630dc25b807107a200dc05d86210c4e197420085d5076a30fc61a8559046a000c2fc804f1865012606d8c37007e30ec1e880070176028406780d301a228f46138bdf009201740318c2f045e067c039862080c703cc720405d81a2033c4e6403f80ba027401f8bdf000e02840678ad70112018c61880db186e033c56b809d000e00fc5ef8087170a17bc309809f054a0b2c2ff8b81025e2f3204fc0d9007e0bea04ec03f01b630dc02e80d9184e15c461f826d05f5018e01f8063147a30e406c800705f60a94005c00b170102260a78deb1799021e0bb8175185e0a945c0406380b2017601f80070b2a1644050810d139900fe0528b4b187100ce0a88b2a8017354c02a40079872001c0058c3300962b5c019805d1862036c61b83bd007d01766a98032807f035c5ef80db186e0f3c01b80bb031a12d401f84008067001c052803316962f7a025c0cf01a2076a019c0811479002e00380a5001600cc56b80cf01a62012019c0a5000e002c61e8a851862036c61b83bd0066309c06e804b0ada30fc67b8c3101b630dc1de8007006e02ec2868471186a0f3420084b50319012e5ef803f8d0a17c402e4033800e036c61b80a5001615cc61e400b86fa07946e3400781b630dc0528c3b000e12dc5ef8c3901ae037451e8c27001630cc1c2837d041a0d541d884fc8017028405180a501b630dc61d84b717be146456b80d7147a03746138c39001630d401983bd18620c4c1c28a330712027a019c00b186a028405180a501b630dc25b8bdf0a32)))) (q (q (ReplayFast.packedGroup 6 0x1641e482f9006100be133827d00260a8c18f800f0b7a02146bf86eb0d5e151c03681810cca046c02982130e2234e401e802f05da383c04e81ef06a600440cd8e1d11bd014e00982a300da060408d800f0b7a151c0428dfb07920bd40b78d6d006100be00982a300da060408d800f0b7a151c042803d07920bd401840139b2e004a012c0c7005d005605b805480270c7c074800f063e16f40098085107a226c22a806080270c7c00480130042003c2de8547004a28dc0e680950a6a076400a8b3115b20c7c6c58ec102b6087c3ec4025801e168c18f884d11ca1fac30685350161004e18f800900260056149842706e5003e18f8025001e099c134801500a605ea007c00f00a700942a08021034e054401cc3830289003e18f8d97004a17dc01c85d10c1a0a4c1b985a9001e138c1b28d2c807300e4009c541002500e6012807b0072014c007835f0029014e6cb80210302045c2a0831f1c021b8c34686e5004232ac097861500c6031468e88170fb21fac69f810b00a500e66cb802500f600842938039001e149c760831f1b2e002401280210a4e136c2df86e90c6609ec01c813f0302045c16489d30dc61a34372807b039a32ac30a80631a3a11b406288170fb2006c12d8d3f059e2f2c10183bd05e6048c567401b8e2208442aa803d09ba006a062c2db029d018e18f859b00c6222201cc31f09b616fc00886d10376005407d89770b8620b2009c31f002500960108d97018a0c7c26d80ef0cb609dc0b081550a82264401285bf054200e4020415581de07040948d97063e136c0ba876b093235e416f81550a4600420bac31f1112256c2a0825b048d058606280ef0cb609dc18f8639053207ec0aa8025093219ba077cd97063e03a626d8d4717860c7c6a384db0b7a166c30c8e010dd61b9435780ef01d2018e4ad8063105903be18f84991bee1ad41fd8816818b007470086e30d1a1d3c077801d1b2e00843a78161063e380437086971322237c062835d02ea02220b0c0211c0200740bb826702c105de18f85bd1b2e055424c80e905ae24320b0c16102eb103c0084161863e1a8407d897682ab0c7c6cb84db02aa17b42a085bf0dd61abc0b082e10f6a23020b0c31f0f6a23fa0aacd97063e15046b4839a82a3299c249839b05be35f43678932828b0c5c49940ef863e186430a80ef05b6051444440ef863e03bc416414f947222220a2c48b09320c740aa846c81cf386c00840d588ee0042054c54b002101060fd8040802b002422680bd002a07440104093889a0aca038c01d178501a628983d500d1016e02d8d9711cd016e02d892104c60b84038899901aa0042038c9991b2e239c02d892100e220fc16c80e7019a261a043c281010e026202dc05b133201c4008841b0db201b447380931352379c73083fb12e1024e03886d9002201b44738999034e16cc203898680b7227441f83c90152024c4d480090576053c473841d083209944b8899900b6020c1fd810b158902a63688205113a096c41f82db12e2025404180af136626d41798d93028a2892049c7c502a2003e20e80090c6a003c2268c990152024c0d18140815300b405180a882a301c441f8987113a0b6c066899880e305440d3899900e239e44904071880e261c0b088e7113a0b5c17082e50bd601c44b84151935205444908299029d05860d382bb1ace002c069816e82a3365c47383051331053e0a784991331053e4b88987072e22740b0801102a20b5c0a7892082c322741cb8987090e056441f89711c2a248416b874c82b30b6c3a14151882e121c0ef414f930e25c424b87b50d661ac434f8cdf00da397c47381291d1e34d207acc7f18fa11945e8405584220152039c0e9025a142c6428898807303ec008c009002200e4023c45300a100e60238011057a0b0416e81e700e6233c01c814881b70b7c0ac407380e6235c17488da80e7079c255810b01b600e407a40478022014422984ab0536262c00882bd058223642ec877c802301cc18f8011029e069c03985a311221504023825b0abe158405f89a307ea13640108a6705920e0c6ec87110ab9053e448899d00e6168c2a0825b017e0fec4b140739126259c4d2801100e625fc20389a11bde0b4c07cc53b04b607b2039c9a512ce0c8c44981cf00e626944b38323091a1b143498d1d131d01ce03989a481ef017c1e2839281b717645cf401181ee0b7407c80f700120044160805108a2114c00e8e370d66036c41a899f01ea350a06dc59d0b5614a406d40f981ee0af446c82dd029a268a07bc0f70dbe03dc4d28893039e167441b829f12cd03de07b80f906e503de3a78011829e0b6c448801102c2053c16d88928023054407b801082c310d40a8c14f05b2054448b82bd00460b742f088a682a3053c16c80f91225053e419814f01f220da0a7c2bd00460b743f381d9106905360ec8022827303fc09c40ad897a078a04ec623023e02b404e40ab848a0ac2053c0a7015612c20a4c14d02920b042938034829b0524160814d0792243a0a6c99702920144004845308a200744bc82c112ba0c8c39982d71115052604c831f132d04ce24a8e60825f166c33e402f805e3542095c02f0c05049e01785f882030f6c080411194ba070a087c49709422342086c44f00a1008e16082dd0045040608083df07a232f2080ccb907a6330a078c58902b1) (q (ReplayFast.packedGroup 6 0x166cb805d001217dc1338005002a1372002c00504ce17dc004844d14ea00540d78140800b016c133800500d6055401e8053005e042c007846d00961a542498611082101ae13381a7027a05ac16a8d3904f9012e20a810b0d160c8c074813d01b60b42024c00f023602fc065809d00aa299c191810b1d5d001603680090bee099c00a805d09ba00146fd8213017a012c16d80cb013a015402484a30d85012e007806d001217dc02e80051bf6084c05e814b00b6055402581cf023608b404e405d83460172025c00f00da099c00a85f70012137400282d11bf604a474e85550aa2084c2a980bd00d6124c0d78049017206a41808255009605dc097406b80b6052c0aa800f0996131c06a819b0b1e0574082861b013202146704005801e01b40048267002a17dc26e814b0792025417a84cb0496124c002804703322d7c03e4049819602745af8054803714fc00d8162808f032c04181248087098c17080868037006c0314031899613245dd840a8037020c032400f80620124004804702aa010c0178d970162053c085800f00360cdc035806103560b6430f89bb085d01ae00d80490012011c02180311b2e02c40a7810b001e0cdc03582f9005e055470c8dfb039a081404e82db04b626e4676406b879206ac5ca401b801e00240238049008600c46cb80b1029e042c017830105fe095400d81ab1c3237ec0da808d040a027416d812f033226c4057401b801e002402380490602010c035801b1b2e02c412a80470b5e132c1fa839f055a02642af834b1775003e00480470092010c6cb80b100d6006c0ab800f01160bcc06784cb071e07bc1268d4d0159033e6ef84ca811709fc27c89d6801f365c02382f505ee09ec00783c9050609e42c88595020901ae00d806b0116132417a827f09f229f2045c15700d7022c0248009008e010c06982f90352006c6cb814f00d6035c0d58e190cca352406740d7888e2d1c1bd84c681a7365c1e481ab18e9022e00d84c8810f042c2f2401b80360b7c2498009008e01240218d970162053c08580f10bc9006e0048047009200c4021802f0116006c04382d900c1022e00480470092365c0218301035213040458e19144a19946a48799019f035c12d809c81170024023804900620c0426081a31b2e010c01781ab01162d1c6b68db704fa18b4508408b8012011c02480431b2e02c403082630356040a043c009008e01240218d97003606ac04384c105f231d2043c0430012011c02480311b2e006c2498155010d006e0048047009200c46cb804302a238641338a251bf602343cc812f05c6006a043c0b100c206ac04382630bca04744de4087835637ca021c59f0012011c0188d9701fe00f4021817b00b201160aa85df0c96187c02940438012011c07f803101d200c400480471b2e03fc70c83c9012a099c01e85f7009206d40218d9305e637ec00dc711008a006a021c0ff017e096c02d82c90646182c56f8b8d021601f2018c1a71266038416081a70086132c49981531ada3b140b4800902622bf4018805b010e022c08e8a2109c22862045c9eb09c227da043c123023e033c2708b6c8087069c499810d01a6387c05280a302d2010c0d38169126604340698e1f0606022c05281930ee201b414e829508e60f1c6ee8086821b069c0b48933021a2bf46b689d7032206560ca8249059a071a0c8c1a702d224cc086866d0ee2145c2ae84df0b2a34dc13e410d834e0c0412f81690326367c12289331aae1dc42c08ddd032204340dcc58d0ab904360b481930602367c6ee819108e6355c2ae859504fa343469b403b926634a40d38169062e00ec57e828681c30c0c069800a809304340048d9708ce113407080490dce104c14381a9034606e430480850a8e08ca0dcc1a305f20bd40d480090826119c197832d089a19cc20f855b0b2606e458f825309ba02e475b855c83cb323c2328bd283bf004c21d41db88fe120c07741d786b20d120e8c46119c9004623c8010838711ec00841c188fa00420dbc3af002104de09b8010835f129c00841ad895200420c8c475002104f609e8010817b113405e4015814600520c1c191061d012e248804a82ef03ec08d82db019905560bb8183083a05543398008835702c4170806082772f942e38bf0810f04ec008400f801e021a02dc00f00b501e6007807880e7003c039419f801e085a0ccc00f0a0d013e007804e813f003c04f407d801e01f20c7c00f04b902660078098825b003c0964189801e172a0c1c00f090905ee007823a82f3003c3564177801e0fe2089c00f022505d60078eac82c3003c6e04155801e35620a8c00f0f3d053e007897a828b003c46a413f801e2442097c00f12ad049600788c48237003c43c40fb801e257a077c00f12d903a6007881a818b003c41d40bf801e1f72058c00f1199027600788828127003c44c4071801e238a032c00f1201018e007886080c3003c4844059801e1ffa02ac00f1119014e007882e807b003c3f6402f801e209a010c6bd0249004e20e8010801f004c6cb8021001e0c7c194889a8027003c6cb85a31a5a1b8466f854100420c7c009825b017e0fd474a891f11ca0b5c1c5802f0926299c038402f8b4634b43708cdf071600240108013063e024c032829a8043003c2de806d010a151c6bf86e90c6600bc12a8d93004207340c082030236) (ReplayFast.packedGroup 6 0x12645634003804a003400785f70042002c3218017012a0674001816115a22b8c0438edc8007003400785f70042002c1338015000619940564003801a004c00180d4804b003c012805a8043005c007805b02f6006c01080258126051c077402180b6167400fc19d02aa003436e86f519be1874357815f1bee04a409f819f028a034c1c5401b81e2031200bc07d001e005c00c84990189000e00980090a9e077c07381bf0006147a005c267002a13640d9818d018605cc17180130c120fac2ae81c10016097c0ca8300802f016c007801702aa006406280f901d1005e00b80be803301f40aa805b002e020c0d880c901dd005e03e80470216016c2ce8093025a01cc6fb815b0041003e002800d080e0554004844d001e016c2ce817b008a005c37a861d0036066c067809f06a1005e00b800d001217dc05e8269000a101c02d817b0c86136422681550026012c21c8143064202a40e083eb028207740e581cd0a76344200bc00d001217dc05e80190e22003400480bd003200b42ad4005801a101c004807b017a00a4002821300e900366cb800d072e005c065803d009e0afc092401780b6005c0068043005d005e02c82e10b5e00e4161800d02f6016c71b864904c60a2c0ea839706760a340758e210a761c141c5817f0176158c2b285df0d1e1ae404784d5002e015402f811a802f14ec71b863104b6073c51782030cb20c9c012400d803e00ec01580b308b2365c024811904fe005c00680ed00b9005e17a82871ada05ba006c02b0166365c024806104fa165c13f80170232007c22c803b00b20b0c0068d6d03c202cc0b681d101aa15542a78252801b00341434061805602cc0518d970092007c22c803b00b20b0c681805d0122018428a824503c2325a030c7270a29017602c8241049e09345b88097009e07e41708c60809300ac05980a3003e016416184591a920464143819b14fa0bd45a3818f03560b8409282d70b3e0ff4038402b803e00ac05280b5072e116402481811a920454143819b00ba365c22c8d9f00b20b0c01c86a91882063c17082d7028a3214038405d9b2e2972024c01f08b200ac6cf80a500122c84024805d0a2a078c0f48019005a07142b3834d0aba0ce41ce83e10135017601580a51b3e007c22c80591642012402d8d6d15aa024c04e8055023603dc065404980b20b0c54482150032340c28a402b803e016401c805b072e012402e82d70bbe1ae4347802b029e035c07d402b893200ac02f80ee80bb01840494049803e116401d8c9308260aec046865101c900ee00f8059058600c40d980a7031a103422c803b011a02e409b81688077097c1f981b707d2151c26c855d042a006401682691a06182c04d4031816634ca00fc01f034e00243b884050436060c26e80ab080602146cb8031097e00ea00fc00f02960164161803914ce124c02d8d970092038c16b864900ba187c00f40618932015202cc06100b2018c03580650072016c0c4832306de1b143498d1d027d018e0358063039e016a02cc06100da01640318065028e016a036c06d019a003c00280b1007a022402940b1801e02c420b803905b60b12066c59f0072034407f80cd02f20382066c0cd02720b6c04940d1807200f40748053018a105424c80d08163015404480ca80c30184035802f00b6010e04e8147025d00e60aa806b01b6174402d853b00720274097825b039e09c4324814f0c3e365c058403982aa007402d853b00d6036c0d3848d0236096c02183f5007215ec10d8b210da604a476f80d88087123400e815501f601ac06d8a670926365c02180d8813f10dc0674089832e0d72040c09901260224038809f05c2098c145808114ad03c601e8053060a0162070c14b00fa015416d8c0081b70184246806481b3123409240d3892602a2057c4a1029101d61338074811f05c427281cf0235021e0c38d8080f300a413981bd037620a46c040759052360416a406b80d601b4043865101a601d403c826704fa0f240d9816104b62e4417c86cf02dd01d607080d300d6036c043805b00ea03ec1fd81610a76096c353407581c2034c24a806d011e034c036826704fa0f2403a81290d320fec092408f80d6036c02d808709721adc2f3808f01b202ba047c1250a76023a070c06b00da0a8c22c811901c20f2476e80d30366058407240e180d601b4151811908b20074094813d036605d40b08469177a1a7c03c86b31c3a066c07240db83b602ba03ac26705aa3b7469c816680d701ac1338e13026a01d40428a6709b2377433683f31b3e15741668d7c819f033c26440d78646130a069c13d04ce384a067c2af1bb9021e043805b00da052c03a84070091021e0438093092e033c043811b0226016c04e8323003a34c40494087819e007404e80930236044c02d832300aa017c1e1868d07461acc72b8086819f02bc049847f00da032c0898055083604ca057c13d0026041c09e8e5a811b06840d2408b83ca3222043c13d03850216043808500b602646cb85ab011605f4065408b8012026426983b90d921a2435d86c10e121b54198811b02e215d42eb82c70139021e2b08098803f007c058405d9d6604fc0a2814f05c23a7a022c17b00b2011401e403180620774377404b8166068c0d684cb0992377c6c98009071e0ddc0c1830102ae00440e1858f0b26153c28d81e903dd))) (q (ReplayFast.packedGroup 5 0x4c3524019800213bc27a80190d4a2e64009c395006e04840094019800a0034033837d18f1004600784eb03d200440058017800200141be837f002e006463d84ef18f10066000801909de01dc5f440198032327200bc01709de00660fb8a64802f066c18d4011801e13ac0f48001000a00343528e830022002c1ca838f006e004c25b8c8109ea3242009c0050f76004c5f282f71cc5004e27a8beb05ee00ca007c0030026090c37c83e300a2002413c800104a200cc402837d001e000c0068005002609e416e800900a2114412186f9033609441f18805071e00742ec814908d61124470401598f2074c0f881f50572305c6da8c54802700140598119172a0bfc1f1836a802305241cf88d0800b000c00682df05ba0bfc17e819b01ba365c00b83a3063200140088013021e005412280231d06052408488e08027000c00682df05fe0bf406e8017000a00446cb85d905ba079c2cc814d015d004600182dd002e0c6400480511b2e17640f382df05fa0bfc06e8013029609ec2cb859104ce00442e481650a4e0e541c4838f04fe081c0e6825f1ba208a400c8599030a006a00cc00305ba002402884511b2e006400b83a305be0bfc0cd800d003e015c0a488c30b6a238200fcd6911ca23042b0821c8037000c16e80170632365c2ec81e705be0adc2cc8101004608e414280c1172e049c2f78b848033232402b88ca80270b7c00982fc802f0b7c17e80170027003417f836d0025005e16f82fd05fe03740068015016e028401881a1002e09ec2cb826b007d005e00680150062070c001800d002a00c400480511b2e176416f8b69002e0bf4122822905ba008c0268019072a0e241c782a901ea01a404580c7025619ec00d80af03b2043a00dc30919150066001801505be0bf4122823f0372172200bc003001201441be8034802b0b7c17f82fd0027037412f400f89ea398c2bb400d81e6000a005c05100050016018807e8007365c00a800f039a003400480030b76190c00581550bee026402d80050792004c01380e702c2005c34e80190252181402a806f00a5006602d80030132003c0e6801719be3acc6288a24802f1afc572401380f2004c686400f801e09f200ac003010a002400185bb001605ec759805b0b3a006c00c801f0101003e0068009000616ec005826704d217dc28885970c6a006c0bd81551d66016c2ce80e702c201cc0ac808080170034035862f08de09dc0204003801a002432185f7022e000c035862f08de0acc13b80410b1e03f421e81bf1b72354c1b8851f0ace15a4046816f0d9e07ba001c00d0c86045c2fb800f002e008404a800b000600f402980c50216) (q (ReplayFast.packedGroup 3 0x4003814900120014006805105fe11440cd801d08d5002e00080070292001400688e10bb209ba000c0030012003c00285450222005400040078012000c0288007001e13ac0f4800d0016176400880170d4a0e5401b801307921402009c003001e13ac0f486a500020bac27a8b99024207cc1fb813a8023000400280170f75002e003800f09d60014005856b016a0fcc1f88119149e31da005c00f09d6004a003c00f09d607a4008800b000e004e2b583c90d51001e27580050ad607241e583ed07e231cc6388c6f000e0c2c1c481d718da037c33440118bb2003c27581e90002001400680110016006463d8ba300ce) (ReplayFast.packedGroup 0 0xc1608d97001e00041e482f103160a42000c0030016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22531 : (runProg 6 (evenMask 217) (s22531,get4 s22531 0) p22531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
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
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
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
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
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
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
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
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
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
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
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
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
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
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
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
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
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
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u53 := (R u117 Z2719 117)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u114 := (R u126 (R u118 (R u117 Z2803 117) 118) 126)
  have u102 := (R u126 (R u118 (R u117 Z2806 117) 118) 126)
  have u86 := (R u126 (R u118 (R u117 Z2807 117) 118) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s22531 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4991 u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u20 Z992 20) u28 28),Z6761,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z2052,Z7494,Z2052,Z2052⟩,Z3388⟩,⟨⟨Z247,(R (R Z5271 u86 86) u114 114),Z247,Z247⟩,⟨Z1341,Z6867,Z1341,Z1341⟩,⟨(R u62 Z2354 62),(R Z7749 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3677⟩,⟨⟨(R Z465 u26 26),(R Z5540 u102 102),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z7050 u74 74),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,Z2644,Z3880⟩,⟨⟨(R u7 Z722 7),(R Z5768 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1854,(R Z7217 u28 28),Z1854,Z1854⟩,(R u57 Z2940 57),Z4486⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5014,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1098 u54 54),Z6785,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u121 Z2119 121),(R Z7563 u44 44),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3469⟩,⟨⟨(R u71 Z320 71),Z5419,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1376,(R Z6889 u74 74),Z1376,Z1376⟩,⟨(R u63 Z2413 63),(R Z7787 u44 44),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3737⟩,⟨⟨(R u12 Z551 12),(R Z5575 u114 114),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1712,(R (R Z7078 u44 44) u74 74),Z1712,Z1712⟩,Z2663,Z4083⟩,⟨⟨(R u96 Z787 96),Z5821,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1870,(R Z7255 u28 28),Z1870,Z1870⟩,Z3018,(R Z4590 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5049,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1161 71),(R Z6814 u44 44),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2204,(R Z7601 u44 44),Z2204,Z2204⟩,Z3530⟩,⟨⟨(R u7 Z338 7),(R (R Z5458 u102 102) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z6909,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2487,Z7830,Z2487,Z2487⟩,Z3776⟩,⟨⟨Z644,(R Z5681 u114 114),Z644,Z644⟩,⟨Z1773,(R (R (R Z7133 u28 28) u44 44) u74 74),Z1773,Z1773⟩,(R u56 (R u20 Z2684 20) 56),(R (R Z4218 u86 86) u107 107)⟩,⟨⟨(R u65 Z849 65),Z6723,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1942,Z7290,Z1942,Z1942⟩,(R (R Z3093 u28 28) u64 64),(R Z4686 u114 114)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z5233 u86 86),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1235,(R Z6845 u28 28),Z1235,Z1235⟩,⟨Z2295,(R Z7701 u44 44),Z2295,Z2295⟩,Z3632⟩,⟨⟨(R u71 Z370 71),Z5489,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u63 Z1566 63),(R Z6988 u44 44),(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2576,Z3858⟩,⟨⟨Z677,(R Z5725 u102 102),Z677,Z677⟩,⟨Z1824,(R (R Z7167 u44 44) u74 74),Z1824,Z1824⟩,(R u63 (R u56 Z2830 56) 63),Z4343⟩,⟨⟨Z961,(R Z6743 u74 74),Z961,Z961⟩,⟨(R u71 Z2007 71),Z7421,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3326,Z4954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4995,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1028,Z6766,Z1028,Z1028⟩,⟨(R Z2078 u102 102),(R Z7508 u44 44),(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3427⟩,⟨⟨Z270,(R (R (R Z5279 u86 86) u107 107) u114 114),Z270,Z270⟩,⟨(R Z1362 u28 28),(R Z6874 u44 44),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u62 Z2362 62),(R Z7754 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3696⟩,⟨⟨(R u12 Z500 12),Z5549,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u1 Z1666 1),(R Z7056 u74 74),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2648,Z3884⟩,⟨⟨(R u71 Z736 71),Z5781,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1858,Z7227,Z1858,Z1858⟩,(R u57 Z2947 57),(R Z4515 u102 102)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5021 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,Z6790,Z1129,Z1129⟩,⟨Z2145,Z7581,Z2145,Z2145⟩,Z3500⟩,⟨⟨(R u71 Z325 71),Z5424,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1385,(R Z6893 u74 74),Z1385,Z1385⟩,⟨Z2431,(R Z7799 u44 44),Z2431,Z2431⟩,Z3752⟩,⟨⟨Z599,(R Z5656 u102 102),Z599,Z599⟩,⟨Z1734,(R Z7096 u74 74),Z1734,Z1734⟩,(R u56 Z2667 56),Z4114⟩,⟨⟨(R u96 Z804 96),(R Z5841 u114 114),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1894 u53 53),Z7262,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u57 Z3022 57),(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5212 u86 86),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1169 71),Z6823,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2212 u44 44),(R Z7623 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3574⟩,⟨⟨(R u7 Z342 7),(R Z5467 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1473 u61 61),Z6915,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7845 u44 44),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3786⟩,⟨⟨Z651,(R Z5696 u114 114),Z651,Z651⟩,⟨Z1790,(R Z7143 u74 74),Z1790,Z1790⟩,(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z4235 u86 86)⟩,⟨⟨(R u65 Z856 65),Z6729,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1949 u54 54),Z7311,(R Z1949 u54 54),(R Z1949 u54 54)⟩,(R (R Z3119 u122 122) u128 128),(R Z4922 u86 86)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5250 u86 86),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z6852 u44 44),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2318 u61 61),(R Z7729 u44 44),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3644⟩,⟨⟨(R u1 Z392 1),Z5501,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1574 u32 32),(R Z7032 u44 44),(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R Z2586 u54 54),Z3862⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R (R Z5732 u102 102) u114 114),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨Z1831,Z7179,Z1831,Z1831⟩,(R u117 Z2864 117),Z4362⟩,⟨⟨(R Z968 u84 84),Z6748,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2016 71),(R Z7451 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3337,Z4959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5003 u102 102) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1064 117),Z6771,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z7518 u44 44),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,Z3439⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z5286 u86 86) u114 114),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1366 u28 28),(R Z6879 u44 44),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 Z2368 62),(R Z7762 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3712⟩,⟨⟨Z531,(R Z5557 u107 107),Z531,Z531⟩,⟨(R u65 Z1689 65),(R Z7063 u74 74),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2655,Z3955⟩,⟨⟨(R u71 Z745 71),(R (R Z5796 u107 107) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1862,Z7245,Z1862,Z1862⟩,(R u121 Z2957 121),(R Z4554 u107 107)⟩⟩,⟨⟨⟨Z35,Z5029,Z35,Z35⟩,⟨(R u7 Z1139 7),Z6795,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2160 u44 44),(R Z7589 u28 28),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3509⟩,⟨⟨(R u71 Z329 71),(R Z5445 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1389,(R (R Z6897 u44 44) u74 74),Z1389,Z1389⟩,⟨(R (R Z2452 u107 107) u127 127),Z7818,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3758⟩,⟨⟨Z623,(R Z5663 u107 107),Z623,Z623⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z7105 u74 74),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,(R u56 (R u20 Z2673 20) 56),(R Z4196 u86 86)⟩,⟨⟨(R u1 Z817 1),Z6033,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1919 u102 102),(R Z7274 u44 44),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u57 Z3033 57),Z4644⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5223 u86 86),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1175 71),(R Z6835 u44 44),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2282,Z7631,Z2282,Z2282⟩,Z3589⟩,⟨⟨(R u71 Z362 71),(R Z5474 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6943,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2507,Z7852,Z2507,Z2507⟩,Z3826⟩,⟨⟨Z657,(R Z5710 u102 102),Z657,Z657⟩,⟨Z1814,(R Z7150 u74 74),Z1814,Z1814⟩,(R u118 (R u117 Z2749 117) 118),Z4321⟩,⟨⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R Z6734 u74 74),(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨(R u7 Z1986 7),(R Z7354 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 Z3193 62),(R Z4927 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5258 u86 86) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1277 121),Z6858,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2332,(R Z7735 u28 28),Z2332,Z2332⟩,Z3651⟩,⟨⟨(R u65 Z424 65),Z5524,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1605 u127 127),(R Z7040 u74 74),(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2623,Z3868⟩,⟨⟨Z705,(R (R Z5741 u102 102) u114 114),Z705,Z705⟩,⟨Z1846,(R Z7192 u28 28),Z1846,Z1846⟩,(R u56 Z2888 56),Z4384⟩,⟨⟨(R u20 Z974 20),Z6753,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u71 Z2022 71),(R Z7470 u44 44),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3373,(R Z4968 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5007 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,Z6779,Z1079,Z1079⟩,⟨(R u57 Z2091 57),(R Z7529 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3449⟩,⟨⟨(R u7 Z316 7),(R Z5296 u86 86),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1372,(R Z6885 u74 74),Z1372,Z1372⟩,⟨(R u63 Z2407 63),(R Z7766 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3719⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5566 u114 114),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u65 Z1698 65),(R Z7071 u74 74),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2659,Z4073⟩,⟨⟨(R u71 Z751 71),(R (R Z5805 u107 107) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1866,(R Z7250 u28 28),Z1866,Z1866⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4571⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5036 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1146 7),Z6806,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z7593 u28 28) u44 44),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3521⟩,⟨⟨(R u71 Z333 71),Z5452,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1393,Z6903,Z1393,Z1393⟩,⟨(R (R Z2475 u44 44) u64 64),Z7824,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3762⟩,⟨⟨Z631,(R Z5672 u107 107),Z631,Z631⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z7126 u74 74),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,(R u56 Z2677 56),(R Z4213 u86 86)⟩,⟨⟨(R u65 Z840 65),Z6189,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1933,(R Z7283 u44 44),Z1933,Z1933⟩,(R u121 Z3059 121),Z4665⟩⟩,⟨⟨⟨Z141,(R Z5227 u86 86),Z141,Z141⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z6841 u28 28),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z7693 u28 28) u44 44),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3603⟩,⟨⟨(R u71 Z366 71),(R Z5482 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 Z1510 62),Z6969,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u121 (R u117 Z2544 117) 121),Z3830⟩,⟨⟨Z667,(R (R Z5718 u102 102) u107 107),Z667,Z667⟩,⟨Z1818,(R Z7156 u74 74),Z1818,Z1818⟩,(R u117 Z2761 117),Z4331⟩,⟨⟨(R u20 Z926 20),(R Z6739 u74 74),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1993 7),Z7398,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z4931 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5266 u86 86) u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z6863,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7739 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3665⟩,⟨⟨(R u65 Z431 65),(R Z5532 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1649 96),(R Z7046 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2635,Z3876⟩,⟨⟨(R u7 Z714 7),(R Z5756 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1850,Z7200,Z1850,Z1850⟩,(R (R u56 (R Z2902 u54 54) 56) u64 64),Z4403⟩,⟨⟨(R u20 Z982 20),Z6757,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u56 Z2042 56),(R Z7484 u44 44),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3382,Z4972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4992,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R u20 Z996 20) u28 28),Z6762,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z2061,(R Z7497 u44 44),Z2061,Z2061⟩,Z3390⟩,⟨⟨Z267,(R Z5275 u86 86),Z267,Z267⟩,⟨Z1355,Z6868,Z1355,Z1355⟩,⟨(R u62 Z2356 62),(R (R Z7750 u28 28) u44 44),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3689⟩,⟨⟨Z493,(R Z5542 u107 107),Z493,Z493⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z7051 u74 74),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,Z2645,Z3881⟩,⟨⟨(R u7 Z723 7),Z5769,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1855,(R Z7223 u44 44),Z1855,Z1855⟩,(R u57 Z2941 57),Z4494⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5015 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1099 u54 54),Z6786,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u121 Z2128 121),Z7567,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3470⟩,⟨⟨(R u71 Z321 71),(R Z5420 u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1377,(R Z6890 u74 74),Z1377,Z1377⟩,⟨(R u63 Z2420 63),(R Z7791 u44 44),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3738⟩,⟨⟨(R u12 Z557 12),Z5579,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1729,(R Z7080 u74 74),Z1729,Z1729⟩,Z2664,(R Z4086 u107 107)⟩,⟨⟨(R u96 Z794 96),(R Z5823 u114 114),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1871,(R Z7256 u28 28),Z1871,Z1871⟩,(R u63 (R u57 Z3019 57) 63),(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5208 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1163 71),Z6816,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,(R Z7608 u44 44),Z2207,Z2207⟩,Z3531⟩,⟨⟨(R u7 Z339 7),(R Z5459 u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1447,Z6911,Z1447,Z1447⟩,⟨Z2489,Z7831,Z2489,Z2489⟩,Z3778⟩,⟨⟨Z646,Z5682,Z646,Z646⟩,⟨Z1779,(R (R Z7134 u28 28) u74 74),Z1779,Z1779⟩,(R u56 (R u20 Z2685 20) 56),(R Z4224 u86 86)⟩,⟨⟨(R u65 Z851 65),Z6724,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1945 u54 54),Z7296,(R Z1945 u54 54),(R Z1945 u54 54)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4687 u114 114)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5247 u86 86) u102 102),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u57 Z1248 57),(R Z6846 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2299,(R Z7723 u44 44),Z2299,Z2299⟩,Z3633⟩,⟨⟨Z386,Z5492,Z386,Z386⟩,⟨(R u63 Z1568 63),(R Z6998 u28 28),(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R Z2581 u54 54),Z3859⟩,⟨⟨Z678,(R (R Z5726 u102 102) u114 114),Z678,Z678⟩,⟨Z1825,(R (R Z7168 u44 44) u74 74),Z1825,Z1825⟩,(R u63 (R u56 Z2833 56) 63),(R Z4346 u114 114)⟩,⟨⟨(R Z964 u84 84),(R (R Z6744 u44 44) u74 74),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2010 71),Z7442,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3328,(R Z4955 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4996 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1046 u53 53),Z6767,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z7512 u28 28),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,Z3428⟩,⟨⟨Z284,(R (R Z5280 u86 86) u107 107),Z284,Z284⟩,⟨(R Z1363 u28 28),Z6875,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2364 62),(R Z7756 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3707⟩,⟨⟨(R u12 Z503 12),(R Z5552 u107 107),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u1 Z1672 1),(R Z7057 u74 74),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2649,Z3885⟩,⟨⟨(R u71 Z739 71),(R (R Z5790 u107 107) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1859,(R Z7238 u28 28),Z1859,Z1859⟩,(R (R u57 Z2948 57) u61 61),(R (R Z4518 u102 102) u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5022 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1132 7),Z6791,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2154,(R Z7584 u44 44),Z2154,Z2154⟩,Z3501⟩,⟨⟨(R u71 Z326 71),(R Z5425 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1386,(R Z6894 u74 74),Z1386,Z1386⟩,⟨(R (R Z2448 u107 107) u127 127),Z7801,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3753⟩,⟨⟨Z609,(R (R Z5657 u102 102) u114 114),Z609,Z609⟩,⟨Z1735,(R (R Z7097 u28 28) u74 74),Z1735,Z1735⟩,Z2668,Z4115⟩,⟨⟨(R Z806 u76 76),Z5845,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1895 u53 53),Z7266,(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u63 (R u57 Z3029 57) 63),(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5215 u86 86),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1171 71),Z6826,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2214 u44 44),(R Z7627 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3575⟩,⟨⟨(R u7 Z343 7),Z5468,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1485,Z6918,Z1485,Z1485⟩,⟨(R (R Z2504 u110 110) u128 128),Z7846,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3787⟩,⟨⟨Z652,Z5700,Z652,Z652⟩,⟨Z1791,(R Z7145 u74 74),Z1791,Z1791⟩,(R (R Z2717 u84 84) u120 120),(R Z4247 u86 86)⟩,⟨⟨Z859,(R Z6731 u74 74),Z859,Z859⟩,⟨Z1977,Z7320,Z1977,Z1977⟩,(R (R Z3120 u122 122) u128 128),(R Z4923 u86 86)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5251 u86 86),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6854,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2319 u61 61),Z7730,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3645⟩,⟨⟨(R u1 Z398 1),(R Z5521 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1580 96),Z7034,(R u96 Z1580 96),(R u96 Z1580 96)⟩,Z2613,Z3863⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5733 u102 102),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1834,Z7185,Z1834,Z1834⟩,(R (R Z2876 u120 120) u127 127),Z4364⟩,⟨⟨Z969,Z6750,Z969,Z969⟩,⟨(R u71 Z2018 71),(R Z7452 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3339,(R Z4960 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5004 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u117 Z1067 117),Z6772,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2083,Z7519,Z2083,Z2083⟩,Z3441⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z5290 u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1367,(R Z6880 u44 44),Z1367,Z1367⟩,⟨Z2401,(R (R Z7763 u28 28) u44 44),Z2401,Z2401⟩,Z3713⟩,⟨⟨(R Z540 u76 76),(R Z5560 u114 114),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1692 65),(R (R Z7064 u44 44) u74 74),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2656,(R Z4056 u86 86)⟩,⟨⟨(R u71 Z746 71),(R Z5797 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1863,Z7246,Z1863,Z1863⟩,(R u121 Z2961 121),Z4558⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5030 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1141 7),(R Z6796 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2161,(R Z7590 u28 28),Z2161,Z2161⟩,Z3512⟩,⟨⟨(R u71 Z330 71),Z5446,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1390,(R Z6898 u74 74),Z1390,Z1390⟩,⟨(R (R Z2453 u107 107) u127 127),Z7820,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3759⟩,⟨⟨Z625,Z5665,Z625,Z625⟩,⟨(R Z1760 u102 102),(R Z7121 u74 74),(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2674,(R Z4200 u86 86)⟩,⟨⟨(R u1 Z823 1),Z6057,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,Z7275,Z1925,Z1925⟩,(R u57 Z3034 57),(R Z4650 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5224 u86 86) u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1177,Z6837,Z1177,Z1177⟩,⟨Z2285,(R Z7639 u44 44),Z2285,Z2285⟩,Z3591⟩,⟨⟨(R u71 Z363 71),(R (R Z5475 u107 107) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6950,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u57 Z2509 57),Z3827⟩,⟨⟨Z663,(R (R Z5711 u102 102) u114 114),Z663,Z663⟩,⟨(R Z1815 u107 107),(R Z7152 u74 74),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u118 (R u117 Z2752 117) 118),Z4322⟩,⟨⟨Z917,(R Z6735 u74 74),Z917,Z917⟩,⟨(R u7 Z1987 7),(R Z7357 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),(R (R Z4928 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5259 u86 86) u102 102) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1279 121),(R Z6859 u44 44),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2334,(R Z7736 u28 28),Z2334,Z2334⟩,Z3656⟩,⟨⟨(R u65 Z427 65),(R Z5526 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1637 96),(R Z7041 u74 74),(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2629,Z3873⟩,⟨⟨(R u7 Z707 7),(R Z5745 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1847,Z7194,Z1847,Z1847⟩,(R u56 Z2897 56),(R Z4386 u107 107)⟩,⟨⟨(R u20 Z976 20),(R Z6754 u28 28),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2023 71),Z7472,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3375,Z4969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5010 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,Z6780,Z1082,Z1082⟩,⟨(R u57 Z2095 57),(R Z7535 u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3454⟩,⟨⟨(R u7 Z317 7),(R (R Z5298 u86 86) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1373,(R Z6886 u74 74),Z1373,Z1373⟩,⟨Z2408,(R Z7767 u28 28),Z2408,Z2408⟩,Z3722⟩,⟨⟨(R Z545 u107 107),Z5567,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u65 Z1700 65),(R (R Z7072 u28 28) u74 74),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2660,(R Z4077 u102 102)⟩,⟨⟨Z758,(R Z5809 u107 107),Z758,Z758⟩,⟨Z1867,(R Z7252 u28 28),Z1867,Z1867⟩,(R u62 (R u57 Z2966 57) 62),Z4582⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5040,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1148 7),Z6807,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),(R Z7594 u28 28),(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,Z3524⟩,⟨⟨Z334,(R Z5454 u102 102),Z334,Z334⟩,⟨(R u96 (R u90 Z1421 90) 96),Z6905,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R (R Z2477 u44 44) u64 64),Z7825,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3763⟩,⟨⟨Z632,(R (R Z5674 u107 107) u114 114),Z632,Z632⟩,⟨(R (R Z1764 u102 102) u114 114),(R (R Z7128 u28 28) u74 74),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,(R u56 (R u20 Z2679 20) 56),(R Z4214 u86 86)⟩,⟨⟨(R u65 Z843 65),Z6197,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1935,Z7285,Z1935,Z1935⟩,(R (R Z3069 u107 107) u127 127),Z4666⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R Z5228 u86 86),(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z6842 u28 28),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7695 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3611⟩,⟨⟨(R u71 Z367 71),Z5483,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u62 Z1520 62),(R Z6978 u44 44),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u121 Z2547 121),Z3831⟩,⟨⟨Z669,(R (R (R Z5719 u102 102) u107 107) u114 114),Z669,Z669⟩,⟨Z1819,(R Z7158 u74 74),Z1819,Z1819⟩,(R u117 Z2764 117),(R Z4334 u107 107)⟩,⟨⟨Z943,(R Z6740 u74 74),Z943,Z943⟩,⟨(R u7 Z1995 7),Z7400,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4932 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5268 u86 86) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z6864,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7740 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3670⟩,⟨⟨(R Z436 u74 74),(R (R Z5533 u102 102) u107 107),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z7047 u74 74),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,Z2640,Z3877⟩,⟨⟨(R u7 Z716 7),(R Z5759 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1851,Z7203,Z1851,Z1851⟩,(R (R u56 (R Z2904 u54 54) 56) u64 64),Z4414⟩,⟨⟨(R u20 Z983 20),Z6758,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u56 Z2044 56),Z7489,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3384,(R Z4973 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4993 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,Z6763,Z1023,Z1023⟩,⟨Z2074,Z7499,Z2074,Z2074⟩,Z3415⟩,⟨⟨Z268,(R (R Z5277 u86 86) u107 107),Z268,Z268⟩,⟨Z1358,Z6869,Z1358,Z1358⟩,⟨(R u62 Z2358 62),(R Z7751 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3690⟩,⟨⟨(R u12 Z496 12),Z5544,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1659,(R Z7052 u74 74),Z1659,Z1659⟩,Z2646,Z3882⟩,⟨⟨(R u7 Z725 7),Z5772,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1856,Z7224,Z1856,Z1856⟩,(R u57 Z2945 57),Z4495⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5016,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1100 u54 54),Z6788,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R Z2131 u107 107),(R Z7568 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3471⟩,⟨⟨(R u71 Z322 71),Z5421,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1379,(R (R Z6891 u28 28) u74 74),Z1379,Z1379⟩,⟨Z2423,(R Z7792 u44 44),Z2423,Z2423⟩,Z3739⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R Z5653 u102 102),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨Z1731,(R Z7088 u74 74),Z1731,Z1731⟩,Z2665,(R Z4098 u114 114)⟩,⟨⟨(R u96 Z798 96),(R Z5826 u114 114),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1873,Z7258,Z1873,Z1873⟩,(R u57 Z3020 57),(R (R Z4598 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5210 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1165 71),Z6818,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2209,(R Z7614 u44 44),Z2209,Z2209⟩,Z3533⟩,⟨⟨(R u7 Z340 7),(R Z5462 u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1461,Z6912,Z1461,Z1461⟩,⟨Z2498,Z7834,Z2498,Z2498⟩,Z3782⟩,⟨⟨Z647,Z5685,Z647,Z647⟩,⟨Z1787,(R Z7138 u74 74),Z1787,Z1787⟩,Z2700,(R Z4226 u86 86)⟩,⟨⟨(R u65 Z853 65),Z6725,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1947 u54 54),Z7308,(R Z1947 u54 54),(R Z1947 u54 54)⟩,Z3105,(R Z4688 u114 114)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5248 u86 86),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z6847 u28 28),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2310,(R Z7727 u44 44),Z2310,Z2310⟩,Z3641⟩,⟨⟨Z387,(R Z5494 u114 114),Z387,Z387⟩,⟨(R u63 Z1571 63),(R Z7005 u44 44),(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R Z2582 u54 54),Z3860⟩,⟨⟨Z680,(R Z5727 u102 102),Z680,Z680⟩,⟨Z1828,(R Z7170 u74 74),Z1828,Z1828⟩,(R u63 (R u56 Z2834 56) 63),Z4350⟩,⟨⟨(R Z966 u84 84),(R Z6745 u74 74),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2012 71),(R Z7446 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3333,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5000,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1049 u53 53),(R Z6769 u28 28),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z2080 u102 102) u120 120),Z7513,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,Z3430⟩,⟨⟨(R Z294 u86 86),(R (R Z5283 u86 86) u107 107),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1364 u28 28),Z6876,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2365 62),(R (R Z7759 u28 28) u44 44),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3708⟩,⟨⟨Z509,(R (R Z5553 u107 107) u114 114),Z509,Z509⟩,⟨(R u1 Z1674 1),(R Z7059 u74 74),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2651,(R Z3939 u107 107)⟩,⟨⟨(R u71 Z740 71),(R Z5791 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1860,Z7240,Z1860,Z1860⟩,(R u121 Z2955 121),(R Z4535 u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5023 u107 107) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1135 7),Z6793,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2157 u44 44),Z7586,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3503⟩,⟨⟨(R u71 Z327 71),(R Z5443 u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1387,(R Z6895 u74 74),Z1387,Z1387⟩,⟨(R Z2449 u107 107),Z7810,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3754⟩,⟨⟨Z620,(R Z5658 u102 102),Z620,Z620⟩,⟨Z1740,(R Z7102 u74 74),Z1740,Z1740⟩,(R u20 Z2670 20),Z4116⟩,⟨⟨Z811,(R Z5855 u114 114),Z811,Z811⟩,⟨(R Z1897 u53 53),Z7267,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4616 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5216 u86 86) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1172 71),(R Z6829 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2279,(R Z7628 u44 44),Z2279,Z2279⟩,Z3578⟩,⟨⟨(R u7 Z344 7),Z5471,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1487,Z6921,Z1487,Z1487⟩,⟨(R Z2505 u128 128),(R Z7849 u44 44),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3789⟩,⟨⟨Z653,(R (R Z5708 u102 102) u107 107),Z653,Z653⟩,⟨Z1797,(R Z7146 u74 74),Z1797,Z1797⟩,(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z4248 u86 86)⟩,⟨⟨Z864,(R Z6732 u74 74),Z864,Z864⟩,⟨(R u7 Z1981 7),(R Z7322 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z3121 u122 122),(R Z4925 u86 86)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5252 u86 86) u114 114),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u121 Z1274 121),Z6856,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2320 u61 61),(R Z7733 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3647⟩,⟨⟨(R u1 Z401 1),Z5522,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u96 Z1581 96),(R Z7037 u74 74),(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2619,Z3864⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R Z5736 u102 102),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1837,Z7188,Z1837,Z1837⟩,(R u56 Z2884 56),Z4382⟩,⟨⟨(R u20 Z971 20),Z6751,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2019 71),Z7459,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3341,Z4964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5005 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1070 u86 86),Z6774,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u57 Z2086 57),Z7520,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3443⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z5292 u86 86) u114 114),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1368,Z6881,Z1368,Z1368⟩,⟨Z2402,(R (R Z7764 u28 28) u44 44),Z2402,Z2402⟩,Z3715⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5561,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1694 65),(R Z7065 u74 74),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2657,Z4062⟩,⟨⟨(R u71 Z748 71),(R Z5800 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1864,(R Z7248 u28 28),Z1864,Z1864⟩,(R u121 Z2962 121),(R Z4566 u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5031,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1143 7),(R Z6802 u44 44),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2162 u44 44),(R Z7591 u28 28),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3515⟩,⟨⟨(R u71 Z331 71),Z5447,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1391,(R Z6899 u74 74),Z1391,Z1391⟩,⟨Z2454,Z7822,Z2454,Z2454⟩,Z3760⟩,⟨⟨Z628,(R Z5666 u114 114),Z628,Z628⟩,⟨(R (R Z1761 u102 102) u114 114),(R (R Z7124 u44 44) u74 74),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,(R u20 Z2675 20),(R Z4205 u86 86)⟩,⟨⟨(R u1 Z825 1),(R Z6061 u28 28),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1928,Z7276,Z1928,Z1928⟩,(R u121 Z3046 121),Z4654⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5225 u86 86),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1182,(R Z6839 u28 28),Z1182,Z1182⟩,⟨(R Z2289 u107 107),(R Z7688 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3595⟩,⟨⟨(R u71 Z364 71),(R Z5479 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6955 u44 44),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u57 Z2515 57),Z3828⟩,⟨⟨Z664,(R Z5712 u102 102),Z664,Z664⟩,⟨(R Z1816 u107 107),(R (R Z7154 u44 44) u74 74),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u118 (R u117 Z2755 117) 118),(R Z4326 u102 102)⟩,⟨⟨(R u20 Z919 20),(R Z6737 u74 74),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u7 Z1990 7),(R Z7366 u44 44),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u63 Z3231 63),(R Z4929 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5260 u86 86) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1280 121),Z6860,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2336,(R (R Z7737 u28 28) u44 44),Z2336,Z2336⟩,Z3661⟩,⟨⟨(R u65 Z428 65),Z5527,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1638 96),(R Z7042 u74 74),(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2632,Z3874⟩,⟨⟨(R u7 Z710 7),(R Z5754 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1848,Z7195,Z1848,Z1848⟩,(R (R u56 (R Z2899 u54 54) 56) u64 64),Z4392⟩,⟨⟨(R u20 Z977 20),Z6755,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2030,(R Z7479 u44 44),Z2030,Z2030⟩,Z3376,(R Z4970 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5012 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,Z6782,Z1088,Z1088⟩,⟨(R u121 Z2115 121),(R Z7561 u44 44),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3456⟩,⟨⟨(R u71 Z318 71),(R (R Z5301 u86 86) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1374,(R Z6887 u74 74),Z1374,Z1374⟩,⟨(R u63 Z2409 63),(R Z7768 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3733⟩,⟨⟨(R u12 Z547 12),Z5570,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u65 Z1701 65),(R Z7074 u74 74),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2661,(R Z4078 u102 102)⟩,⟨⟨(R u12 Z771 12),(R Z5817 u114 114),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1868,(R (R Z7253 u28 28) u44 44),Z1868,Z1868⟩,(R u62 (R u57 Z2970 57) 62),Z4583⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5042 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1149 7),(R Z6808 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),(R Z7595 u28 28),(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,Z3525⟩,⟨⟨(R u7 Z335 7),(R Z5456 u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1424 90),Z6906,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2480 u44 44) u64 64),Z7826,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3764⟩,⟨⟨Z635,(R Z5678 u107 107),Z635,Z635⟩,⟨Z1765,(R (R Z7130 u28 28) u74 74),Z1765,Z1765⟩,(R u20 Z2681 20),(R Z4215 u86 86)⟩,⟨⟨(R u65 Z845 65),Z6313,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,(R Z7287 u44 44),Z1937,Z1937⟩,Z3071,Z4667⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R (R Z5229 u86 86) u114 114),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u56 Z1198 56),(R Z6843 u28 28),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7696 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3613⟩,⟨⟨(R u71 Z368 71),Z5486,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1521 u26 26) u32 32),Z6983,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3833⟩,⟨⟨Z675,(R (R Z5720 u102 102) u107 107),Z675,Z675⟩,⟨Z1821,(R Z7161 u74 74),Z1821,Z1821⟩,(R (R u117 Z2771 117) u125 125),(R Z4335 u107 107)⟩,⟨⟨Z956,(R Z6741 u74 74),Z956,Z956⟩,⟨(R u7 Z1996 7),Z7412,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3319,(R Z4935 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5269 u86 86),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z6865 u44 44),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7742 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3672⟩,⟨⟨(R u12 Z444 12),(R Z5535 u102 102),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z7048 u74 74),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,Z2642,Z3878⟩,⟨⟨(R u7 Z719 7),Z5761,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1852,Z7204,Z1852,Z1852⟩,(R u57 Z2936 57),Z4416⟩,⟨⟨(R u20 Z986 20),Z6759,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u56 Z2047 56),Z7490,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3385,Z4974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4994,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1025,Z6765,Z1025,Z1025⟩,⟨(R (R Z2077 u102 102) u120 120),Z7501,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,Z3425⟩,⟨⟨Z269,(R (R Z5278 u86 86) u107 107),Z269,Z269⟩,⟨Z1361,Z6871,Z1361,Z1361⟩,⟨(R u62 Z2360 62),(R Z7753 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3691⟩,⟨⟨(R u12 Z499 12),(R Z5545 u114 114),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u1 Z1663 1),(R Z7055 u74 74),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2647,Z3883⟩,⟨⟨(R u71 Z733 71),(R Z5777 u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1857,Z7225,Z1857,Z1857⟩,(R u57 Z2946 57),(R Z4514 u102 102)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5019,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1102 u54 54),(R Z6789 u44 44),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2136,(R Z7578 u28 28),Z2136,Z2136⟩,Z3475⟩,⟨⟨(R u71 Z324 71),Z5423,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1384,(R Z6892 u74 74),Z1384,Z1384⟩,⟨Z2429,Z7798,Z2429,Z2429⟩,Z3750⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),(R Z5655 u102 102),(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨Z1732,(R Z7092 u74 74),Z1732,Z1732⟩,Z2666,Z4103⟩,⟨⟨(R u96 Z800 96),Z5830,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1893,(R Z7261 u44 44),Z1893,Z1893⟩,(R u57 Z3021 57),(R Z4602 u107 107)⟩⟩,⟨⟨⟨Z88,(R (R Z5211 u86 86) u102 102),Z88,Z88⟩,⟨(R u71 Z1167 71),Z6822,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2210 u44 44),Z7615,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3572⟩,⟨⟨(R u7 Z341 7),Z5466,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1470 u61 61),Z6914,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z7844 u44 44),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3783⟩,⟨⟨Z649,(R Z5687 u114 114),Z649,Z649⟩,⟨Z1788,(R (R Z7141 u44 44) u74 74),Z1788,Z1788⟩,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R Z4231 u86 86) u114 114)⟩,⟨⟨(R u65 Z854 65),Z6726,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1948 u54 54),Z7309,(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z3117,Z4703⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5249 u86 86) u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z6849,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2316 u61 61),(R Z7728 u44 44),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3642⟩,⟨⟨(R u1 Z389 1),(R Z5497 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u63 Z1572 63),Z7017,(R u63 Z1572 63),(R u63 Z1572 63)⟩,Z2584,Z3861⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z5730 u102 102),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1830,Z7174,Z1830,Z1830⟩,(R u117 Z2863 117),Z4351⟩,⟨⟨(R Z967 u84 84),(R Z6746 u74 74),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2013 71),(R (R Z7449 u28 28) u44 44),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3335,Z4958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5002 u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1060,Z6770,Z1060,Z1060⟩,⟨(R Z2081 u120 120),Z7515,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3437⟩,⟨⟨(R Z295 u102 102),(R Z5285 u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1365 u28 28),(R Z6878 u44 44),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2367 62),(R Z7760 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3710⟩,⟨⟨Z519,(R Z5554 u107 107),Z519,Z519⟩,⟨(R u1 Z1675 1),(R Z7061 u74 74),(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2652,Z3947⟩,⟨⟨(R u71 Z742 71),(R Z5794 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1861,(R Z7244 u44 44),Z1861,Z1861⟩,(R u121 Z2956 121),(R Z4547 u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5027 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1137 7),Z6794,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2159 u44 44),(R Z7588 u28 28),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3505⟩,⟨⟨(R u71 Z328 71),Z5444,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1388,(R Z6896 u74 74),Z1388,Z1388⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7813 u44 44),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3756⟩,⟨⟨Z621,(R Z5661 u102 102),Z621,Z621⟩,⟨Z1753,(R (R Z7103 u44 44) u74 74),Z1753,Z1753⟩,(R u56 Z2671 56),(R Z4194 u86 86)⟩,⟨⟨(R u1 Z814 1),(R Z5957 u74 74),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1911 117),Z7270,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u63 (R u57 Z3031 57) 63),Z4631⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5220 u86 86),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1174 71),Z6832,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2280,Z7630,Z2280,Z2280⟩,Z3579⟩,⟨⟨(R u71 Z361 71),(R Z5473 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6935,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z7851 u44 44),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3823⟩,⟨⟨Z654,(R Z5709 u102 102),Z654,Z654⟩,⟨(R Z1813 u107 107),(R Z7147 u74 74),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u118 (R u117 Z2748 117) 118),Z4316⟩,⟨⟨(R u20 Z877 20),(R Z6733 u74 74),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u7 Z1984 7),Z7332,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 Z3189 62),(R (R Z4926 u86 86) u102 102)⟩⟩,⟨⟨⟨Z194,(R Z5256 u86 86),Z194,Z194⟩,⟨(R u121 Z1276 121),Z6857,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2321 u61 61),(R Z7734 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3649⟩,⟨⟨(R u1 Z402 1),(R Z5523 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u96 Z1582 96),(R Z7039 u74 74),(R u96 Z1582 96),(R u96 Z1582 96)⟩,Z2620,Z3866⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R (R Z5738 u102 102) u114 114),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R Z1844 u44 44),Z7191,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u56 Z2885 56),Z4383⟩,⟨⟨(R u20 Z973 20),Z6752,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2021 71),Z7466,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3372,Z4967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5006 u102 102) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,Z6776,Z1077,Z1077⟩,⟨(R u57 Z2089 57),(R Z7522 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3446⟩,⟨⟨(R u7 Z304 7),(R Z5293 u86 86),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1369,(R Z6884 u74 74),Z1369,Z1369⟩,⟨(R u63 Z2404 63),(R (R Z7765 u28 28) u44 44),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3716⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5564,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u65 Z1695 65),(R Z7068 u74 74),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2658,Z4068⟩,⟨⟨(R u71 Z749 71),(R (R Z5802 u107 107) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1865,(R Z7249 u28 28),Z1865,Z1865⟩,(R u121 Z2963 121),Z4570⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5034,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1145 7),Z6804,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2164,(R Z7592 u28 28),Z2164,Z2164⟩,Z3519⟩,⟨⟨(R u71 Z332 71),(R Z5448 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1392,(R Z6900 u74 74),Z1392,Z1392⟩,⟨Z2463,(R Z7823 u44 44),Z2463,Z2463⟩,Z3761⟩,⟨⟨Z629,Z5670,Z629,Z629⟩,⟨(R Z1762 u114 114),(R Z7125 u74 74),(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u20 Z2676 20),(R Z4207 u86 86)⟩,⟨⟨(R u1 Z827 1),(R Z6149 u74 74),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1931,Z7278,Z1931,Z1931⟩,(R u121 Z3048 121),Z4655⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5226 u86 86) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z1183 20),(R Z6840 u28 28),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z7690 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3596⟩,⟨⟨(R u71 Z365 71),Z5481,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u62 Z1509 62),(R Z6961 u28 28),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u57 Z2516 57),Z3829⟩,⟨⟨Z666,(R Z5715 u102 102),Z666,Z666⟩,⟨(R Z1817 u107 107),(R Z7155 u74 74),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u117 Z2758 117),Z4330⟩,⟨⟨(R u20 Z921 20),(R (R Z6738 u28 28) u74 74),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u7 Z1992 7),Z7367,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4930 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5261 u86 86) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u90 Z1316 90),Z6861,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7738 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3663⟩,⟨⟨(R u65 Z430 65),Z5530,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1640 96),(R (R Z7043 u28 28) u74 74),(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2633,Z3875⟩,⟨⟨(R u7 Z713 7),(R (R Z5755 u107 107) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1849,(R Z7198 u44 44),Z1849,Z1849⟩,(R (R u56 (R Z2900 u54 54) 56) u64 64),Z4394⟩,⟨⟨(R u20 Z980 20),Z6756,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u56 Z2036 56),(R Z7483 u44 44),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3380,Z4971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5013,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1090,(R Z6783 u28 28),Z1090,Z1090⟩,⟨(R u121 Z2117 121),(R Z7562 u44 44),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3458⟩,⟨⟨(R u71 Z319 71),(R Z5305 u86 86),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1375,(R Z6888 u74 74),Z1375,Z1375⟩,⟨(R u63 Z2411 63),(R Z7778 u44 44),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3735⟩,⟨⟨(R u12 Z548 12),(R Z5572 u114 114),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u65 Z1703 65),(R Z7075 u74 74),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2662,(R Z4079 u102 102)⟩,⟨⟨(R Z782 u32 32),Z5818,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1869,(R Z7254 u28 28),Z1869,Z1869⟩,(R u62 (R u57 Z2971 57) 62),Z4584⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5045 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1158 71),Z6811,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2188 u74 74) u110 110) u122 122),(R Z7596 u28 28),(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z2188 u74 74) u110 110) u122 122)⟩,Z3528⟩,⟨⟨(R u7 Z336 7),(R Z5457 u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u96 Z1427 96),(R Z6907 u28 28),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2485,(R Z7828 u44 44),Z2485,Z2485⟩,Z3775⟩,⟨⟨Z641,Z5680,Z641,Z641⟩,⟨Z1770,(R (R Z7132 u28 28) u74 74),Z1770,Z1770⟩,(R u56 Z2683 56),(R Z4216 u86 86)⟩,⟨⟨(R u65 Z847 65),(R Z6713 u74 74),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1939,(R Z7288 u44 44),Z1939,Z1939⟩,(R (R Z3092 u44 44) u64 64),(R Z4675 u114 114)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z5230 u86 86),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R Z6844 u28 28) u44 44),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨(R Z2294 u76 76),Z7698,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3620⟩,⟨⟨(R u71 Z369 71),(R Z5488 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1553,Z6984,Z1553,Z1553⟩,(R u121 (R u117 Z2551 117) 121),Z3854⟩,⟨⟨Z676,(R (R Z5723 u102 102) u107 107),Z676,Z676⟩,⟨Z1822,(R Z7165 u74 74),Z1822,Z1822⟩,Z2825,Z4342⟩,⟨⟨Z958,(R Z6742 u74 74),Z958,Z958⟩,⟨(R u7 Z1997 7),(R Z7413 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3321,Z4952⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5270 u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z6866,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R u62 Z2351 62),(R Z7745 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3675⟩,⟨⟨(R u12 Z453 12),(R (R Z5536 u102 102) u114 114),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R Z7049 u44 44) u74 74),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,Z2643,Z3879⟩,⟨⟨(R u7 Z720 7),Z5766,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1853,Z7216,Z1853,Z1853⟩,(R u57 Z2939 57),(R Z4478 u107 107)⟩,⟨⟨(R u20 Z989 20),(R Z6760 u44 44),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u56 Z2049 56),(R Z7491 u28 28),(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3386,Z4977⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22531 ok22531)
