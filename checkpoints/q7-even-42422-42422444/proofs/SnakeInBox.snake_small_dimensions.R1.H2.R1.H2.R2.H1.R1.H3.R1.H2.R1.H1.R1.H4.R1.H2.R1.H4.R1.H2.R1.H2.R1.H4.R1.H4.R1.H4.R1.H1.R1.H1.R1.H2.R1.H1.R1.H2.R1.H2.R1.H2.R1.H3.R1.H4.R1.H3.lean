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
private def s22545 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117004867103031372) (lf 155653) (lf 155653)) (node (lf 1333122666856742920) (lf 1117018059967332438) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 8707854109071898132620) (lf 7453232291282698944544) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 974947)) (node (node (lf 81000833945388945089052676) (lf 8412553052910864777244) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 401453) (lf 6493992579054663139336) (lf 401453) (lf 401453)) (node (lf 712789) (lf 936857586492899398) (lf 712789) (lf 712789)) (lf 3162383)) (node (node (lf 1237015) (lf 1008900880974135340) (lf 1237015) (lf 1237015)) (node (lf 12819325087) (lf 8191048000041778364428) (lf 12819325087) (lf 12819325087)) (lf 1008928926708908190) (lf 3359067)) (node (node (lf 6375858207) (lf 8486511182484352008250) (lf 6375858207) (lf 6375858207)) (node (lf 8486430125394151096454) (lf 828747003898052630) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8781695141208057757862) (lf 1116978477548142603))) (node (node (node (lf 1597603) (lf 136347495612427) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 765696606900404250) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 828759099465662500) (lf 14966989007) (lf 14966989007)) (lf 991351)) (node (node (lf 1187979) (lf 8043735265026314502172) (lf 1187979) (lf 1187979)) (node (lf 12349489316) (lf 8560081958509419560968) (lf 12349489316) (lf 12349489316)) (lf 991305) (lf 3408169)) (node (node (lf 188425) (lf 8412553067204515938358) (lf 188425) (lf 188425)) (node (lf 140749837828256) (lf 909828289194442764) (lf 140749837828256) (lf 140749837828256)) (lf 1153045214564941984) (lf 3408231)) (node (node (lf 15100813471) (lf 1026930672914841672) (lf 15100813471) (lf 15100813471)) (node (lf 5436416009) (lf 7453250300183650320406) (lf 5436416009) (lf 5436416009)) (lf 8121032777) (lf 1026915282369413164))) (node (node (node (lf 13221798021) (lf 1117015862219309152) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577765) (lf 101164196724744) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724066449) (lf 882806693175001126) (lf 114912724066449) (lf 114912724066449)) (lf 1153058410315186360)) (node (node (lf 1140957193) (lf 8486529180390187106332) (lf 1140957193) (lf 1140957193)) (node (lf 135802505322647) (lf 8560226073697495678984) (lf 135802505322647) (lf 135802505322647)) (lf 1810525) (lf 3359035)) (node (node (lf 102815008776339) (lf 1116992771199778870) (lf 102815008776339) (lf 102815008776339)) (node (lf 97926681115941660810297348) (lf 855768595756695572) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1859779) (lf 3473785)) (node (node (lf 12013887651) (lf 1008918473160179788) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 6125039693076896153626) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 130857723052202) (lf 1116992772206690358))) (node (node (node (lf 900799099506311300) (lf 8412490002516081475612) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468967) (lf 7453160220494521352200) (lf 7449468967) (lf 7449468967)) (node (lf 981901281160872082) (lf 7453367404769078444074) (lf 981901281160872082) (lf 981901281160872082)) (lf 210014640521278)) (node (node (lf 14026940553) (lf 7822320301741961707564) (lf 14026940553) (lf 14026940553)) (node (lf 105015911211163) (lf 1071933684510261260) (lf 105015911211163) (lf 105015911211163)) (lf 15101305037) (lf 3260743)) (node (node (lf 85837127663781805736230924) (lf 8412634134196832010298) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125907840311429) (lf 891809487940616212) (lf 125907840311429) (lf 125907840311429)) (lf 61029808136231) (lf 3506559)) (node (node (lf 819750800901554310) (lf 8412697198885266473044) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388872717) (lf 7453250302382673575962) (lf 44535388872717) (lf 44535388872717)) (lf 1957999) (lf 1116994970222805003)))) (node (node (node (node (lf 1138821) (lf 1026937272601968724) (lf 1138821) (lf 1138821)) (node (lf 10994466657705893576714) (lf 9150593986731289870426) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465227) (lf 8560081971703559094304) (lf 5436465227) (lf 5436465227)) (lf 679987)) (node (node (lf 112711552868493) (lf 7822320292945868685340) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318457409680) (lf 6494001586253917896712) (lf 97318457409680) (lf 97318457409680)) (node (lf 8120885321) (lf 7453376422963449479230) (lf 8120885321) (lf 8120885321)) (lf 3326223)) (node (node (lf 47832446984211) (lf 8412697176895033917484) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819308721) (lf 8191075021639542636556) (lf 12819308721) (lf 12819308721)) (lf 1843297) (lf 3490139)) (node (node (lf 14966595743) (lf 9150620990736868098106) (lf 14966595743) (lf 14966595743)) (node (lf 1646665) (lf 6493974572352735019030) (lf 1646665) (lf 1646665)) (lf 1908841) (lf 918828887084204043))) (node (node (node (lf 1409359877) (lf 1026940571136852058) (lf 1409359877) (lf 1409359877)) (node (lf 33538124898317) (lf 1044926380867649574) (lf 33538124898317) (lf 33538124898317)) (node (lf 16040714443) (lf 909828290805055524) (lf 16040714443) (lf 16040714443)) (lf 974951)) (node (node (lf 1695889) (lf 9150539909450900865052) (lf 1695889) (lf 1695889)) (node (lf 1499191) (lf 909828288926007304) (lf 1499191) (lf 1499191)) (lf 50033349713947) (lf 3244331)) (node (node (lf 270345) (lf 9150485880549023481910) (lf 270345) (lf 270345)) (node (lf 13356277955) (lf 7453340366678639755276) (lf 13356277955) (lf 13356277955)) (lf 1859683) (lf 3285391)) (node (node (lf 1008894837821505680) (lf 8412724213885960978504) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 128107132035271) (lf 891813891356016662) (lf 128107132035271) (lf 128107132035271)) (lf 136904835899593) (lf 1116987274916986924))) (node (node (node (lf 319495) (lf 1117018059967332363) (lf 319495) (lf 319495)) (node (lf 1062946280693907596) (lf 909801896485748744) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1008921229322190992) (lf 999900283486847014) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 958557)) (node (node (lf 2214731785) (lf 7527091331768779194412) (lf 2214731785) (lf 2214731785)) (node (lf 9076626847213796245654) (lf 738667307118788620) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6241869853) (lf 3522875)) (node (node (lf 8043492070650799079562) (lf 9150566945342316298294) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125907571876035) (lf 101165807435796) (lf 125907571876035) (lf 125907571876035)) (lf 107598678076773038304280644) (lf 3375485)) (node (node (lf 6778363941) (lf 8412697194487219961932) (lf 6778363941) (lf 6778363941)) (node (lf 13893214411) (lf 7010483408616565243930) (lf 13893214411) (lf 13893214411)) (lf 893029) (lf 954865384912748602))) (node (node (node (lf 1138699) (lf 7527091322972686172188) (lf 1138699) (lf 1138699)) (node (lf 12819243183) (lf 6051225685288554807304) (lf 12819243183) (lf 12819243183)) (node (lf 120960574963908) (lf 8560199070791429079082) (lf 120960574963908) (lf 120960574963908)) (lf 3195139)) (node (node (lf 7674638256168252833928) (lf 8043699245025388494892) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 104466155389082) (lf 7231799293808627335180) (lf 104466155389082) (lf 104466155389082)) (lf 14832738461) (lf 3195211)) (node (node (lf 120957017759898) (lf 8265096210403906191418) (lf 120957017759898) (lf 120957017759898)) (node (lf 8412634141899923931268) (lf 909831583300042772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 128108608643239) (lf 774704907143184412)) (node (node (lf 8486322024707295297670) (lf 8486511196778003169364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114947084) (lf 999900282681540634) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16040911055) (lf 1008916276754251848)))) (node (node (node (node (lf 1204359) (lf 1117009265149542484) (lf 1204359) (lf 1204359)) (node (lf 102815948431523) (lf 8486529217773582450784) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302214727) (lf 8191264183819008819232) (lf 5302214727) (lf 5302214727)) (lf 2023603)) (node (node (lf 112711552966797) (lf 7822338307344378200092) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466531) (lf 7453232278088559411208) (lf 1466531) (lf 1466531)) (node (lf 8120967253) (lf 7674737355146901635140) (lf 8120967253) (lf 8120967253)) (lf 3277083)) (node (node (lf 100065692762246) (lf 8486511174787770613804) (lf 100065692762246) (lf 100065692762246)) (node (lf 17248542881) (lf 828753600296828940) (lf 17248542881) (lf 17248542881)) (lf 123710025212113) (lf 3514795)) (node (node (lf 12819095703) (lf 8486421118188385828936) (lf 12819095703) (lf 12819095703)) (node (lf 5436416071) (lf 7674566193072293806102) (lf 5436416071) (lf 5436416071)) (lf 8121032807) (lf 94567060389932))) (node (node (node (lf 4630618117) (lf 1026943869403299936) (lf 4630618117) (lf 4630618117)) (node (lf 90673421184014633310388236) (lf 5534653800828964536328) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1712209) (lf 828755801064947750) (lf 1712209) (lf 1712209)) (lf 7986667575)) (node (node (lf 1302663) (lf 1116978477548617756) (lf 1302663) (lf 1302663)) (node (lf 11437512780695877238806) (lf 7305766411889671651336) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 12765561280206010400794) (lf 3440941)) (node (node (lf 85232590831888008332066826) (lf 8412634131997808754742) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624729795) (lf 747680004065902612) (lf 13624729795) (lf 13624729795)) (lf 6913024035) (lf 3457393)) (node (node (lf 2886000675) (lf 9150611991234194735176) (lf 2886000675) (lf 2886000675)) (node (lf 114912455598217) (lf 7453340372176197894166) (lf 114912455598217) (lf 114912455598217)) (lf 136355080093896) (lf 100064618528822))) (node (node (node (lf 1368199) (lf 1117019160754192486) (lf 1368199) (lf 1368199)) (node (lf 3288719403) (lf 5903633718300100444168) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 8560145025396877279270) (lf 5839167571) (lf 5839167571)) (lf 1711431637323710524)) (node (node (lf 5436088337) (lf 8412535047308448284716) (lf 5436088337) (lf 5436088337)) (node (lf 2039993) (lf 101164465160204) (lf 2039993) (lf 2039993)) (lf 6241820749) (lf 3309887)) (node (node (lf 1286173) (lf 8486529194683838267446) (lf 1286173) (lf 1286173)) (node (lf 117111747322053) (lf 1044923081459761172) (lf 117111747322053) (lf 117111747322053)) (lf 130307766132933) (lf 3473789)) (node (node (lf 15369347237) (lf 9150593979034708475980) (lf 15369347237) (lf 15369347237)) (node (lf 14698537163) (lf 6493992588950267789338) (lf 14698537163) (lf 14698537163)) (lf 7315693613) (lf 1008908577555300359))) (node (node (node (lf 614411) (lf 8412535038512355262492) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 6051252706886319079432) (lf 16040452267) (lf 16040452267)) (node (lf 14765695172) (lf 1044936280431722544) (lf 14765695172) (lf 14765695172)) (lf 3482023)) (node (node (lf 1812127763) (lf 9150503889449974857772) (lf 1812127763) (lf 1812127763)) (node (lf 4094009373) (lf 6051225687487578062860) (lf 4094009373) (lf 4094009373)) (lf 6510338135) (lf 3490125)) (node (node (lf 2214846491) (lf 1008908577555529786) (lf 2214846491) (lf 2214846491)) (node (lf 98530627489893313900199942) (lf 936857579513495572) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 135805324288199) (lf 954848892238331932)) (node (node (lf 3288653833) (lf 9150621005030519259220) (lf 3288653833) (lf 3288653833)) (node (lf 114912724082829) (lf 8191246166121964421146) (lf 114912724082829) (lf 114912724082829)) (lf 7047094321) (lf 954875280517398604)))) (node (node (node (node (lf 1335435) (lf 125353654517846) (lf 1335435) (lf 1335435)) (node (lf 11745452195) (lf 675616917771436044) (lf 11745452195) (lf 11745452195)) (node (lf 7449731143) (lf 7453232293481722200100) (lf 7449731143) (lf 7449731143)) (lf 135255098540210)) (node (node (lf 7527046286980976582794) (lf 8412634117704157593628) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282388627) (lf 828759097586614280) (lf 12282388627) (lf 12282388627)) (lf 991317) (lf 3178785)) (node (node (lf 1543675913) (lf 9150620983040286703660) (lf 1543675913) (lf 1543675913)) (node (lf 17248428193) (lf 828759097855049740) (lf 17248428193) (lf 17248428193)) (lf 123709890896033) (lf 3457381)) (node (node (lf 1318945) (lf 8486457146985404858440) (lf 1318945) (lf 1318945)) (node (lf 5436416069) (lf 6494001593950499291158) (lf 5436416069) (lf 5436416069)) (lf 860261) (lf 1008900883591462956))) (node (node (node (lf 11074084997) (lf 1035951066443415563) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 675614712372822024) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553310987325458780586000) (lf 7305703377987562766374) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 136356019617974)) (node (node (lf 1695903) (lf 9150566931048665137180) (lf 1695903) (lf 1695903)) (node (lf 135802505339063) (lf 7674728314962298044424) (lf 135802505339063) (lf 135802505339063)) (lf 999920078253867210) (lf 3359031)) (node (node (lf 120407194837147) (lf 8486457137089800208438) (lf 120407194837147) (lf 120407194837147)) (node (lf 1613893) (lf 909809593067159572) (lf 1613893) (lf 1613893)) (lf 15369789603) (lf 3375481)) (node (node (lf 15235063971) (lf 8265096220299510841420) (lf 15235063971) (lf 15235063971)) (node (lf 936859236700815496) (lf 7674755344256643710998) (lf 936859236700815496) (lf 936859236700815496)) (lf 16040878251) (lf 1008906381418037302))) (node (node (node (lf 139273) (lf 7822194192156302082076) (lf 139273) (lf 139273)) (node (lf 3154468903) (lf 828744803935240200) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 8560081977201117233194) (lf 14295916739) (lf 14295916739)) (lf 17181802716)) (node (node (lf 11879456909) (lf 8043618180232095678508) (lf 11879456909) (lf 11879456909)) (node (lf 11584834534455804051498) (lf 909804095509004300) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 14832853205) (lf 3227973)) (node (node (lf 18143888187405) (lf 9150485882748046737466) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111478853765) (lf 891803990382395412) (lf 117111478853765) (lf 117111478853765)) (lf 1062977070778040484) (lf 3383707)) (node (node (lf 3691307043) (lf 1008922871206690900) (lf 3691307043) (lf 3691307043)) (node (lf 44535388921925) (lf 828753601236353050) (lf 44535388921925) (lf 44535388921925)) (lf 1941677) (lf 1026922976333217803))) (node (node (node (lf 1663115) (lf 7822257242551085383708) (lf 1663115) (lf 1663115)) (node (lf 8781505959783715651750) (lf 7453205256490795139080) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232641372183) (lf 909831590682116158) (lf 52232641372183) (lf 52232641372183)) (lf 3195149)) (node (node (lf 12013756563) (lf 8412670155297269645356) (lf 12013756563) (lf 12013756563)) (node (lf 4228309039) (lf 828747003226963980) (lf 4228309039) (lf 4228309039)) (lf 105784551419033653416149022) (lf 3342673)) (node (node (lf 4228112411) (lf 8412697184591615311930) (lf 4228112411) (lf 4228112411)) (node (lf 113812943986883) (lf 1071967769371164692) (lf 113812943986883) (lf 113812943986883)) (lf 135805726941351) (lf 1008892087766876188)) (node (node (lf 7046832165) (lf 1026943867054456918) (lf 7046832165) (lf 7046832165)) (node (lf 130305886822541) (lf 6125057710773940551712) (lf 130305886822541) (lf 130305886822541)) (lf 1657384043480219696) (lf 1026932874555457612))))) (node (node (node (node (node (lf 548871) (lf 116557292945492) (lf 548871) (lf 548871)) (node (lf 1333122667527831560) (lf 1117019159478976598) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 8707854107422429315212) (lf 8560036935707285307424) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974931)) (node (node (lf 81000834017446539126980612) (lf 8486340029205837201436) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 401425) (lf 828752500516749320) (lf 401425) (lf 401425)) (node (lf 6510272585) (lf 936859785516154954) (lf 6510272585) (lf 6510272585)) (lf 3211535)) (node (node (lf 3691175955) (lf 1026915279752052780) (lf 3691175955) (lf 3691175955)) (node (lf 12819292335) (lf 6272613637970259607564) (lf 12819292335) (lf 12819292335)) (lf 123160269373598) (lf 3391835)) (node (node (lf 10805829787) (lf 9150593969139103825978) (lf 10805829787) (lf 10805829787)) (node (lf 1035937878814244998) (lf 7010456384819777716246) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 9076843046387410583718) (lf 1116978478823964700))) (node (node (node (lf 7158066364012550996100) (lf 136348770959446) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 999883787524096026) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 7010555471708161441828) (lf 16040730831) (lf 16040730831)) (lf 8121147495)) (node (node (lf 1187975) (lf 8265096193911231774748) (lf 1187975) (lf 1187975)) (node (lf 1507506) (lf 855785093397463048) (lf 1507506) (lf 1507506)) (lf 1794139) (lf 3457321)) (node (node (lf 2214764553) (lf 9150422830154240180278) (lf 2214764553) (lf 2214764553)) (node (lf 4765294659) (lf 999900281742016524) (lf 4765294659) (lf 4765294659)) (lf 9445746397716005126304) (lf 3424615)) (node (node (lf 10805813393) (lf 1117002666804428872) (lf 10805813393) (lf 10805813393)) (node (lf 7047028745) (lf 7453277321781414592534) (lf 7047028745) (lf 7047028745)) (lf 136904835916005) (lf 1035922479140667403))) (node (node (node (lf 1105927) (lf 1035953265466703883) (lf 1105927) (lf 1105927)) (node (lf 130304007577741) (lf 855758700151996424) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085524113) (lf 891813892429758502) (lf 123709085524113) (lf 123709085524113)) (lf 140754200477880)) (node (node (lf 2214731789) (lf 9150611967044938924060) (lf 2214731789) (lf 2214731789)) (node (lf 7010591510958326464662) (lf 675616911396077580) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6510321755) (lf 3391803)) (node (node (lf 120409073901723) (lf 8265123229802647207990) (lf 120409073901723) (lf 120409073901723)) (node (lf 97926681115943860034904068) (lf 909811792090447892) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 1859747) (lf 3539321)) (node (node (lf 15235113123) (lf 1026932871938097228) (lf 15235113123) (lf 15235113123)) (node (lf 12175202411205714526218) (lf 6272613645666841002010) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 129757540335786) (lf 1116992771199516683))) (node (node (node (lf 109960357789828) (lf 8486276978811053899804) (lf 109960357789828) (lf 109960357789828)) (node (lf 7449600047) (lf 7674521149379438624776) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 7453376411968333201450) (lf 1744981) (lf 1744981)) (lf 17249018081)) (node (node (lf 11879587985) (lf 8412616112101741101100) (lf 11879587985) (lf 11879587985)) (node (lf 102816351084699) (lf 5682272791614206427148) (lf 102816351084699) (lf 102816351084699)) (lf 15101304989) (lf 3293511)) (node (node (lf 88521223397517) (lf 8486421110491804434490) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377182341) (lf 909823886718533652) (lf 125908377182341) (lf 125908377182341)) (lf 108203214782563847118798886) (lf 3539327)) (node (node (lf 1035923583015338118) (lf 8486484175180238897236) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132727140365) (lf 828759098794573850) (lf 51132727140365) (lf 51132727140365)) (lf 909415) (lf 1116994971498381370)))) (node (node (node (node (lf 1204357) (lf 1035944469373550603) (lf 1204357) (lf 1204357)) (node (lf 10994520702001000833034) (lf 8486529214475047567450) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 5436465223) (lf 909828290536620064) (lf 5436465223) (lf 5436465223)) (lf 13651122103079349665842)) (node (node (lf 95118293049477) (lf 8043681221830785957916) (lf 95118293049477) (lf 95118293049477)) (node (lf 3959873587) (lf 828753600028393480) (lf 3959873587) (lf 3959873587)) (node (lf 712777) (lf 8191246185913173721150) (lf 712777) (lf 712777)) (lf 3277079)) (node (node (lf 84023517546408279781031942) (lf 8486484153190006341676) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819308705) (lf 6493992581253686394892) (lf 12819308705) (lf 12819308705)) (lf 6510338129) (lf 3539291)) (node (node (lf 10671579287) (lf 7822338331533634011208) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453701) (lf 828750302432985110) (lf 44535120453701) (lf 44535120453701)) (lf 7047274597) (lf 918828891312324652))) (node (node (node (lf 4630585349) (lf 1035947767908483083) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964941) (lf 999895882152001584) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966972615) (lf 1044936279626416164) (lf 14966972615) (lf 14966972615)) (lf 974935)) (node (node (lf 1302667) (lf 981870486714236956) (lf 1302667) (lf 1302667)) (node (lf 34638307581975) (lf 936849886690279432) (lf 34638307581975) (lf 34638307581975)) (lf 12765570287955625001034) (lf 3260715)) (node (node (lf 1269787) (lf 7822338321638029361206) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 7674737324360576057356) (lf 13624713411) (lf 13624713411)) (lf 6913040483) (lf 3375473)) (node (node (lf 1335331) (lf 8486511190180933402696) (lf 1335331) (lf 1335331)) (node (lf 114912455614601) (lf 909828289865531414) (lf 114912455614601) (lf 114912455614601)) (lf 1117020816129425608) (lf 837769595577647158))) (node (node (node (lf 581639) (lf 1117018061242564708) (lf 581639) (lf 581639)) (node (lf 1062944631225090188) (lf 936823494652624904) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1008921229322158224) (lf 1044936279760633894) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 893021)) (node (node (lf 3288473609) (lf 7822239236948668891180) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651826838) (lf 747674506507747340) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6510321749) (lf 3309885)) (node (node (lf 8043618172539944263818) (lf 8412724203990356328502) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 117111747289283) (lf 855771894291628052) (lf 117111747289283) (lf 117111747289283)) (lf 107598678076773038304280612) (lf 3391869)) (node (node (lf 11611185315) (lf 9150566957436944203852) (lf 11611185315) (lf 11611185315)) (node (lf 120410282221763) (lf 7453205266386399789082) (lf 120410282221763) (lf 120410282221763)) (lf 893005) (lf 102263641784378))) (node (node (node (lf 106507) (lf 7822239228152575868956) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 6272586614173472079880) (lf 16040468655) (lf 16040468655)) (node (lf 14765695186) (lf 8781559999676346351658) (lf 14765695186) (lf 14765695186)) (lf 3318163)) (node (node (lf 1204243) (lf 8265060173910305767468) (lf 1204243) (lf 1204243)) (node (lf 102816283967642) (lf 7453160222693544607756) (lf 102816283967642) (lf 102816283967642)) (lf 1826911) (lf 3342667)) (node (node (lf 990879889489084556) (lf 8412670162993851039802) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8412670170696942895236) (lf 891820483057057812) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 135805726957799) (lf 819740903416971292)) (node (node (lf 3288653861) (lf 9150593983432754987092) (lf 3288653861) (lf 3288653861)) (node (lf 100344827939107644646129676) (lf 7453340374375221149722) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16040911023) (lf 1026930675532202056)))) (node (node (node (node (lf 1335431) (lf 119856096297046) (lf 1335431) (lf 1335431)) (node (lf 11611234467) (lf 9150612004428334268512) (lf 11611234467) (lf 11611234467)) (node (lf 6375989323) (lf 6272640672762163413028) (lf 6375989323) (lf 6375989323)) (lf 1859795)) (node (node (lf 6346382602072256233604) (lf 918820091662532636) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466515) (lf 8560036922513145774088) (lf 1466515) (lf 1466515)) (node (lf 794709) (lf 8560181070686570725444) (lf 794709) (lf 794709)) (lf 3293467)) (node (node (lf 100066162565254) (lf 9150593961442522431532) (lf 100066162565254) (lf 100066162565254)) (node (lf 12416589985) (lf 7453232280287582666764) (lf 12416589985) (lf 12416589985)) (lf 123710025212065) (lf 3375461)) (node (node (lf 14966579351) (lf 954873077937373256) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874311) (lf 8191075027137100775446) (lf 57729796874311) (lf 57729796874311)) (lf 860263) (lf 94567328825388))) (node (node (node (lf 2483200005) (lf 1026943867054456843) (lf 2483200005) (lf 2483200005)) (node (lf 90673421238059478307651596) (lf 7231754255613330292744) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6510223437) (lf 7453250308979743342630) (lf 6510223437) (lf 6510223437)) (lf 16712130791)) (node (node (lf 1433735) (lf 8265123215508996046876) (lf 1433735) (lf 1433735)) (node (lf 101717107957927) (lf 7453340364479616499720) (lf 101717107957927) (lf 101717107957927)) (lf 12765570287405265141786) (lf 3457325)) (node (node (lf 85232590957989897477251082) (lf 9150503894947532996662) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161633475) (lf 792716001010696212) (lf 14161633475) (lf 14161633475)) (lf 15504023779) (lf 3482023)) (node (node (lf 11208532131) (lf 9150620998433449492552) (lf 11208532131) (lf 11208532131)) (node (lf 128106595131529) (lf 8191210135125922136086) (lf 128106595131529) (lf 128106595131529)) (lf 136355080077512) (lf 100064886964278))) (node (node (node (lf 1630343) (lf 6715389547731715719196) (lf 1630343) (lf 1630343)) (node (lf 3288719399) (lf 6051207670890045292552) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 7674737338654227218470) (lf 6107603027) (lf 6107603027)) (lf 2105581)) (node (node (lf 5436219409) (lf 9150404810258172526636) (lf 5436219409) (lf 5436219409)) (node (lf 1531963) (lf 855760899175251980) (lf 1531963) (lf 1531963)) (lf 6241820701) (lf 3350935)) (node (node (lf 18143888236565) (lf 9150611981338590085174) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907840344261) (lf 909817289648668692) (lf 125907840344261) (lf 125907840344261)) (lf 130307766132901) (lf 3506557)) (node (node (lf 125905692565637) (lf 8486529206778466173004) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698504387) (lf 7010501423015074758682) (lf 14698504387) (lf 14698504387)) (lf 7315497005) (lf 1008908580172857402))) (node (node (node (lf 1155211) (lf 8486322014807327686684) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 6125039683181291503624) (lf 12819226791) (lf 12819226791)) (node (lf 6376054855) (lf 7453340386469849055280) (lf 6376054855) (lf 6376054855)) (lf 3547567)) (node (node (lf 10403111059) (lf 954857684774584364) (lf 10403111059) (lf 10403111059)) (node (lf 1423171021246398492) (lf 6125012663782550487052) (lf 1423171021246398492) (lf 1423171021246398492)) (lf 6376087639) (lf 3178833)) (node (node (lf 4228128799) (lf 1026922976333447226) (lf 4228128799) (lf 4228128799)) (node (lf 98531217785703672605851654) (lf 936859778536783892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 135805324288167) (lf 85770967367708)) (node (node (lf 7046832167) (lf 1026940568519524438) (lf 7046832167) (lf 7046832167)) (node (lf 130306155323589) (lf 7674755346455666966554) (lf 130306155323589) (lf 130306155323589)) (lf 1657385143260479568) (lf 112159246434380)))) (node (node (node (node (lf 1597579) (lf 126450683002891) (lf 1597579) (lf 1597579)) (node (lf 12550791339) (lf 720652914045222924) (lf 12550791339) (lf 12550791339)) (node (lf 7449862223) (lf 8560036937906308562980) (lf 7449862223) (lf 7449862223)) (lf 991349)) (node (node (lf 7527046286980775231620) (lf 8486421093999130017820) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12550824099) (lf 7010555456314998652936) (lf 12550824099) (lf 12550824099)) (lf 8120967241) (lf 3293473)) (node (node (lf 188437) (lf 7822257256844736544822) (lf 188437) (lf 188437)) (node (lf 140750240546992) (lf 7010555458514021908492) (lf 140750240546992) (lf 140750240546992)) (lf 141302345375905) (lf 3506533)) (node (node (lf 6509830173) (lf 9150539933640156676168) (lf 6509830173) (lf 6509830173)) (node (lf 44535120437257) (lf 828753600967917590) (lf 44535120437257) (lf 44535120437257)) (lf 8121032805) (lf 1008900880973791243))) (node (node (node (lf 13221568645) (lf 1117015860944044039) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 720650709317615624) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858317001) (lf 7453277330577507614758) (lf 114912858317001) (lf 114912858317001)) (lf 2039929)) (node (node (lf 1695919) (lf 8412724189696705167388) (lf 1695919) (lf 1695919)) (node (lf 101717107859607) (lf 7674737322161552801800) (lf 101717107859607) (lf 101717107859607)) (lf 999920078253867162) (lf 3408183)) (node (node (lf 102814874558611) (lf 9150539923744552026166) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042086981) (lf 1044917583901540372) (lf 55531042086981) (lf 55531042086981)) (lf 1892579) (lf 3408249)) (node (node (lf 11476983971) (lf 8412670172889455689804) (lf 11476983971) (lf 11476983971)) (node (lf 8560226109437932765320) (lf 8191291199919214952470) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040681643) (lf 1026920777309929483))) (node (node (node (lf 598025) (lf 774704903586414620) (lf 598025) (lf 598025)) (node (lf 4228243499) (lf 7010438362724686807048) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 909828291207708714) (lf 14295916691) (lf 14295916691)) (lf 7449862207)) (node (node (lf 14026940557) (lf 8264979109117012951084) (lf 14026940557) (lf 14026940557)) (node (lf 11584834534455804051482) (lf 936825693675880460) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14832853197) (lf 3342661)) (node (node (lf 33537050976269) (lf 7822338323837052616762) (lf 33537050976269) (lf 33537050976269)) (node (lf 125907571875973) (lf 909818389160312852) (lf 125907571875973) (lf 125907571875973)) (lf 1044961022799544484) (lf 3408255)) (node (node (lf 6912663591) (lf 1026937269984608340) (lf 6912663591) (lf 6912663591)) (node (lf 44535388921869) (lf 7453232287984164061210) (lf 44535388921869) (lf 44535388921869)) (lf 15906676941) (lf 1026922978950807610))) (node (node (node (lf 1155085) (lf 837755298369716252) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 8560009900915381501960) (lf 1450033) (lf 1450033)) (node (lf 6510272597) (lf 909834889216999492) (lf 6510272597) (lf 6510272597)) (lf 3244301)) (node (node (lf 14161240211) (lf 8486457131592242069548) (lf 14161240211) (lf 14161240211)) (node (lf 11732412989545260630046) (lf 7010456379322219577356) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 123710025195727) (lf 3391829)) (node (node (lf 6375596059) (lf 8486484160886587736122) (lf 6375596059) (lf 6375596059)) (node (lf 127007083520195) (lf 5903651740395191353366) (lf 127007083520195) (lf 127007083520195)) (lf 131407143297191) (lf 1026906486276390940)) (node (node (lf 7046733833) (lf 1035951066443415638) (lf 7046733833) (lf 7046733833)) (node (lf 8707854109071898132676) (lf 6493992592248802672672) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 958563) (lf 1035940071326973963))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 981901276328181844) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 8412724223781565628506) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 7453250305681208459296) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 811091)) (node (node (lf 112709673787525) (lf 9150422815860589019164) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702701) (lf 8560027915313891016712) (lf 11879702701) (lf 11879702701)) (node (lf 8120967255) (lf 1044949475108126800) (lf 8120967255) (lf 8120967255)) (lf 3244303)) (node (node (lf 3691241495) (lf 1116987273641639980) (lf 3691241495) (lf 3691241495)) (node (lf 12819292319) (lf 7010483400919983849484) (lf 12819292319) (lf 12819292319)) (lf 123160269275294) (lf 3440987)) (node (node (lf 10805829783) (lf 8486529196882861523002) (lf 10805829783) (lf 10805829783)) (node (lf 1035941177416278150) (lf 7453178242589612261398) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 9076870068535266164902) (lf 819749699509993516))) (node (node (node (lf 1089541) (lf 1008926172627337306) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 792721503199559712) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 8191147092427720228900) (lf 13893198023) (lf 13893198023)) (lf 8121147479)) (node (node (lf 1302673) (lf 8412670146501176623132) (lf 1302673) (lf 1302673)) (node (lf 1458340) (lf 882806691161735176) (lf 1458340) (lf 1458340)) (lf 52233044189211) (lf 3522857)) (node (node (lf 270357) (lf 900819986804178998) (lf 270357) (lf 270357)) (node (lf 5033730115) (lf 1044936278015803404) (lf 5033730115) (lf 5033730115)) (lf 1153045214564843680) (lf 3457383)) (node (node (lf 15100813469) (lf 8412697192288196706376) (lf 15100813469) (lf 15100813469)) (node (lf 128106595147973) (lf 8191147084731138834454) (lf 128106595147973) (lf 128106595147973)) (lf 128108608659657) (lf 1116987274648551468))) (node (node (node (lf 73735) (lf 1035953267949748324) (lf 73735) (lf 73735)) (node (lf 130303739076749) (lf 882780298318872584) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229322191048) (lf 909828290939273254) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 136905708339384)) (node (node (lf 3288473613) (lf 9150620974244193681436) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 693631310173995020) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6241869909) (lf 3440955)) (node (node (lf 120409073868947) (lf 8412697182392592056374) (lf 120409073868947) (lf 120409073868947)) (node (lf 112713432342723) (lf 765699900402040852) (lf 112713432342723) (lf 112713432342723)) (lf 1876069) (lf 3187075)) (node (node (lf 8338730055520019054755) (lf 1117004865827684428) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12175256455500754599946) (lf 6493974574551758274586) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 130857051963562) (lf 1116992772475125814))) (node (node (node (lf 109960827576454) (lf 9150359765465805717532) (lf 109960827576454) (lf 109960827576454)) (node (lf 11879702699) (lf 8191029983444245594120) (lf 11879702699) (lf 11879702699)) (node (lf 5704818709) (lf 7674755355251759988778) (lf 5704818709) (lf 5704818709)) (lf 2105593)) (node (node (lf 14027071633) (lf 9150485875051465343020) (lf 14027071633) (lf 14027071633)) (node (lf 104466155454634) (lf 5903633720499123699724) (lf 104466155454634) (lf 104466155454634)) (lf 14832804045) (lf 3342663)) (node (node (lf 121506840682651) (lf 9150503897146556252218) (lf 121506840682651) (lf 121506840682651)) (node (lf 8412670172896167502018) (lf 1044931877552914452) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 131407277777123) (lf 123154362793995)) (node (node (lf 1035927981061849222) (lf 9150566961834990714964) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132458639373) (lf 7453277323980437848090) (lf 51132458639373) (lf 51132458639373)) (lf 909391) (lf 954873081225707592)))) (node (node (node (node (lf 1335429) (lf 1117009264881107028) (lf 1335429) (lf 1335429)) (node (lf 10994520702000933650442) (lf 9150612001129799385178) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6376005711) (lf 1044936279357980704) (lf 6376005711) (lf 6376005711)) (lf 2023651)) (node (node (lf 112710479093893) (lf 8412616103305648078876) (lf 112710479093893) (lf 112710479093893)) (node (lf 1499315) (lf 7010510420318724866056) (lf 1499315) (lf 1499315)) (node (lf 991319) (lf 7674755366246876266558) (lf 991319) (lf 991319)) (lf 3326231)) (node (node (lf 819742003734659206) (lf 9150566939844758159404) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17248542905) (lf 7010501415318493364236) (lf 17248542905) (lf 17248542905)) (lf 53332689952801) (lf 3318163)) (node (node (lf 12819095707) (lf 8043699260418551283784) (lf 12819095707) (lf 12819095707)) (node (lf 4899528773) (lf 7305631311597431685142) (lf 4899528773) (lf 4899528773)) (lf 66527500755045) (lf 954857684640038923))) (node (node (node (lf 1409392645) (lf 1117012562409111563) (lf 1409392645) (lf 1409392645)) (node (lf 33538393350157) (lf 122058139672670) (lf 33538393350157) (lf 33538393350157)) (node (lf 16040714439) (lf 7453340379872779288612) (lf 16040714439) (lf 16040714439)) (lf 974903)) (node (node (lf 1433739) (lf 1008892084881113116) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578662) (lf 999900281473581064) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 12765570287955625000986) (lf 3309867)) (node (node (lf 50031738724379) (lf 8043699250522946633782) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161584323) (lf 693636807732150292) (lf 14161584323) (lf 14161584323)) (lf 6778806339) (lf 3408241)) (node (node (lf 2617548835) (lf 9150593976835685220424) (lf 2617548835) (lf 2617548835)) (node (lf 128106595147913) (lf 999900282413105174) (lf 128106595147913) (lf 128106595147913)) (lf 136355080093924) (lf 918834388870463542))) (node (node (node (lf 1122439) (lf 1117019160485757030) (lf 1122439) (lf 1122439)) (node (lf 1062946280693858444) (lf 999873890375335944) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1008921229187940496) (lf 1071957877524906022) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 892989)) (node (node (lf 5435957257) (lf 8043600165833586163756) (lf 5435957257) (lf 5435957257)) (node (lf 1515703) (lf 765688905285664780) (lf 1515703) (lf 1515703)) (lf 6510321741) (lf 3211583)) (node (node (lf 8043618171440365453450) (lf 8486511180285328752694) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125907840311491) (lf 891800691847462932) (lf 125907840311491) (lf 125907840311491)) (lf 107598678076771388835266596) (lf 3416479)) (node (node (lf 15369281699) (lf 8412724216084984234060) (lf 15369281699) (lf 15369281699)) (node (lf 13758980291) (lf 8191075029336124031002) (lf 13758980291) (lf 13758980291)) (lf 892973) (lf 102263910219834))) (node (node (node (lf 221195) (lf 8043600157037493141532) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 7010456377123196321800) (lf 11745452199) (lf 11745452199)) (node (lf 14295908548) (lf 855785096081817648) (lf 14295908548) (lf 14295908548)) (lf 3350935)) (node (node (lf 1543675923) (lf 8412634126500250615852) (lf 1543675923) (lf 1543675923)) (node (lf 4094124077) (lf 7674521151578461880332) (lf 4094124077) (lf 4094124077)) (lf 53332690034775) (lf 3391821)) (node (node (lf 120956816408716) (lf 8486457139288823463994) (lf 120956816408716) (lf 120956816408716)) (node (lf 8412670172895966150788) (lf 909834881834975252) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407277777095) (lf 837755301926486044)) (node (node (lf 2617548809) (lf 8486529211176512684116) (lf 2617548809) (lf 2617548809)) (node (lf 100344827939109294114897932) (lf 8191210137324945391642) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 131407076245678) (lf 1035937872303685643)))) (node (node (node (node (lf 1597575) (lf 123154362794070) (lf 1597575) (lf 1597575)) (node (lf 12550774955) (lf 9150621011627589025888) (lf 12550774955) (lf 12550774955)) (node (lf 7449731147) (lf 6494001601647080685604) (lf 7449731147) (lf 7449731147)) (lf 1859763)) (node (node (lf 7526974222789667537028) (lf 8043699236229295472668) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550856883) (lf 6494019600652427411464) (lf 12550856883) (lf 12550856883)) (node (lf 8120868937) (lf 8560226107782356140102) (lf 8120868937) (lf 8120868937)) (lf 3326235)) (node (node (lf 819742003734659206) (lf 8486529189186280128556) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17248493745) (lf 8560036924712169029644) (lf 17248493745) (lf 17248493745)) (lf 141302345490641) (lf 3391845)) (node (node (lf 14966841503) (lf 8265096218100487585864) (lf 14966841503) (lf 14966841503)) (node (lf 7047028807) (lf 8560009908611962896406) (lf 7047028807) (lf 7047028807)) (lf 8121032807) (lf 981879282806915083))) (node (node (node (lf 4630683653) (lf 1026943869671735392) (lf 4630683653) (lf 4630683653)) (node (lf 90673421238057828838834188) (lf 7453115184498247565320) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436448785) (lf 828759099599880230) (lf 5436448785) (lf 5436448785)) (lf 16712130743)) (node (node (lf 1695879) (lf 8412697168098940895260) (lf 1695879) (lf 1695879)) (node (lf 105015777091751) (lf 8560145008904202862600) (lf 105015777091751) (lf 105015777091751)) (lf 122610245066907) (lf 3506477)) (node (node (lf 85232590957989897410068490) (lf 8265096208204882935862) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235375299) (lf 101165136265236) (lf 15235375299) (lf 15235375299)) (lf 1876195) (lf 3359091)) (node (node (lf 11476967587) (lf 954875276960628812) (lf 11476967587) (lf 11476967587)) (node (lf 128107132035209) (lf 7453367393773962166294) (lf 128107132035209) (lf 128107132035209)) (lf 16040960227) (lf 981884783653765174))) (node (node (node (lf 1122313) (lf 7379472334386467536924) (lf 1122313) (lf 1122313)) (node (lf 4228259887) (lf 6124994647185017716744) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 828759099868315690) (lf 6107619411) (lf 6107619411)) (lf 2105565)) (node (node (lf 9731940489) (lf 7527109346167288709164) (lf 9731940489) (lf 9731940489)) (node (lf 34638710399003) (lf 882782497342128140) (lf 34638710399003) (lf 34638710399003)) (lf 6241755165) (lf 3547567)) (node (node (lf 18143888236557) (lf 9150620988537844842550) (lf 18143888236557) (lf 18143888236557)) (node (lf 112713432342661) (lf 792724797103849492) (lf 112713432342661) (lf 112713432342661)) (lf 128108474179749) (lf 3539325)) (node (node (lf 15369281669) (lf 9150611993433217990732) (lf 15369281669) (lf 15369281669)) (node (lf 8043708269824413548682) (lf 7453223280784909303834) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1941733) (lf 1008908577555300363))) (node (node (node (lf 1269899) (lf 9150404801462079504412) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 6493974564656153624584) (lf 16040452263) (lf 16040452263)) (node (lf 6376054807) (lf 8560145030894435418160) (lf 6376054807) (lf 6376054807)) (lf 3383707)) (node (node (lf 12013723795) (lf 8043735273822407524396) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 6272586616372495335436) (lf 1564735) (lf 1564735)) (lf 6376087631) (lf 3211601)) (node (node (lf 6375612447) (lf 1116994970223034426) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768226848774) (lf 999910174259494932) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 128108608413863) (lf 981870489734168604)) (node (node (lf 7046750217) (lf 1035947767908483158) (lf 7046750217) (lf 7046750217)) (node (lf 114912724033677) (lf 8560199061995336056858) (lf 114912724033677) (lf 114912724033677)) (lf 1657385143260479536) (lf 981896878281670732)))) (node (node (node (node (lf 1335443) (lf 126453166162006) (lf 1335443) (lf 1335443)) (node (lf 12550758563) (lf 792710508083281932) (lf 12550758563) (lf 12550758563)) (node (lf 14027448523) (lf 6494019616045590200356) (lf 14027448523) (lf 14027448523)) (lf 958565)) (node (node (lf 647215) (lf 9150503880653881835548) (lf 647215) (lf 647215)) (node (lf 12550824083) (lf 7305703361494888349704) (lf 12550824083) (lf 12550824083)) (lf 794697) (lf 3227943)) (node (node (lf 2214780937) (lf 8043618185729653817398) (lf 2214780937) (lf 2214780937)) (node (lf 140750240546976) (lf 7453277316283856453644) (lf 140750240546976) (lf 140750240546976)) (lf 1153045214564942032) (lf 3539301)) (node (node (lf 10625756950164884652048) (lf 981894675970048072) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4899512329) (lf 7453232285785140805654) (lf 4899512329) (lf 4899512329)) (lf 991337) (lf 1008900883859898412))) (node (node (node (lf 11074117765) (lf 1117015861950873696) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125925) (lf 747672307484491784) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085573321) (lf 8560081975002093977638) (lf 123709085573321) (lf 123709085573321)) (lf 1693419988264583272)) (node (node (lf 7600842271574581133446) (lf 8486511165991677591580) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802102669479) (lf 8560181037701221892104) (lf 135802102669479) (lf 135802102669479)) (lf 999920078253801626) (lf 3424567)) (node (node (lf 120407060603027) (lf 1008906378532274230) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042021381) (lf 747682203089190932) (lf 55531042021381) (lf 55531042021381)) (lf 15504007363) (lf 3424633)) (node (node (lf 12013854883) (lf 8486457149184428113996) (lf 12013854883) (lf 12013854883)) (node (lf 1044949476249747592) (lf 8560226081394077073430) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 130857723248842) (lf 1026920779927552054))) (node (node (node (lf 79174032212100) (lf 8043555121041219354652) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449468971) (lf 7231799291609604079624) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 1044936280029069354) (lf 14698569923) (lf 14698569923)) (lf 210014640652382)) (node (node (lf 10805715081) (lf 8412553061706957799468) (lf 10805715081) (lf 10805715081)) (node (lf 11584825526706189451290) (lf 999876089398591500) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 14832853149) (lf 3211591)) (node (node (lf 85837127663781805736280084) (lf 8043699252721969889338) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125908377247941) (lf 1044926379994693652) (lf 125908377247941) (lf 125908377247941)) (lf 1062975421309026468) (lf 3441023)) (node (node (lf 88859811120685952352403462) (lf 1117009263874195540) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 6494019610548032061466) (lf 42336231399437) (lf 42336231399437)) (lf 15906676909) (lf 1035930175722176523))) (node (node (node (lf 42334217805837) (lf 8043618171436002656284) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719405) (lf 6125057697579801018376) (lf 3288719405) (lf 3288719405)) (node (lf 5839167561) (lf 936856486981271620) (lf 5839167561) (lf 5839167561)) (lf 3293453)) (node (node (lf 945853788618670227) (lf 9150539918246993887276) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12819325111) (lf 7231817308207136849932) (lf 12819325111) (lf 12819325111)) (lf 123710025195679) (lf 3424597)) (node (node (lf 4228112407) (lf 9150566947541339553850) (lf 4228112407) (lf 4228112407)) (node (lf 127007486189767) (lf 6051225692985136201750) (lf 127007486189767) (lf 127007486189767)) (lf 9076870068535266394310) (lf 1035913683047514123)) (node (node (lf 7046832137) (lf 1117015860944044118) (lf 7046832137) (lf 7046832137)) (node (lf 8117504253868195217548) (lf 6494001599448057430048) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 958547) (lf 1117004866834595916))))) (node (node (node (node (node (lf 1106053) (lf 1008922874092453972) (lf 1106053) (lf 1106053)) (node (lf 32438613270563) (lf 8486511200076538052698) (lf 32438613270563) (lf 32438613270563)) (node (lf 1695823) (lf 7453277327278972731424) (lf 1695823) (lf 1695823)) (lf 811059)) (node (node (lf 95118293082253) (lf 7527172387765978988572) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686289) (lf 6272640657369000624136) (lf 11879686289) (lf 11879686289)) (node (lf 794711) (lf 7453367415764194721854) (lf 794711) (lf 794711)) (lf 3293455)) (node (node (lf 5838921751) (lf 8265123224305089069100) (lf 5838921751) (lf 5838921751)) (node (lf 860289795624386718) (lf 7453205258689818394636) (lf 860289795624386718) (lf 860289795624386718)) (lf 122610177917086) (lf 3473755)) (node (node (lf 12819112095) (lf 9150611983537613340730) (lf 12819112095) (lf 12819112095)) (node (lf 1035941177349128326) (lf 8191048005539336503318) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 9076870067985174806694) (lf 837764098019508268))) (node (node (node (lf 872488965) (lf 1026940568519524363) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 855771897982861344) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 8560081973902582349860) (lf 14966972619) (lf 14966972619)) (lf 8121147447)) (node (node (lf 1433745) (lf 8486457122796149047324) (lf 1433745) (lf 1433745)) (node (lf 1507492) (lf 891813890416492552) (lf 1507492) (lf 1507492)) (lf 52232909840411) (lf 3195179)) (node (node (lf 172041) (lf 8412616117599299239990) (lf 172041) (lf 172041)) (node (lf 5033746499) (lf 7231979437793722482700) (lf 5033746499) (lf 5033746499)) (lf 1153045214430625952) (lf 3539303)) (node (node (lf 15100813457) (lf 9150566955237920948296) (lf 15100813457) (lf 15100813457)) (node (lf 110514274869385) (lf 855785094336987158) (lf 110514274869385) (lf 110514274869385)) (lf 136904835915977) (lf 1116987273641295883))) (node (node (node (lf 188423) (lf 1117018060974129252) (lf 188423) (lf 188423)) (node (lf 1062946280693907620) (lf 891787497707831304) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 941365585509941392) (lf 936849888703545382) (lf 941365585509941392) (lf 941365585509941392)) (lf 140754200363192)) (node (node (lf 5435957261) (lf 6863008545114027376684) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925142) (lf 720652908340871180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6241869901) (lf 3506491)) (node (node (lf 6862900449933387776138) (lf 8486484158687564480566) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 117111478853827) (lf 792721498568917012) (lf 117111478853827) (lf 117111478853827)) (lf 57731139018789) (lf 3219847)) (node (node (lf 1351717) (lf 8265123241897275113548) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 828750302701420570) (lf 120410416455883) (lf 120410416455883)) (lf 1941613) (lf 918836587893719098))) (node (node (node (lf 109960827576452) (lf 6863008536317934354460) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879702695) (lf 8559964864919107715080) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726246480931749908) (lf 8191264189316566958122) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2105569)) (node (node (lf 14027202705) (lf 7822338316140471222316) (lf 14027202705) (lf 14027202705)) (node (lf 104466155454618) (lf 7010438364923710062604) (lf 104466155454618) (lf 104466155454618)) (lf 14832803997) (lf 3162443)) (node (node (lf 87971467575436) (lf 954865381355978810) (lf 87971467575436) (lf 87971467575436)) (node (lf 7822338331541218279556) (lf 111063023042580) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 128108608643271) (lf 126452897726475)) (node (node (lf 1035927981531652230) (lf 8412724220483030745172) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 100344827939109294114947140) (lf 909828290133966874) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 909359) (lf 109960223178824)))) (node (node (node (node (lf 1597573) (lf 1117009263874179083) (lf 1597573) (lf 1597573)) (node (lf 11745468587) (lf 9150621008329054142554) (lf 11745468587) (lf 11745468587)) (node (lf 7449747535) (lf 7453340377673756033056) (lf 7449747535) (lf 7449747535)) (lf 2023635)) (node (node (lf 112711552835717) (lf 8486403079600620503068) (lf 112711552835717) (lf 112711552835717)) (node (lf 1532083) (lf 7305658325498614562824) (lf 1532083) (lf 1532083)) (node (lf 6510256201) (lf 8560199081786545356862) (lf 6510256201) (lf 6510256201)) (lf 3162395)) (node (node (lf 86871553228934) (lf 8412724198492798189612) (lf 86871553228934) (lf 86871553228934)) (node (lf 12819243169) (lf 7453223273088327909388) (lf 12819243169) (lf 12819243169)) (lf 6510223393) (lf 3342687)) (node (node (lf 14966579355) (lf 8412634141893413404744) (lf 14966579355) (lf 14966579355)) (node (lf 40136939708425) (lf 7453205264187376533526) (lf 40136939708425) (lf 40136939708425)) (lf 7047274597) (lf 954857688331354156))) (node (node (node (lf 2483134469) (lf 1117012563684425818) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238059478307651620) (lf 630578715964833800) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040845519) (lf 6494019617145101828134) (lf 16040845519) (lf 16040845519)) (lf 7986798647)) (node (node (lf 1695883) (lf 1026906483659030556) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578646) (lf 1044936277747367944) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 12765570287955624935450) (lf 3391789)) (node (node (lf 85231410240267290920763402) (lf 8265060179407863906358) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235326147) (lf 720658405899026452) (lf 15235326147) (lf 15235326147)) (lf 6913024067) (lf 3441009)) (node (node (lf 2885984291) (lf 8486529204579442917448) (lf 2885984291) (lf 2885984291)) (node (lf 128107132035269) (lf 7305766419586253045782) (lf 128107132035269) (lf 128107132035269)) (lf 128108541542600) (lf 954863185889493046))) (node (node (node (lf 1237127) (lf 1117019159478976523) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 1044909887320129544) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 7453340380972290916390) (lf 1728595) (lf 1728595)) (lf 761917)) (node (node (lf 3288604689) (lf 8264961094718503436332) (lf 3288604689) (lf 3288604689)) (node (lf 16711622839) (lf 792710503452540940) (lf 16711622839) (lf 16711622839)) (lf 6510321693) (lf 3277119)) (node (node (lf 8043618172539877081226) (lf 9150593966940080570422) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125908377182403) (lf 909815090625380372) (lf 125908377182403) (lf 125908377182403)) (lf 107598678076773038304034852) (lf 3441021)) (node (node (lf 11611185285) (lf 8486511192379956658252) (lf 11611185285) (lf 11611185285)) (node (lf 14698520779) (lf 6272631660065350516762) (lf 14698520779) (lf 14698520779)) (lf 7315693645) (lf 981886982677020730))) (node (node (node (lf 352267) (lf 8264961085922410414108) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 7453178234893030866952) (lf 12819226795) (lf 12819226795)) (node (lf 120960574963908) (lf 909828291610361904) (lf 120960574963908) (lf 120960574963908)) (lf 3449251)) (node (node (lf 1812111379) (lf 8486421102795223040044) (lf 1812111379) (lf 1812111379)) (node (lf 4094124061) (lf 8191029985643268849676) (lf 4094124061) (lf 4094124061)) (lf 6510338139) (lf 3457357)) (node (node (lf 120957017759884) (lf 9150539925943575281722) (lf 120957017759884) (lf 120957017759884)) (node (lf 8412670172896167501956) (lf 936856480001851412) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 131407277777063) (lf 918820095219302428)) (node (node (lf 7046750245) (lf 9150611997831264501844) (lf 7046750245) (lf 7046750245)) (node (lf 114912724082885) (lf 7453376403172240179226) (lf 114912724082885) (lf 114912724082885)) (lf 7449747505) (lf 1117002667811340360)))) (node (node (node (node (lf 1204363) (lf 125353386082390) (lf 1204363) (lf 1204363)) (node (lf 102816082649251) (lf 9150621013826612281444) (lf 102816082649251) (lf 102816082649251)) (node (lf 6375989319) (lf 828753601907441700) (lf 6375989319) (lf 6375989319)) (lf 1728691)) (node (node (lf 7527046280383705464964) (lf 8265060165114212745244) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388643) (lf 7453250292487068925960) (lf 12282388643) (lf 12282388643)) (node (lf 696393) (lf 8781695123058330501190) (lf 696393) (lf 696393)) (lf 3490077)) (node (node (lf 2214780949) (lf 9150611975841031946284) (lf 2214780949) (lf 2214780949)) (node (lf 17248493729) (lf 7453250294686092181516) (lf 17248493729) (lf 17248493729)) (lf 123710025113761) (lf 3424613)) (node (node (lf 8191210140627843104918) (lf 8412670170690432434248) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4899528713) (lf 7453223278585886048278) (lf 4899528713) (lf 4899528713)) (lf 8121032805) (lf 981879286095626284))) (node (node (node (lf 9463472261) (lf 1035951068658057312) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238059478307602444) (lf 7674476113383164837896) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6510223377) (lf 7010555472807673069606) (lf 6510223377) (lf 6510223377)) (lf 16577781943)) (node (node (lf 1433759) (lf 8486484144393913319452) (lf 1433759) (lf 1433759)) (node (lf 105015777091735) (lf 7453367386077380771848) (lf 105015777091735) (lf 105015777091735)) (lf 122610245001371) (lf 3522861)) (node (node (lf 102815008792731) (lf 8412670160794827784246) (lf 102815008792731) (lf 102815008792731)) (node (lf 8338874188302428700867) (lf 855766396733407252) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15369789635) (lf 3252619)) (node (node (lf 12013838499) (lf 8043735291414593568844) (lf 12013838499) (lf 12013838499)) (node (lf 1044949476249747652) (lf 7674728322658879438870) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 15906463915) (lf 1008906381149601846))) (node (node (node (lf 73733) (lf 7527046286976412385308) (lf 73733) (lf 73733)) (node (lf 7449485359) (lf 6493929528659879837704) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 7453277332776530870314) (lf 14698586323) (lf 14698586323)) (lf 1941725)) (node (node (lf 10805715085) (lf 7822257251347178405932) (lf 10805715085) (lf 10805715085)) (node (lf 34638576050203) (lf 891789696731086860) (lf 34638576050203) (lf 34638576050203)) (lf 15101305051) (lf 3195205)) (node (node (lf 15944730714125) (lf 900822185827434554) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377215173) (lf 101166210138132) (lf 125908377215173) (lf 125908377215173)) (lf 1062977070778040516) (lf 3359103)) (node (node (lf 1026915284114751620) (lf 9150621000632472748108) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 6272640667264605274138) (lf 1679437) (lf 1679437)) (lf 1941709) (lf 1008908580441292858))) (node (node (node (lf 1400971) (lf 7527109337371195686940) (lf 1400971) (lf 1400971)) (node (lf 16040583343) (lf 828750301493461000) (lf 16040583343) (lf 16040583343)) (node (lf 5839052823) (lf 7674737344151785357360) (lf 5839052823) (lf 5839052823)) (lf 3178765)) (node (node (lf 14161207443) (lf 8265096202707324796972) (lf 14161207443) (lf 14161207443)) (node (lf 4228341815) (lf 6493947545257412608012) (lf 4228341815) (lf 4228341815)) (lf 6376054815) (lf 3244369)) (node (node (lf 2080595991) (lf 8265123232001670463546) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 1044946171204288532) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 131407143526567) (lf 981870490002604060)) (node (node (lf 3288637449) (lf 1117012562409111638) (lf 3288637449) (lf 3288637449)) (node (lf 130306155323533) (lf 8781559990880253329434) (lf 130306155323533) (lf 130306155323533)) (lf 1657385143260282928) (lf 1008918476045942860)))) (node (node (node (node (lf 1597587) (lf 136348502523990) (lf 1597587) (lf 1597587)) (node (lf 6862972516324592599178) (lf 101164465954828) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448519) (lf 7453250307880231714852) (lf 14027448519) (lf 14027448519)) (lf 958549)) (node (node (lf 81605370723245044590002182) (lf 954848888681562140) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416606373) (lf 7453277314084833198088) (lf 12416606373) (lf 12416606373)) (lf 991329) (lf 3309863)) (node (node (lf 270359) (lf 8264979114614571089974) (lf 270359) (lf 270359)) (node (lf 140750240481440) (lf 882806691430170636) (lf 140750240481440) (lf 140750240481440)) (lf 1013431976714698912) (lf 3359079)) (node (node (lf 10805829789) (lf 1008916274136924232) (lf 10805829789) (lf 10805829789)) (node (lf 7047094345) (lf 828755799991205910) (lf 7047094345) (lf 7047094345)) (lf 860233) (lf 1026915279751708683))) (node (node (node (lf 13221601413) (lf 1117015860944044043) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 792708304429285384) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085556937) (lf 855785095410728998) (lf 123709085556937) (lf 123709085556937)) (lf 140754200477928)) (node (node (lf 1187857) (lf 9150593952646429409308) (lf 1187857) (lf 1187857)) (node (lf 135802102669463) (lf 7674755336560062316552) (lf 135802102669463) (lf 135802102669463)) (lf 990912328639266970) (lf 3522871)) (node (node (lf 120409073885339) (lf 1026920777310191670) (lf 120409073885339) (lf 120409073885339)) (node (lf 97926090784102505085681668) (lf 765696601867108372) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15504007331) (lf 3449251)) (node (node (lf 15235080355) (lf 9150539935839179931724) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 8781695096670051434518) (lf 1663051) (lf 1663051)) (lf 130857723248810) (lf 1035927979182309430))) (node (node (node (lf 900799099506311300) (lf 8264916049926136627228) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243495) (lf 7305586267904576503816) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 7453340383171314171946) (lf 14698569875) (lf 14698569875)) (lf 210014640652350)) (node (node (lf 11879456905) (lf 9150422824656682041388) (lf 11879456905) (lf 11879456905)) (node (lf 11584834533905444192282) (lf 1044912086343385100) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 15101305045) (lf 3227975)) (node (node (lf 85837127663781805736280076) (lf 8265060181606887161914) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117111747289221) (lf 909820588183601172) (lf 117111747289221) (lf 117111747289221)) (lf 1892455) (lf 3473791)) (node (node (lf 127005338427555) (lf 8265123246295321624660) (lf 127005338427555) (lf 127005338427555)) (node (lf 51132727140421) (lf 828755800259641370) (lf 51132727140421) (lf 51132727140421)) (lf 15906480301) (lf 1035930178205564986))) (node (node (node (lf 80999653353768227677749252) (lf 8264979100320919928860) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 401455) (lf 6272631650169745866760) (lf 401455) (lf 401455)) (node (lf 8120885333) (lf 909835988728627270) (lf 8120885333) (lf 8120885333)) (lf 3326221)) (node (node (lf 5704491029) (lf 981879282807259180) (lf 5704491029) (lf 5704491029)) (node (lf 12819325103) (lf 7453178237092054122508) (lf 12819325103) (lf 12819325103)) (lf 123160269373646) (lf 3490133)) (node (node (lf 6375596055) (lf 8412724206189379584058) (lf 6375596055) (lf 6375596055)) (node (lf 927851487757353094) (lf 6272586621870053474326) (lf 927851487757353094) (lf 927851487757353094)) (lf 9076870068535266394278) (lf 1116978478555529244)) (node (node (lf 1333122667527847972) (lf 1035953265466703958) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 8707800064226900869260) (lf 828753601639006240) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 958515) (lf 1117004865827602443))))))
set_option maxRecDepth 524288 in
private def p22545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c63480e1075a0ecc6328c6318c2102c1f086e29acf103420b8c650756318a6a9c04904aa013c03781b1176232246a98aff17960314112817304121a9c3a38683013e07ac0f98bd517ea00e402e806301c20eb45f9840b17dd0006062822502aa00026a9c2550362350c02781eb021a029402e8d21007233e40778b529a8703ac67c8d219a4205540a98ad89a432c1c0ab8b4e800301bc16b820d0d5a1c3433e8cf9000201fa67cc06f02f20b5c6c3812e991b09546198bdb00de05e416b8bb11802033c6448b13044a055410586ad0e1a19f43498d94991300dc0278d209763013c0c28d669747350c1054b858cce32b20bbcd83170a313c6398beb18be2ec4024825300da05dc0d88ba1181e033c6b88b29044a055410486a70d5a1d1c38686830cfa027c03f80250062017e643804d00c6017c1d38c8d081632225d0c1eb1ade30b25cbc03719f12e165c28be51876315c5d1806d02f20b5c12f81b10556354a5c2cd711b162e145d081eb183e35bc08f8c04970b095403781b11b222e14575817905ae0314112820d0d5a1c3433e8693172e2e3c0aa8d9580fe00040974b979ade07ac5cb4d919b2a36445e58117168536566c881eb199a00e45ea4d91855605f40d8806f04aa0b5c6a94d8b84aa30cc5ed8b9d162601bc0bc82d701e2089410586ad0e1a1a4c097815716b5360e6c18d909b1301b46c44d839b062a446c58b9c9a2f01bc039820d041606bc1108d171831362e08c8b5a9b07360c6c5825f00da05e46ca8d9318ad0e1e02983869b2b0b5c0d88d53841a1a9c3a386cd1aa5364e0f88a969b23313c6c7cc731b1b07c45594d8b94de07c45f24d89826a361e6a3820c9b0b17641244d479a8e1a426c1c2ab174607c45304d8198de35fe0f88aa897570aac5d54d7d920e13c447f46eb8da61baa347c7450d1d35ee03a818f1ad135e60718267051135de0c280bc9aeb029405485069a0f037c6834d299a520832030c04d007201826b9c037199935c601b804d1a4135be01c8ccc957700e455d4d6d806e2aea6b5c0e7083e02f26b4c0e7084202f26b3c10d001633e2033c03b00cd0e1602883a90aea0e126b2c61b19491ba63a386e89ac701dc13280bc9ac3038c0d44d5f80a2099c05e4d5d815202ec1444d5b8eb619726acc02701051a26344809e9aaf029405b82889aab0d342ae46818d02027a6a9c2d705f51b3e39486ce9a13001404f8d090cd1354638686ac8e6f013c0c9810e8da305e403686d08db31cdc36c46e58da61b92368c2fb025e1b4438686929a9f1a0c04f4cbf813e10e465f86809a1f06cc6874d4d8986115427684ac9a9734d40ff8d498d461d0269ac61b1a691b0e3a686c29a8f1ca435546f98df21b4c33f4d458412350e03f8d418d5a1c3433e4d3f80e6036411f8d169a7b071c1524d3b84ce078269cc63d1a6f194439d874d0e951a8e39986a29a6b188431e4d338eb61c0e3a687028e7b1cfc39e46878d0e027a37dc74d0df534c60d2831e9a5f18ac27886609a5b06341834d2b85160bdc16d4d05809e06446824d29813e34243534d27836215840ee469d8e6e1a72692c1911a470adc089c04f0225348606a805c8d831d643604d1f81720c1a33cc7470cf132d63058651196a1cd268ec7570cc1346e30d8cf50eaf194465a87569a33328c3894d17807a024a68ac7470d4d344e0d283208dc705c40aa809f01021a043a286768cdb1b9404f866d0d111a16342809e8dbf1cdc36f469f8d3e1c343714377864e11e41bb4cc78072331a688c079083a02f2687c27300a20ad40f04d0d8e521a42685c4270a0d34263a38682829701d40a5466b8cd61a7a683c03700b9341615b810c829f01d4079814e9a07029405383069a03014413981b303c133fe026806299fb014413981b303c51cc63af85f50ce319c43984cfb8076017a67cc0dd00b933de03a814e994b188465246bf86a219ce2728468837f19cc35f41bd837a06fc30c415d825a057233ac7390cea1d5c67ac6210cc133ce14682a299e318d433282cf0c8533be0da803d03ad33b631686608d731d6435c4ceb89b61962674c107055d1bf639f86fc99cf1c2438886c68e031d643804ce5834a149a337c66f0d7a0aba671c26f043d33862eb84db079e0fea226c65d0be61d5c3ac872a888b1114054844c957b155c32b8468836f06dc0da82ea9577013406f805c8a370cc428d46e1873e2b041ca8aba8d1702a405c81a8873f0e7c1c88abc86ff014c1bf45718dc21ca434545678ace15c430c4cdf851e0a8266ec0af016a008a66dc5c919b318742a78cd78ca21c5c39f874e99ab06dc0dc861899a7014c212837e99a310bc05e46458c661912667c0dd030a06a2666c0dd1997013402e4cc989c21012663c04d076a0182662c5170842112a661c5b30b5e18cc30c4cc1809a0ecc0304cbf8e8a1bca65ec26b0bd9146e03c842507a9145628d85190cb1140e28a85110cb113fe0c481a90cce144c32c43b18a0602e427f405f809a03841d8805e997707540e68022997313a432c4cb78ca21c0465ac7590e9132ce30d863d0a9632c639d87158e9a1c52657c22f0d67194435987330ea132b62ef8cab89c21962654c4c30959329e21e84430179329631e865f0e72328e3ac8756994303ec0a44c9f88b2116c0114c9d88aa12aa64dc5cb099a0f9a64cc1db03fd) (q (ReplayFast.packedGroup 6 0x1d563ac80250eaa2984016803103e633fc5bb83b316d929860928ad88eb306c412987530eb23494575475984a606c43a9811715b11d5651a802d14911d4e06781550ea30894196474580021d141858bca8e8b017c33e87451809017e5ed805f18651d260008d710e922a7c1858c0702462d8a3a4cd711b2235c4000874903e229bc3a8867c848b091432c47519492045c6928a608e9f1b04353474d80420da23a5ccd503ad1d2602f8bda8dc711e408546d184ee17b233ec05f0362094400086d10e922c1c11280c50412354433e86e28e9306c4128830b16422d9c11280c502ae00b419646d183e21b441858d731b011d1e14782ea8e7f00e4665473586460dca1fbc3f7012d1b8e5838d21169e00b403f46d19ae229e2366c5c90d591aa62eb865887eb176c65c405f8002017c60083f51b062a421fcc19102250fd662280cf04a235c4589822502aa00bc60c8039199602945ad81171a462e72197c0db07ea025a017c02f035e0cb603f8d4104110b2e197832d0c31082e01e824507f2025a030c17b0d01017e000830b1889000602f82a904160004366405d82ae0b2a000c6d104161cfc0008d9304a60134371805c80031cfc10582530da2012402f82a900de06c439a86a91aa21a740ee81eb03e207cc2af800117d62f2c57f8bd514de2fd4061817300c61a1c5f985e5080e102c5fb85ed17de029c1d680608003082c02f82a90362094c368873503e607c40f58d510cfa1aac367873f0e8e000455947478e8e03141128691181e30b46478155007201fc67f80310766321a3a3c69116511cd61048735044a2bfa39fc20b0e7e1d160f581f1183e35bc54b473f84161b4402f82a90e7e07ac0f88bd51ade29ba39fc1b104a61cd435586cf03e21a445d08ab28e6b083410482d7044a2ca2368c20b00be1b4415486cd98e62f9462b82d704b606c436646d19ae2082c6c9820b1ae2017c6c681b104a60aa40f88a6f05ae1b36348820d1a2a1b32165c0ef0e650b0e161861105951a7e34f83728417017c1548bdb189e30cc61d82d704b61b44589822504161aac36786908da3313c619805f055235c45488d8716b62f6c16b81790e6a054412d80ef0da11cd606b825b1a2e1aac36782fa8e67096c67c47258096349a1bbc41306ed1b862c486e08e47014c6b5471f80d635621cfc3a1073d153630e854c810701ac041420980de0822098c06d026104d6036813486e7012c1b9407f80d601fa1e1c07107850dc6025837086eb012c1ba413380da04ca0eec04903b9042e023810a878301c41e0408180d6020238bc4331935119e30f8466841b01bc10643c580e20f1231ec61b0c79082e037820a8a9f18742a745498c3a15222a5c61d0a951c4639f87228d7b1cfc35e46ed8e7e1c5a356c74d0d591b9e3a686ec8d5f1d3435746818e8a1a0236ac7450dcd1b2636a86c88d6f1b5435b46a58daa1a92384c7110e111bfe38886fe8de31c4437846978e221a5a38cc7330e491bbe39986ee8e1f1ccc38c460b8eb2182a386c7590e3d1b4e369870e8db71b4c36d42f38e1a0bca002c74700091b5e3a386d68ca31d5432846cb8ea61942356c74b0ca11a9e3a486508d271d4432846698e9e1942305c7350c150bce36582f2800b19a4002469185ae05e412d82fa870b107c1c2468380a234ea1eac07719c50e0e0728cc4870301e41ea409b80e6026a04bc073012d078602881e083d301440f441e580a207920f1c05103c5079e02881e6843f01dc10f417780a60e0208ac04f022901960268064812b01cc04a409380e6024a04cc0730131043e027810e829b01d4650414980ea05220a3c075028d04be03a814c821b014c1c1409f8662334a031c0e1198d017e0bb8063189e31cc5f58c5f0092094c03681b1021a303c0b880cf025e2ca4112815504121a9c35687470e1a1a0c33e809f00fe0094013803100be2aca097cc7319123632086cc5f03622fac0368c7304a62da40868b29018a089401681571a8904366c7804f172d018e0bb80630d2204345f28c3b18ae2c74036817904be0b5c0d8820d0d5a1c343498c63191a365a086c10d025e2e8c6c981b103e2000612a8a79000228d25d1c06d04aa30cc5488c0116260b5c0658155004e08945d1410d9b220434097cd5317b504360c28255009e05e416b812f021a09540d880eb19f207c45248157146904be0378b1316b6089407781570416351c097469182ee1a445f28c3b18ae01b40bc82d704be06c410686ad0e1a1a4c6ca8d97980e365c5b14111809e04426cbc06d01de054c0974d95809e0614086800b01d61ca2348c0630d2236466c98c329b171504011469180c61a446c58d531b2209540d880ef19f2054c0f88a789b2307c45244d8b9522361e6008d8382462d6a348c06302ee1a440d8818504aa013c086800b01d61ca46a9c1f114dd1ca606b807319f205446a9469182ee2f6c0c2804f021a03ac00582d702f201bc12a8d8302a204bc34887290d560a041054d8381ae01cc6a9c09501262e140d44cab8cce32aa031c17700c62f9461d8c5700da05e416b825f03620834356870d0d26322458e8c63191a301c0aa8cf901de2d8a646c04f030a0432631c06d01d604bc0ab8b6280c705dc12a8c8d1aa62ec464480630dc700e40f58c1e80c7013c02ecb17180a033c5f0806d00922d7c01681f300ba) (ReplayFast.packedGroup 6 0x1fea53cc7551056130c038806d16521c1c3778a6f14f2202c0358bef09d21fec2e78be694df171c5374a7980e201b43aa882b09862ca438386ef09ce29e25c7c7ed0966213c2ea83570b522da623486130aad29e63f6807100d611c45c3833906a2210c3fd85cf07d51d5626e84b3109e1d545b4883914f22f825b4c75509ba2bfc5b4880a8eab1374259884f0eaa2f82537ca6114dd1d563aa85c700e201ac2ea85d710861fec1f5833b15fe202a3aac5c70dde175442185d90c3a2e3c3d1436f834a0b44293852106421d5418e436586ca003c1b74c018d2619c42fc4bef8966213c5f0c6650cb12f6e06d8096903718542ae47ed90361fb25c7cb8f0d252da626887fb0bae12cc4278b398cc6196240dc48b10352bfe26c845708d512ce259873b1a6a2da42cd884289671c0c3738b69108601b403885c909661304587883915fe2ce2259c703096620e42488bdb101512ce5b488430b921b9c038806b09661fec5f0880b09a22f9e19d83ea97c31c0c5edcbe108d512ce5b488430b2e1724381871500da01c42eb8bdb10162f8423783390a92206c2948605096620ac1e785c30b7a12e413884fb0bd92f860368071089e115c415881b096713cc2594bdb8bae01c4381806d09622d6c4154bcb867233825d5c45708dd2e8e0e882a4974307445cec28f05492e3e17882ed0efa1f74147813f054605a418582e696ef01b4035819b02bd2dd60e8855896d32da424f883896d32da45bb8b75170f0d5c2384b798cce14725bbc4df16eb12644054b698fda122440d4b67851e2d8e10a82ea96bf14d42de4b5b89ae29225a9c2f505cd2d3e26d83cf09712d0e34b86ca957b0d5c55e4b3990562ca627784ae96431b5c37a45378a7214dc0114b1788ae12e2258c4c509612c4e2e38658961f01b403884c109ae137c41584b110152c1e10a85be95ff136c53087fa955308541724a97842a2a4614782e494c301c40358a6094f31334537c5d70ff5298621983e89493199c32c42df85160bdc16f44b188a612c2399c26f05c234b2394c4db097d15c601f809486ef00945c3410b808e11e41bb857102151b3e29d85bc8d57138c0b74677806e0252292c5df0805147e29286550a3d0cb6134828885f7037c099c03b198103be2aa836d09b211aa062c1d705220a8a02ec25903620cb2017c5d5018900960a3814b01f612e2000c001005e30cc0128a9700ba30140918b5e80bb0c4c62d4025804a29846024025809a01746328025018e341c58b405d81be307a012cbe118ca037c026806d009235cc6668b17061e0024012803b1876019462f8c6104be05e41f080810cee1a042038d67081e319c6358189026500be0178059005e0004554805d14de2f2c02680c31a0e2bfa02ecaa9005e017400081b114922c1c0268d071a420c24637402f805e0bec0778bcb02462d0a077c2fb005e017407780008d230644087441b8a86362a12dc4a30a0d03be12c81b1009203ba099c26b017903be53c872906122ddc367873305ae096c348820d016e064c3558d0d01de101c0738b7716ea106c27a81330ea617642eb81510132348253ccb670246302a399c72916ee1b3c16b825b0d22064c39980ef81de048c6c484f518211cce53c8b728d9f2da40918c0e8d23013c16b825b041a101c35586cf0d220aa408a8017001603ac6a1873301b2054405e828501251ca63948b8f02462ce2394c119023a2d3a17dc0011742000417d805c88372da45bc8b7502f2106c12d42fb861e0c4c0d88c7916a60c4c63c81b104b20b5c10686ab0d9e05e417d82a917562d9c0c2811501de002c3944a79881a2dd2017c05d03620004554802f14de292653c8bef149100be02e825900022e8c55d825903622a440174b0796ce04946054a91957601346838d2115220c24583402f9ae23484590802f18512aa60008313155200041898be7000201741898d71061e318a583cb29005e30b2548c733161e03bc0178ad880bb01745488b071b0d096e037825b05ae34a202ec001157630640d780df17b62d6c077805d1802045c0a98c45173a1ccc5f58c4e80bb000455d8c1916b62f6c0d78d73162601745b14c1f9ade307c03281ef076a31a21fbc41f02ed090e12183f698df31bc07787331652030c6074c6f969e030c56c4c6398f206c45a94c5788a612aa61dc15716bd301e14682a097ef10ac1c34bf3881a1a025a9cbf316412c3e587805d16a52fd62eb85c297e701745b34bef86122aa25f5cd0517cb002c6654bd58a6a155a5d1cbcb1ada2bfc5d1815916852e8e0178abb17a92e861898be6956709ac1444a4995661ccc0778a48972f013c6bb4b7782f205c46074a7994f2054c5244b63861e313a583cb0700012c762728658960f0c4c6224a9f860202f23aac269032a35a213bc19504ed1d4e2f687518a76170a3a4c50f0871017e2ec824a80030004637800100be316a3a2c4d10ca119f621786d084ef09dc66840c58a6a170a02fc00117ce017c0d882530e8a08941048d51018a01bc02480010cfa05c40aa87530d0e1d240128031155231ec67d8c83081631fc1d38cfe8e8b0004590805f000235c46bf400180021d141858c07024a2d8a017c227005d1d2601380c106591d163a4800100be094c3a2875517c22bfc0d88b43019e056401687508eab07c43aa8a61824a2d7a3acc3e10101))) (q (ReplayFast.packedGroup 6 0x2e04083879282cf1da405580a100ea1e740d4819b178d054e60c82d114d2088c0a981670f0a2f243b4822705de189c24f879d0cce2c4c581878f16fa1e5c2648b44960711fc3c94ae58806100421f836a8f170d4422542278ed20bbc30d84c109321e3c5be84e50f2e1e2c09682270f4319443648d2a844f01e403b85cf005e1e820b3c07300ee089c57287bd0b92059c3b582ef1032134c26487af16fa1ed240cc6211689089e54380ad00320784189830915ea059c2ec862700f201cc03b824b038e206439d8715044e1dec2cb85c90a9614a42e14af580e601dc572c5dd1875089e57a8b0505ae089a543c07300ee361240cc63d0b2e123440c415384461e1c60c82d114d21eac0b3876d0c4e02b40398077003201d40f0859d17a61d0435187cd038e1764124827b06120c4c0ff8b05044e0aac596815302ae2b923e6c07300ee017a0b3c07300ee01d40b3816d0626195c124422385a229a411187ab150e2b8c3e64af780e601d4578c4e702d92b8e039807517a12a1e54387cd8fae12143e64a9580f201dc2e8802f0fb52a1e3b68a870f9211fc3e64a878cce189c5be84df0f9e196426482f10b8e2d1253fc07900ee00ba536c61b05ee3292113c07300ea2b8c5824223844e088a535c6270c461efa113c65704422f12111c2d114d2088403c800900ee00645368313199a088c57880ad0032078403b807517ae2f740f88a6a844700246668313015a00640f080770446089c53f8a95150e07dc6174a9583da07ac54a4a7f815a00640f08077182630740f88a7e844f088c18b865900120c4c00c822103ae154c03b859d05023162111c30b0626088403c8073001201dc00c82d704462cf45864223844e088c58d4a6d98320b445348bcf16062bdc11080ad014229b41448b7f1616189c5e0876a961701e403b802f015e02b45858bc3181f175c6164bc38ede04b43fa4b0b8ba6313c585882896ff02bc055807900ea141425e4b3f8c2e0a9257bc22100f2002403b8019167e303c578caf7167a2bc259fc07700ea2dfc03b80751786045c59f4af780e601d4113822315ed2c36586822518452d1630d8c109607199c11080ad015602841448307063d2bd603b8af5160605540ab8b4496072bd40398077159a054c5814b0b80e6313c3bb807d050207245854c4f85da186c2638c119a6e2f4a607c22118212f4e2ce863c97a3138c0d2816a979f08845e4cb7b0cae2f1603c800900ee006460747f980f201dc2e887f896fb01e403a84d916f92f0609687b4965b2cb45618155165d18c63188ce894d330643f18a69178a1e0c096882f1792135c26c8bc097931f8c60c8a69178a1e0c096882f00f201d425f882308ae12044084bc596f6139c2718bc19022124c4204af180e601dc03a8af1179e08945e84b7d88ae12fa5bdc07300ea05b2536c079001201dc00c8b3c94d301e40048077003229b41108a69167b00bc0eb4a69989e29b40508073001201dc03a8ccb167a2bc45e98b7d179e29a41128309061604745e24b3d80f201dc0e48af3805e212a536c7c50f520bdc5364ae395e60aac5968b7b02b22b8a536c0a100e6002403b80751b0a0c241898b8319962f2408e8a6c8acb159430c4af380e601d45e08b3d02b22bca510c6930ce217ca3a7c07700ea0b74510874e989f0bdc3e24af580e601dc03a8af51786056459f4c3b83a2092a3a1c2af0e8618f2619c0af015a01e403b8c2d8ea617023abc7570cbd1fe601787f8981f00bc2e181d7169718541524b0580e601d457dcafb181e2d2c0ab8b048cdf19bc3ae4afb95f62f223a1c1bf0e85307e03c80770ba2307a614c4eb05ee346a60fc02f0f79306600b80ab0229304605680a105112d06338869295f72d040ac8afa981f054c0aa8ad2838709b40dd81e2838307040e18618981706cc0f14c058a0a02942244bef83fa312a5f3c6290cbd2e3e071818701792dde071818901792c3e132823914f306d410f4a6f8b9212ca427c5970a9e32c431e484387b60f6456a48398bea20ae33887409017048456147fb9a6612b23f6c1f115951f7607280d715b51e8e25383c08efb175c2df40ed81da03c456247678082008a29ec53d0c6e1862044c2870bbe022412441af84a206bc11182088d7f062c07981148d6b0b841ea466381b2025a2ffc2fd052a0b92259c52b0a950dbe26f8658846b137c52440698966213c11a876700d2198c1b7883880d308d435a85ff0d2e01ac034877d00da057c0cc87090fda0dbc41c8b0f0a4e10fc3d146b5846a1c2437886970bfe01a43be806d00e201ac0af81990fda0dbc41c8b0f0a4e10c421f83e90ff50dbe34b86be846b17fc11a880b0c3e0dbc3b386ca86df0dbc3f686b50b92172c42187fb0a6a0d4c2ab46b58966213c2d486b48d7f17fc0348b770ef908d611a86bf09ca1e8e2e587fa8d7f2e3c35ac5c9108508d62ff87670d961ad436382348bff01a43be84d309aa132440587fb1056115c35f87ec846b1d9c036806b00de18742ff884305ba1f7414782a5038e074411a87a28ecf01a43be84b3109e0bbc3ee875585a21c1e14782a286df01a43be85c70baa175c42187fb0c3a135436585d905e21e8a034c7071072138c259884f0cc61d9c034836e8e0f1fb43aa882b0966213c036807109862ca438386ef14de29e442185a90a6a155c19c83530e2e) (q (ReplayFast.packedGroup 6 0x2d4058804d0a0a2ab23f8c11f14b11f7e3ef811d02462cd23efcb4902322e2a3edc6330a76160a3ebc4dd027e05a23e7ca7303e629d23e6c1f503fa2ff23e4c4dd0cb11efe5b28a3f03ea2d523dec1f103da30823dcc5dd03a2206c15047b580a2013c14682c88f67062c08747af89ba05ba3d5c323071a0dc20bbc42d02ed1ea62ba8c0a8f3b30240f88c028f2f0cac1c044b5896a33da3c9c1bd03c104d625381348f17011c0bf86868f0f0c2c1724335866a18623c2c25903b9006602881e3003202f23bbc73b0e2a15223b8c4e30a451db61e784028a0314cc280476b8de21c6a3a8c2930549191e26184ef095519061a4835b004513b601f809a86db01e403b87508453054c1b686410cca08a43df86470f7a13b453781c70542184432144ed80020db432082290c8e1ef42e484ed0cca1c543968153015a02ac183831b0ed309ec2fa464795ea0002114cc1902a6191c0568229015601dc03a881d020e2e7c5c082d7060e2e9a323c00106da076c317807900e601dc2ec85c30492092c2e0852904f6071c2f085630e4e1a940ff46418002190457a85ac8c83191c535836d0002190431e873b0e2a01e40398077005e17642e18845049614a42e481c70a9519061b680ad00320784000815300f201dc320802f0ed217243de476989da01e40398077005e17643de8249049609ec0e385f514de1d3e376872e89db01e403b85e109d9191e1b680ad003207840a988510f8a19060ed8c4a89db17642e0436d8b3a0db42c481530b2621441bbc6650c8d0db603c807706da18cc2ce859915e50db62ce81530b120aac000859915ea212a114c153045216242c9859d0fbe19143f142ab8cca1902114c229038e00043d5807900ee2bd43ed85c90bb217042e185e10a5214ec2a587df0e2618bc0ed870d0ac508a63e6800082cf056c66c400180020aac3f181530f56189c5e981670c361e1c54a873b0d5a1e1c05680a100e601dc1448281163208a462a416786da1f5c571876d0992134c0b3436d8996130c0b3c7c916fa1f3a000c15306ee199c0008643015e02b403c80770c1a18cc113400186ee2b8c0b3800102a61ea43c1836d0953138433386a886db01e4039807700ea200403e802f06da13b4417436d9096200405680ab00e6006c0048b7d10220db4183833b05ee2c9a1bbc0010556054c1bb84a916fa20bc3d4807300ea1d3c57887828e9f2004039807500fa13b60968af8895302bc050807900e613942eb84030f1610021bbc00105561ea4176884102ce0a2c408861f09960ddc25485cd09d914062d2855689db01e403b85d70b8614a429d8cb50c5e2142254c07900ea113c2298729105d0dde05780a10892054c00082ab1082200440880790036002403b8433005e212c1b6833b18f90dbe0e4854e855719940a980ad015602841838289063508ae1158aed07b22ba2115c3db07ba2eda0b3c00102a61f140b387b904561ed45be87af08f61eca115c22b0ed61994039807502da195c321807900ee18342e1422b825a1ee426184a30f0a307c17680af015601d428087b31a9a13b43848a230d95059e00087c50cca054c60c80af015601e400d807515c61dac0b384a3025a1ecc11584df0c8618cc1c3850709e60ddc23b8bf084572b8c3b5812d0f0a01e4039801b001201dc03a87af045613843d6807d005e1ef41b68afc84571994571876b025a08ac3c241678cca054c03c80750f6a135c25f860f0c8500060a98167093e1e74000876b0f720aac3d7847f0f650aae3338b7d09be1ed4096822b80e601d457c807d0d521eb2000cc1902a6059c24f879d00022df41b784a9045608d4412422b8c3602b40398077003201d4264812d05160bb45ef8af9170208ac32886c905b60aac0f08bd88953059c24f8c1902a61e74000836f05160bb430d807300ea171c32984a9099204b4328874f15f22e04364822505b62f8c17a82ab063a35e45ec44a980022df4246881286df2df43bc87690eee0dbc3cb862705da186c03c80770bae1dbc26386ad0e7618f42cb87928003059c24f81530f3a000425480af015a01e403b87710fe2303c3fb47f1900e01e403b802f106a01cc00d800907ae01f4534477182ce127c0a9879d000212a4176807900e601dc03a8499005e1dc440487f10ba201f426a8af9025a201461484bc8ff3185c151477b9946197a3b8c07900ee00bc039801b00121dea254c15300f201cc00d800900ee1de43b884a90ede00bc3bdc5d715c912a617684d100f201dc017877b0676165c66d81e9838e0a9a000c167093e054c3ce8b0309c2135c26086570516189c176861b000201e403b87970ee21ddc22985c30a5232d2000c28b05da189c30d80ad00f201cc03b801900ea00bc2e185290a7607a400087f90ba601f43348cb515f21bb425488051052165c19d85488ff31fe43f88cb508a61fd257ec33b15f92c0e26086570516189c176861b00f201dc4038b0309b62094229802f0b8620d429485d119692c0e0a987790fee01f4403807900e6006c0048077005e20d4534c36d06762c7a3cecaf715c61264403479780f201dc2e88793805e1dea3c7c4e908011da605780ad00f201dc3298c2c844f17b42e242238bc2197a0b3c16709321e3a0b3c78502a630645be87970446139c26f8769025a059a111cb7d0f2e01d45bd8769025a) (ReplayFast.packedGroup 6 0x131c4ef4c538c5a197a336c28118311636140822e893718b433644958996131450443c788420f1c1fd4483884e141223ec47d0b1a126c2414489983e0b9223ec489092a11f24cfc4c313c912264ec89eb0912265224ac47f092a267a23ec9ad08fa27f2241c9dd0906266a627c78702dd30ee17382e900ee307a617c487120930b603a807705d130a624389f698471234250899e983f0a6c14e8022983b068c18f4c19907234d2609c5e30b2217ca608c5830afe10b41bf4b498bb62d225ddc43317752e2e22a8b8a87d310cc03e83e896f713bc5bd453f8c6e14fc30c4c0f89e613bc4fe4c099812282426488be9813130c26788b8980b13cc4fc4c038c2a0b925f8cbf1113a133445f4bf189aa133c4e84beb97d61334267889897d7273426a88ba97cf136422b804108dd1c1627787050eba2c0c5a9ccf502562d4a5f1c8f5098623da450c8a10986132445148a193be133c4504bdf8ba21ab25eec4d3098a132c4594bd78332147a5e8c4c509a2132c4e34bcf899621ba386c70d0e7115361f5876b0a990cd601e809a86670ccc19a4bc9852a0bf4173489197922f3c44884cd11452f3e26784d513712f2626884cb09a6225a5e3c03d01292f1645484d5137d2f0e20e851c978309ec1244bb788be051425d4bad88f628021dbc3b700760ef25d4c0150fd12e7e66b854a971f023c1244b8d993e11aa5c5c4f309552e0631584f31a392dee27889f296e313941af846e8fdf00543f74441888202f25b5c2f50cc12d962338b5f8dfe1c6a5acccb709612d362c88b2916332c643ae4b4986a614025a1c2c7167b062c07981489673165c2fa4b3182560b9a596cb4302c12ca631485e30cb92c9e53785f503d6158a24dc4850936264a370c4530c8d0e7e370839e93f713cc4fd4b2183060c7a58fc28704992c6e1a9855c880b0d5420241d386c2074c2ae4b198e7a34d2589c5e317cd2c36356873b1a691f962e486508f9b00543f2458d891e124423d89a281df01040774447882e111a1b3c58d06cd1e763e6879c96171084602410b82fe042a0aec2ef02b91dde2ec8776826b05ec09a476d89b61db23acc0c70eb12c161348b8e9607130c5944a618b962982579c41507891c9612e872488d3137c234483589ba2bca061c409106900b601680c28f6703cc3d94a6f8b1629ba121c0db04852bf606f8bea8e3f030438f4af98baa2d7a25ac18f09692bce09f84bc95e3195c329851c95db10bc574c27101792b962ec85d50f3d1dc60d28770957f06cc0f042338d6608ca555c58f039217442594aa784ce079a552c1b303c92a8629a85d50ab12a1614782e694d7036c04c478583621e12526c4df08d526ce07380e30a3d26c62ce859313651b864d886e0873f26c41cf8ac093630e5c526459f8b3e16744d84a6993e20cec4eb4a638e9e17d225ac0fb096919de06a867694bb06d40eb4a4788ae12ea0aec4c902b920d619283d9078105de2b68176902703cc68247e78bae15041e685bc8eef0854123466d8bc6197c3ae86bd0e220ab430385628a2b00fc049450387320f8401880c708160c8c28187ab0dba1b7c36b86f7067e124c21c450387320f8401880c70902121c19f8b210871112e2408487091a27aa223c06d009611cc0bd866d0f550fbe2e7854886cf188c29587770c7905662e78cb2802b05641b38397009e01341c48391071a298c52e8a6b0fce00542818a6508e6128459c881e874713a40b7416382c602521d0ca93154207ac542436782360d9a1cec3ef088d05660ac8a6906ce013c0298119175105660ac8a690712014c189839d08960e841d18c7688970e740ac8a6907120e8c0f88812874729ac225439d94d2014c1d1815914d2014c1ce83890a2a0b4452345158712112a1cec3a1073a3242225c0b501461454225415994d2056441a4a9589b610020acca6902460d9a061c15901852a3e11d80928187030c0404a6986ce0134029804f0236297a00ac015000e137c5554a4b816a02cc2f64a47816a028c5344a45959621060f88ace86cf21041c48015000e1f9c27084df06ce014c0268a45148e0e745b54a45872e0e3452248419082292c1cb8a8e9497014c0288b591496014c5b081f1151f0e24029804d148e0e345228a6b016a028c524844a9083014c420839707422dc2420c053009a21045234a4b871202d40518053009e01345258a95157e2a9c52c838d154a112c5358515151d2afe029804f072e04845d44a9580a62a541cb83a11901292e5258315157d0e8e1ce83a319252afe27583130a421f9a556c47910291f9e1c487e694d702d40518a6a8ceb19d469a4aab89c20d9a54ac053009a2a9c1c88aaa951f047c53b4a6b87e6111a51bcabf07ba28da534c4470bb616ca409c05300a2204c6294a4d87420e8c64a4a4b9496014c026805b148d292e02d804d149a0e243f3804d009e28e4525811f1475292e28b88418722292a2c2c5330ab116062c2860d0b0120d6029804f171a04645a648258c42197240ec3cf0b790dbe273846e820b17441b74103820a040c684481b8c6a0b3c15547f785a21fda409c05300a201341c883a1151d202652b811b147d201e028804f009a201c52a81271661201e028804d0242046c51e47e7900e205424e87e6900f121c24587e8900b1edc0ed88368fef02d4058804f0fee04842828bac8fef)))) (q (q (ReplayFast.packedGroup 6 0x15a62b486189b0317342e488e29ad30a2c16d4d479ac62a4268cc18f028d28fe0c98112900b20146b48a3e9657103c20c8b2a99d3045c56846db99f6149a33fc6db0cfd339e43781db117906ee0dd826d03c1335e0c28168996b28444f68491142d32962128331070d0f8e1f182368e930e443a447e98baa1fa264bc04700920ac2612c3cf0e512f0e13a81e6977f13ec5e184b89753109c1c04b9991fa124c4894b75893e126447b4b27996a3292583c5e30b2229b2558c5d717c12ab64bf82f712952a761e984b894972c4c68c8a6e948f0b34679483d85de1ab241bc61b05de13545864831859a301a415c0411a59205667384ac8cdf18b43378cec8f57060c0a346e3882e1eaa1b8c411064e0dc220ec17f0dc50e36191838d08ca0cfa1f8c0db083a0fc404a800f07012016091811d16651fa629a85be8fb7136452347d38a7600aa3dbc62b0cde34ba3dac3bf0b791e6614582ac8b4720ac31e44f782320b2608b8a7a802b013c0268b3b03ea28e2002c00509ee014c02880150fb620f200ac0150b461eda00ac4f700a2013c1468637059a0b22002c4f7000a15ac00a87b7059a1ed200ac4f7002a1fa42d3883d0b47168c41885990b9200142f0862717a61d0433885f505021e645368d650fa61fde17a8a968b4713dc2d185a51751168e27b85a3107a14cc00285e1008617545ba87988b4714cc02980510b4513de5258005802a1fa4002883d09ee20dc2c987f7002a1fa427b88370bc6014c0278805106216a45df8aad192d201600a87e909ee20dc31485e300a21d9458982f5102a20141688c4c902b014402782cf05851d9629585c90eb61d743af87150e2219c459344f780a601442d38580800b001441b862317a61ce46518051009e178c58982f5008613dc17b87b7059a0b0a27bc7990fa6042601582151805010e2ce82810b9a3062002c59d002a1fa405a80b30162028c0298051000e004c2c085a51062172469a86210e72328c35c853b0b0e205428286370f6e2ac460c80050cb60bdc3e9802b0512075c3cc81c91849001600a87e900a2014c2c085a5106217242ce86211a6a1ce465186b90a7620542c3863700861edc5588c190bca179c3a086710bf21d9405980a3009e013433084f719ae1f4c0158289153a00145cc402b8bb22c1a002c1d90b9216740f680cd1966213c6a786070a5a00ac15781090009335e3db828b19d12ac63db80b30162014c02682810f3217642df8215060e1f4c14582f7055a198415781f108f22ac2650c3570a012f762bd8d22975713746a3452581221492530c4dd19411dc6333877091432f7445041d38bbe074a3b6c5d70ed90ffe2668a6087fb137466b439589b22eaa081c04702050d061ff865707f900ce01983950646151c232834097bf18745ef4d7f85260a8a6bcc1c70a9d2dde1358b769aef13bc6764b1f810e2c7a6b9c07300f2100a6b6c60f0c2203f26b5c0d5012d35a6091811714ad15e62bc86188d5706943554c6d88a6119a61cc363187131a60c18cf6985f303c6348a08954731b455181f1187d2a66011813b187529de0ea8a988a7b0a3429e47f1985e244a3efc7df0fe229da6b3c34f08b211ba6adc07500ee0baa6accd5913d613344df4d59899613444e84d2d80f234b26a9c19505cd351e09e816c9a8b027c2c04cd7827a335a6a1c26504d616fa6a0c03b19fd34ee17a8d649a6f1b0c693475980621d62699c30b150934b619580228d23076c4f442c585921a441624d2984e6078a241c483097d349e1768d2a953331441514a83930613c44ba47bd95322a0c3de8c169847127c6114d17859231d607b861898a30a44149802298730d3c68d432f807e0cba54ccd1715312e6661c847917312ad663a8ab503e2314254eca9d08f2295a691c27503c5265624c849f1329348609e84be9a371d4415282910045345e0fb81eb15152abe5578c7103e2312a5c6c4e7171934362758b189a0f02443c74a99986a1ef454c4cf98c72186267ac4dd027212fa64cc6211931168e2d186330b05334e6698c3503ea2a62292c4e90a49338e0ed8a149703131c5c04cdb810e05aa66bc45f0975334e0f981fd151533462e58b4496332c644124a9f85fe2a7a663c13705d133162ec8cc189c629224cdc087050e092224bc99b092e12044d148e1893212844704cb5893223ce24688f293372774245899a994b23f42408904876f0ef41db8cca994304fc25f4c9b884e1472086c3290219319e63386a6993318ac31689408ff718ac27984550ff6197264ac4e708d527e624689f89927121c5004b3185ea2cc4256453f8a7e008a648c13f05cd2d4e2798b52991f0da401081d6991b114c5a9c73b0e721c0c6518b53095908be102822e99131c743528c988ef71dec3954c8785ea320e315845509e61fec33043a3811a0e8a301c6031951320614085990be931fe2658be298fb18b468e4c7b8996130c4f04c798e9e17e263bc1db0ac5110621d844098e70b2c1b44b5f96be153a3c9c2750f2531be05c84488cdb17342c885e30cd91cc62f18731165131ae14085f498d313c44fb4c678e0212b2632c9df007e05b2631c6410aad31861ad855a98bf194c1904c5b8d5a356a2bfc5a50afd316613a81e098ab14cc2ad4bd189d620924dccbd11371277e0b4816d01ae025a4dcc9b9099a130c4db49b99372) (q (ReplayFast.packedGroup 6 0x2fc07680bd08462b6a085c011002e016c570810b017e03b405e8adb084215aa085cae1021615ac09a801f17ee2b5c5688a3f013a2b2c2b0804901e62b14036805f02f21a1c33580f701ea002c15482bf0f0a077430c8acd035a1a7c5648acf0a6a36845874135883210546e0410b80b6042c31b8112821703dc07a853b0c310276392826080bf093c00e813503c2098c570805f15ae04d404e80eb002e016c15482990582157c2b785e904b22b7c07b845f1586141c56e841d02161a3456c86e50b76372c566839316562b6a160c135049e00740f14263826a093c00e81e104c615dc569405f826a0b0402f8135003e098c6e18ae08aef0ad409a42c1826a093c130c01d03c109662bb8578826b2b2c12f8ad304a62b3c02d8017049e04d43b38a2f00222c140948ac6826b2b2c12c8acd04a62b3c12f8ad304c22b84127805b026a0c1c1878299158e0c242dc8d17058233a4561413584c22b842148ad9085a2b5c193842f15ba0964566825f15a6027407582d305c22b1425381350d2a0f1637583c49657357c12c8aca8e47103c20c841515b62b5c56c80790e452bf602d810e888f2bf456341ef876a039c032406383d607cc564806315bd064609481ee82673054569405b80b62b1c0998ad30322047e08f8ac28267016c563811f1586064c0998adc80b7016c5658dc5145e07c459540ed819a0344076441795a20c244204375823a2b0a067c0cf019603b656381f9145d017e15a8ad280b7016c56180a5016e017c5178ccb001a1c940f0405f80b62b0c05b8dcd15c22b4402f82bb157d016e05b844705522ec45178dcd023a016c5708ac700be060c0c481b3181603b456e8bdd0abe2b5c20e8479082e1a343728374888f029405b81e1001a06cc6658a2f1b9a017c57041fb88322b820f7c313158d017e56481fb03ee2b7c02f8ace8267029405b8dcf145e07e45638ccb023e00345618ad102662b2c15d81e08267373c51781f9158e047c561818b158a029466580391592097c09981ef15bd04ce0948a2f02662b5403283ad076a2b5c56d80d1088d373e4058129030a2b1a6e6cdcd023a2b0c0c88ad3032615aa6e6cac7030e2b4c0c4856a9b9711e41ba405f814a15bc55981c300bd08e611c82889b932b6c07381f7159d371e6658a2e9b8715ec21683869abf094412e8acf15c2039c2118d5e976307e46e14b9781c62e5a192c409064a0f0a0fccad117622b7c6b78ac903f2371a5d8cbb11b8b2b2c6e281eb1655371e1898ace9b8b35bc5644dc3823e2b1a63ac0f518e9370656c8ca515ad36fe0fe8ade8ecf013406f80bc85970b2c3b34cd3814e02a42f64c1586122b425d8cbb115c209d42b781e3001a33325d8cafd159e037403283b516e52e662f78ae096e717bc56d4b2b959e2bf61898ad08e4b0aec56842b5856a2b42033c327064a2b5c56a83a700cd1a7e0f981eb03e22b7c5648a2f0bde018c56d465b945e302c17dc1f7159105ce0b98adf03de2aec56441739b7e0e2417d8ad5075a0ed456b8b2b0ac20c8c34f82fb15aa037c037826100921584392841906460aa45d88ac715a22bf4569806507120ed41b9817315b515ae32d8adc8acb15ac2b243a5874a05da5b7c08702dd2656250899496ab126424f89e6965f25bc2498982955f04840938129165d2a265ba8b98950313a41fd484390862dba53dca7b16e60f7456d4a7b87c20f6456c4a3d85d6063417247cf99a62aba3cec79d0f9e29ea3bbc1c70eed1efe3df8a3d149e07c45ae4a7d81f2051a51ecb5503e628f21d0c3a11512305453e83a1151230545404a89874207e40fd81ef151129f60f98a7c9b7f037c0324dbd89a613544de4b8789be2e1a114c59d04512d560fa81fd16a936ee26b86589b7317641b64db58bbe32e22bec6110c2a15f2114cdb50b12206c3a381530c8a08a260ac1f503fa07ec60a44ad88aa12b26daca7f1b6936de3a38228844f02bc056807900ee089a0b9c6e502e536d62cc884a8e8f01dc03a87469b6718441504db18bb6155a6cfc5331b3d346668c887f099621e268cc4cf09a625a2394c01f08ba1ca468c84b89b5f22a426588be9877133c26588a496732ce44bb84cf10f92ce626484c310fd084659c821109112ce601181451875213e2e48b3886432aec190476b8b92213a1f6c5cf07da1dac2a74727837e1c9a6d6c1a50a4136ae2e485cb138536a60ca8520871b127c4f44035806a0e326d3c62d05ee0bbc3ab4da58bb2368e29d85be9b43085410e81d698ef18bc63b4d9f8376161a3a6c00d0e99367614882a09b3717740e885849aa717742ac4c7981ba06a25bbc42f16ed30f663c854e906b0f3c41a4c27885e109c3674c1b831e354a3ccc1db0f310e861d08c1b03e207b46134c1b983607dc61e4a9383f207ac549450d8a1a06726ccc4ef104935ae01b8d6a9b2f00f45ed42d985ee0a2c16c4c718c4e2f4a615c58b0bc618a4226417382e603443444c21984230ac63881eb1895308661081f903de30d2610cc2103e6305a301c4ef19461c04301865c9b2b13942384d938c3e134c3564d918b3a36422d1c5a30bf136462cc8593142d06f60f381e3057a06f26c7c01b06d101fe013807e9b1b176452442b9831a0b8401241c1857207026c5c4270f2d362619384a70789361e08f8a389b07128c0a443d586520dfa0e0c1c107a9) (ReplayFast.packedGroup 6 0x2f0a20cc2f105de237a20bcab907b62ada20ac22b1769104e06b80988823104c3d14407807a05b2201c7990e4e31da1fbc5d917c10fbe146853d0a7d0f1629b81d104b10ea60e883a58cae30e4064439d88be117465d43978bae20721c9c021043e09c43f3438f8a8604d20f6c38f072629d40f68bfc872707dc0f58a72871f2fec53881f117f10e3617084b48717007400581d6870f00e467f43858b3217342f18a6315550dd621985f286e716745e98d4904010c8e5a5855a85f70cec1f742d78a66169463042c189aa172c33442bf839e2e7215ac44b056a126424f89d8857b12641c642b588960ad44fe42bb887e332215ac44b09262772159c5cb0b92272213ac9f509e2281a136c18318f109ae1348b35024e2962134c12102362902133c68b0a0909963d982c684c717242c5852b0be61d3c2a4426185262e8a12fc3511b2909662ee855c84a717843f4424f88aa2d4a0fdc12b190d078e0f181fa847308143f4420d855e11d467641fb891a12644ec41f98c22183c1b782a5067235e20d8c1b1127907be2ec8da5048e17843b441e38c1e32520d8c47f126906b600589de8323176410a85c282fb2f9c5ce4135879e2fd2099c1cf0549047e04980db19c1042e6d784d3099e27aa07bc495133e27aa073c6550ca60fec20180db0125033e2ef8d06813b10340c0868080bf01345c6405b8caa05ba02cc0d117e5012601f8d2c803717b421485c28033175c367401180220064565825304be04cc56740198022012456982550139004602c801100be2b5c00d80a9014e028402d80e70e462b6c57080191596098c56f856d1979016600880591596047c12c40598036047c51780591592372400cc05f15ae047c517840d081e2b74570857b0031017e09a8ac30036047c205819080b306cc00d80a7023e28bc0f18059159e07f456f87a90ade07ec56b40598036029c02d80e70e462b6c570840b0af62b5a008c01100b22b2c024c2b5026a2b0c00d811f145e340456481f700910166008811f0581004609a8ac30036047c51780490022047c51781f703e2016456481b31595016600d80a7023e28bc0f881e115950046569805f159604d4561801b023e28bc0088049959e038c0244011802201bc56681351586006c08f8a2f01ee047c51781fd15be07bc0e14011826a2b0c0be801b017e029c08f8a2f008a1a1436f8059019e00445678ad503fa07dc56f8ac90f52302c56b855f0215016609a8ac300b2006a0c8ca2f01ef1f740244011823e28bc00d80a3014200440678acf15a20acc15e82fb03660b2a067c01b023e03dc517405f826a2b0c00d811f145e047456380e31081006e04e801b1596047c0d6401b813a006c13a8ae116e6027408f8a2f1b7e017c1c28ad680bf047c51780cf003609d4570809d03ee2b2402f8ad0819f006c13a8ae104da2b34037827315a6093c05d80ad00a202742b981df03622b640c88ad50646033a0d8cae1159a01bc19380cf8abe1064067811f145e0114008805b03ee2b24568806315aa0e3c1b986df021e1a140be8ac280c70a7c165401b80a20274067811f145e011402d81b115b6344456c807100362b5c208832703fa07dc0318ac915a22b846058d0f157e0aec12b855f15a62b0c0be86850dbe0e5c1b9401b83622b6c028805b083e02f400d822915be15d41d483f68363027408f8a2f1b7e02740d881ef8ade2e620d8c09d023e196a04ec09d159d06461d7839c813b047c04e41798076332a0bbc265047105ce1d68177001e33fa08fc1f9158e047c09ac01115f9042e205838b0e69006602d842b026a099c0858018826b10ac56783870042348c5cc410b954e03de0718ac715a20aec1ba405f80be2a9415d880a819314d42ae406380c6038451780c9159e2b7c21187ed014e15bc2f6406381922b3c56f842300b603dc56581f100c628ba07bc2750ade0062076c3290749032656f81ef013b28bc0c88ad080cf1764126405995b61f74070805880bf1a7c565401180222b0c5d8880b145d01665178049823a2b1a008c06700222b8413a8acb0016029c1358acf03e2371a008c01100ce03cc562806d01ee03d402f809d159e09941338acd159603b402c8173145e07d456f80490ace2b5a024cacb009210646a780c9088d01660768067013a2b3c1338acb009203cc5628265159a0044036805f026a353c0b98059145d03b60798ac500ce0274567826915a6099456682d704ce2b2c0d8805f1a2a083204ec69f15960274517801d01ea03dc0fe8adf15a20aec0f285730ad1027603380a717c9004603380bb01e62b14008801702e205e45638ad303f22c141398a45145d019e0858ad3013a2b2c15f8017013a2b2c033826315be03dc07a85650bd9019e0858ad3013a2b2c02480f3158a01b402f840701da019c56b826115c210bc2148add15b205ec2538327078a1a22033c09d159603b420380a902162b4c02480f3158a01b402f842b084a10b456e8ad915c205ec25386890dd62bcc03382c1882e28ba076c10b15a6027456580ed057f2b84130c69f182a2b3a085c09d159601240798ac500da017c0bc810b01da0984203842d085e10a43448ad715ba2b643758d8884c3042c04e8acb01ee03d400b82610aca2b7c131c05b03e607d45678767145d09862f6810a84b32b3c0d6c1f1145d03b6008801700b6))) (q (ReplayFast.packedGroup 6 0x290240ac00510291056002841484ef001413b442d800a10b214cc00505310b8e00282e2875300141d4439d800a0e721e2c00507890e9600283a487df00141f74a39800a3442024c00500910b2e00282ca80c70014031482b800a20aa108c005042114de0028536946700146a34489800a1222518c00516ed231e0028a98909b001453b4847800a2a7a40fc0051719205e0028c50901b001468d4441800a1102403c005183d19060028640900700146b147fd800a35ea3f9c005197502f600280bc8fdf00146534023800a008a3e6c005193d1f2e20d802a8f83134c2688886804b009425e47b18bbe2f823d2c4e915611e8e10285be8f23177c048824a81eb03d4682477f842a300c0c8409b813613b401e80c88eeb026c01e8b9c8ee710bc282467d8bae0f3c09a85c10a7619f215ccb4f106a184c15c453d800a05f422b813f118e309429e42b989b60f3c09a82b9097915460028415153a008a28ac6190837001420d44178f461452129c20504a507de2eb8cea82cf31a40b740b385c2052a051cc75021d014620b8a32809b0b441534005800a0b4456a40138cca190c30882a2800f199c6894005800a1fbc002800709321f32003c1670cce137c32c85d90baa02cc0518289000a014402680070026075c2d983a0802b13ac2b5400583ee0054243800483ef07dc40f44ab87b212aa27fcac90549126e152861706dd11de152861708d511ce1788838875f0c5c563424599461b920fbc01502cf127c00240b583b6164c24d40b18bb216fa04ac30d0cb1014e56982a4802b291c00a87b10f81013e14085a2802b013c00a8803103d0056029804f002a199c05a80b109be196429385c7012a0e54283409588620ce41d7835700a2013440f88170c4e16742d181f70ed5014e02780150146014c02681a50a2e13fc1de83b90b120ce42a8881f102e189c31e8cb115ad013e33380b301461234240880d09be196402785d90511013e2468481101a041c0278127100e07c423b404f8cce137c32c85c700a2013c0268a5514ae076c0f5828103e6213452987a514ce169412285df108e290c57f86ab147228c43fe83390eea059c3bf40158cce014c027804d012a207c0838acf15a20054532847314bd00560938a43100e0ebc00a40958ad6123433380950a3a200a04acc710e7616743b986270c36028c0038431087e1fcc04a85cb09aa168c41e827b05021f2c420879095af04142ec879095ab013c026826a95a7185c5264ad18a3a2b3e240880c959b049c0908b329597128c1c04ac98c2e11ba563c5d90cb12b162d683a0945f28bc5d9477589aa131c3ba4ac38122177c126447780a6013c599847716c11ec624687b0957f0a3c6484803893212344014abd8ff20dba55cc6330c852ade6d08a908a3b137c28e4993872e184c5a7458b8a56162c2a441a38346336a463c13f118e2d8c4c98a60918f185c20a821d05d51e4e22b814c8b070bb417788648afb185430886170b061e4c2be40c58082031242ac2ed05de2152433c8c705e2219a553c3531b6118fe2d483570c7e194c32a8b689527139c2384a738c1a183c55e4559960e233a29cc53903661562538c8b309e622b2531c4d709be11822cfc5990b3d29660968c828df335d428f44098c3a187c4f7408388120f6c21c86f90105291631d82b49487137c2384a41993e11ba517c47508ee322a20ac45f08ba008a115c22b082a2bac1f08bb893eb14d44d6c7270a65267e0c8842900551dde13d877693270f4c60f498f83362212133c0a904cd24f62ec8543042616fa420c2151b0920e630d8d38903b117c07e481580ee2bb2030c06d00c1202e26a84d111111fb64c784d511191f7625d86570b7d1ede5e284d309a222723d4c2f111ad0f462408499128109de05783d1097a12fc13b86130b891e8e61184871359145661189a3093a27f2200c47308ea2eba1fdc4010a2a0fea3ccc79913aa174c48b47998ba2173c4784785879e0062304c61d0b9220f216dc6c30e060b6c3048ca88ef710cc2fc47698012363a3b3c6230b2a18f22c2c5a50b091d3e21483808e6b290c0908b368e5308146d247278bd61b3a392c8151ad11c8e2f1837489ef2d4427b8b948533185414c8c62820313ac080866e81f303e409746eb85ee34ba372c2f719d91b8e1e587288d67172461541f783ee2a4a34fc4d7177d1a560f88bee864b0f64192456b8cce15aa346c23b19dd1a1e23986e28a9b136458b418b8baa2f520a7c18b029d0fa626783e8892f173c2a64495892a125a342c50918fd0f1e26d83c6885b16f42e1842d15d109ce06b857082c7035c0b141e784e6079a33fc6bd055919ae35386c11ad10b8e2ef82e3171e307a2c6c1070b19196e2d3864484cf029428241898312099a2c6c2f705161eda1bac5cb06e915ee14586308af313240968c668aef20e431e457589c633922b9c5e31ac915be30d8b0c8ad7138c6d645698a5631da2b3c2f10b9a19a22b0c45717ce1d2a2adc5cd0b1914fe178807d09aa1acc11b438585020e1229ec4dd027e277a299c5c30b7a12d613885ec89431dec2f944958942123424c89928897175c65c4447899e2162064c5d5019110ae17b88de884b1cbc3888c76867f00c419f867f0101088e2948601044616fa20fc1350c26309208fc535026a176c064876d007a08ec08f441d8ade) (q (ReplayFast.packedGroup 6 0xbbc4294967893212344b34ac194b211a255ecaf70937126c49782a491f3243c26588f8952b2dc440b4a6f98f6279a532c2f70af529661ac8a578f9a2932190cd6f064127e64fc888105e223724fcc2ed05de21824cbc49f13f1249e24689b486df0d4422c432f89360dbc0ea89968417139c23b8a430cce0694355832f0cb22dbc1054663847e198a2bcc45509e615e216bc1d505ad238e49384d511c506c624f81b093f727ec26584d3117927ee4f484cf114d25362618896901725346de880a93b724c426a8870935f0bbc3d046258c4a189c49f47c1935e165c3e049af8b2e26ba4e7c35908e11e4e5bd87928287050c4e784bd0c2e306a4e7c143097d1dde4d787c084eb09d427789fa83f307e43bb89cc937b230417889148f831f04452494d9b7a229a49cc94d092224e24ddcabd054624be1ac8347102d24ae495892f09a224d2495c4cd099624aa4d8c8170545269e4d384cf09aa24ba470c8e1126a133c43549af89a6134444c49ab8932228a4d4c48d12e1269e43484cd10dd26964d2892b09aa21aa4d2c4d309a221a20d4cc3b0352279a4d1c8c109aa274a443c887048d0786608837f017607824d0c0d7049126662f08d98932f07343e6499586c60d3c011499189ce359c23b846b08b61fca4c6c5df1639148e6ba852293171354264892c924f22d4263889891c713244e4432f8aea0cbc35548e189a62f3a342c68517c61314483488f807a05ba446c5cd0b9623ba3fbc7f7139e13444f443238b120c8a445cd57063d168605380bb0891155e2d0863b136108a611485890c8214dc2ab488992ce12144b44887978e0922420c3c70a092076246849913b5202e268889a8fef132c26689bc8fd7008400781d68f8313544dd4793980a28123bbc4d113cd1d4e0cf84dd027205a215ec5950579030609980c08bd70d54047834085cf1ecc54242b7851a0adc151408589b62a5425c80850829099614a826505cd16ae3f78a570179167e14a82fd16862f2229fc5d30a7d11be26b85270a4213f43f743ef89922962182c4d3098a22d214ec13d103907e626684cb137507c620a83ee83df0c1405e41a99876134c45d41638b3e12943f5862102c606a45ce8ad51b2906f617a82228353058c2eb8cab1329058e61181631b0206f42b784c1094a06a40f781f108ae05f45ce8c8f08dd07c64c68887111507be3e0880b131506f620b87eb0c422b5c3f581631a6a1cec0d4864f11c2268c44441a99b0200520b1c7eb03f234d439c8ca30e8219c439d8715094a176410a8777111a058c04481ef0b56223c4d581bd051e2a4458e8a3d03520c340cd8c0c83df085404485d90fa636e42f085e90bd61d4c4278847079a09ec17282e305d106f64d584911331058e25282150fd617240fc8d350e8219c40de87d31b7207bc0b185e10caa213c6b28b1904f60bd4275884105ca0ba45e3803d05360a740528551029106f625287eb1a6a1cec38a8739194607e43bb888d0fee111410a85c90c4216ac4c889ab051e2a44099843316c628f417f8cff0d7e168c6428ac1177a1e4c0f881bd02322d72446c667195a176452484df0fed058e10a85c90fa607bc2f0884f1aca09ec17a884105d20c7c01e81628eef1d04338873b0e2a178c5378777109d1fde10a85d9134e2a4417a8b130446266417d899083f31fac69a873b03f2186c2e486ad184613046c641f998461fdc25287eb1a6a193439d87150cce07e453247f788fa193400ac62109c60694333801515b209ec2d184310a4d005617a80148fd7167c3f547ed908e12223f5cd350e761abc25287eb0fee3604471856f0982249c44687ed0992133c4d281f71351249e14782a50e0e071c140855b046e081403d8c4e8fd712941478d350fd6193c49389970fee238c178888d0a7a269412789a0924f193c69a8927094a26bc47182f1111a2b6c2758ad295b70a3c39c8ca319da0bd455f8c8d13492b4e24889a90cce1aac3b88b9d0896365a4d7c4a51a6a1fde3fb89af134f08544d387d28fef1ce465187f71625269e2f08d3b15211f2e14782bf16c604ec3e542db85de0bdc6bb84ef025a0b6c3ad49a385e22f7a4cec2ed17bd25661e985bc92af041c14582f712ae18c242ac2f719461b0442a8cec92af1aec33786c310ab13ac42a8d68894b1254252895912520a2c17b895715fe269a4abc9a3124b041c279866e90ab04ac3ed44a58b3e24944ab8855092a0bdc5698aff0b9212923d0c12d09921e82252c28b0c4e34d433a856f0e761ce43618ca30d7235a410684a513392b5e26f847115aa014a42acad7124a255c42a82ef111a165c5838a6d111e178456d4add89be363256dcda50bb21b3c2d981bb1a892b663338d3095af12544928ad30c4e139c23b8a9315ab071c53b4ad3891a26820fbc66703ed2b462e4856e911312644444acf8a761df200ac0150ce92b262eb866719712a7e2f485eb01792a766448aaa953301043e64957891a255a492c929091a249253bc3390ed528de32b824c931b132426a898c910f131c443445988de13fc22d8459039e072c0114a35830a044a028c051146e0f641f08a3482cf059c0b64a65851e29945ce40c183961f3202ecb25004e030402e4a6595ee139c6da81cf039631cc0024a5f82920e2c5ce4a57834e149a529c0d9013129062f08c768967163c2594005800a) (ReplayFast.packedGroup 6 0x239e26684cb11cd198e01e866293570e2c3a84843908620e24bfc49f1355219e24f897e8e87189c145874290a7219c176885292f7076c4bd4adb95b622e4263889c95b7135426489ca95a716946cd49a9893e26a24b8c97105de22b255cc613073a1572559c1c90b052a66240894083cb07945528d9c94c7127c5314a7b8fde149a53ac9370c1221aa4d8c1331361298e24688ac949f241403e89c4892b17540f284950a71271e24f848d120126564ce887e8aef0a042bb496b8b9a172c478403f82ce00fc6324959820e27da1bcc379004524e647e89bf00fa22a2402cc93142504664028b4714ea04645c44379882a0de21c9c41b0726008a18dc31b00ee106c4ac80228c0318042c148ed885e14ca472c3f311221ab2444c88908fe12444b848438c46189c49c403f807e1b42405c49912d51f7e2688968883f0814095841e8ed3178c40542c989d617844c9423386762d9417d422b89aa01f411941e18ed6265a028c1e100a20464115411d823a0b2227bc54309ed1d3642a873889ef106c27b807706351b460b38097014a33da33fc13f09ba11741e984be8b6b15041c9c393097513de20d85b90b6a02b427b46438c5a197c33f875c86f30f4c19b433186620de4299463395da279426488a88c1f175c5fa85530b7917b62e585c913a916ce05380928b5f133c4e345838c3a2e7a1dec21f00350df605e87ef06fa0ef22bec499124d13de2a0831b19ba17b225dc3cd17e9120e24184ba894b27c42498a14888b229c17888fa883304dc1d244178caa0c640b543f38b9a172c2e488ec874b0c04542439f891a127c4e043878bae006a1b2c2a7039e26c21b1c583083222121a7c8c3141a261c4d7895286972e8c0e886151aa505de0bb8a90823b13dc091811d1675078653d884316d9058e1d28ada818b03141b287690e9a11dc54c846a818b139c2748364809b013458680c4821b27e42b740c5818a0b4416681e1003a0a44088810d06960d3c0e681cb036606d4252816311ca2a443c38281061220143ce434b818a0b440f085b3039a0d2a1afc2f10add043602680c503c20084168834f039a06e40d985b306be1d34272846b0c1e3044086839f07e632ac1c3435f818a0b44026847109be0e1a1a7c0c503c20d2e010800d162d078602680c502a60d3c0f0835f00821f34168834a86bf0134062815305a20b343a88995082d078602680c5069e054c16881e100821f341a5ca4d070d078602680c5069e0d8c0a98751167e0784086839f0696008c526835f08890d2e02680c5069e0d8c0f0810d073e2cfc1a58a4d0889078602680c5069e0d8c16685af001e0a94308861503c215f22d7c04d018a054c3a8834f06c60b34011832916550d8e16883630b65105e5ce84a486ef072429f434f818a054c168804d069e002c007846d08e2298c1c342c9949e0b24533434f8f9a11b20c3cbc905fa1ecc16140c5854e0134523818700820ddc000834f01890dde026841706ee17642d74417830e155420b45af846a0e1a24ac1bb083a1fa20c3c1870099105e2d9848b0b5d00063a38000870f0e1c20b434f869e26c2245c66515710e1e611848a830f1fe4236404d809a18cc1c3404d892a061c026401b803616fa0c3c1870c670b4424a42e79a4a0b9a0c3c707030d154e138821e830f061c1838494863716fc2e0807908350c1e1688376830f12543ef8ab305a2199418d818719e2190c30786110c1a18cc575830719861b4413785530b7d2ace18980e3161e0c6455985b3157216ba559c1d115661fa23efc49505a22b4c16887de85570b446d982aa96670bbc2bc4ad399e62b4a014c029004e0042210c4210a41054e166874702a52cae2be82a4964b0a044864363869e0d8c2aa8b16893b28042798a0c8917127424589fc962f0b344068b9d02a50e1e1c382a6961b0e1c6a08b05854a185c2364afd93fa066c4584af3820e253a576c4d3098a22e2575c0bb1a3d1126072844880270b440094ae9820e2e6a212c42506e91c36386863c95c3133426384d51165216642c84d511cd25764ae84d5098e21724aec857099223a2452c8a509aa131c43e48a592ba132443b488192c213544404305860a278426488a4912f132426388969317262c43484c710d9233e46584cb119d2b7e43784c912851bee2758bd68a931c5437d85490c0a119a0e9c1d10bbe0a940e986151aa9074e0e88af5054a203430a81d294df29bc63d84c514092b6e6b384ff06c62032475c4d111d51ee6266895a8543074457a87b905420d241ad881695af072c40643a987522bd40e88a331746359c1b1881695ab12dc0c78d0a84c3290c52c81cb00a5096657a81d104c22e8c30a82910c82096254ac1d106ae28ca539cd0103762a42089c1130d7e335a4a6c94d112928ce3a883c504b2185409947cb8c2e2a520b1c63b02c514f63a387ca88172bdc29e40d181a2102a286c0d10a190cbe57b832e93772bdc4dd45758cce15d24c8caf7132102ce0c680b28b1717242c5447789ce11da43cc5a914e51b8e26d86e28813186c204420d8c5608323b2c8471465100e317840280bf00ec02f47498b321d9202cc17500b1102e20587488a1b05d428643e98ba60fa21d4caf507510f1657a83c4842330b41084489985a1222426c84d054d1ea643c82ef0f5121e643c82ed10b12b4e6bf811090a7))))) (q (q (q (ReplayFast.packedGroup 6 0x20dc17888da87732b844ca8aec856f00540e385cf1a6a1cec38a854f0672013c19d83951a6a1cec30d88e507720bc45ba4121917a21cc45b85fd1105013e2cd804f002a186c09081cb039e172415b8a5715fe1d1c3d687f50ede26bc3e342b7809e00540e385c9024218846598d350a521cec333861b0bb219645ad84c100a60adc41e849912b50ade69a8739194621a444a887705ee33b427988928243005409081c707e634d439d87150a9e0ce452141218afa013e2cd8015038e173c15b86270c7a1cec38a854f0672290c00a81c70b9e0adc313863d0e761c542a7804f02420cec0ac852907be17645ad842d00a70a3c10a8b6300a628f400f8148885b0ee4177896687bf0ee417888f28773123444f404f8672189c33384c107be19642ec8a43009e0b8a15bc5cf002a071c216812108ce2b740e785d90b9e071c3108d3502b21cec39c87151946153c19d83b9042a06f415b4467838e18843b583390676290c46582f110d510b600a81c7134a262c1ca862114ed0fc619d8466877717842de42998bc60a621dcc64f14ea246a1dbc86f05de247a1bbc28106ed0bce21884eb0a390b8e42c84d109a6215a15bc1d1156d0a662c78568852f137c290428795c225320d8c5d5036109de261889684e7150425d424b90f218fa123ca5f02950216050808483db0adc1fc407980f215420d8c0bb13e9067e0548276832f0a5c14c40f980ea0b8a05cc2810a7d014e0c8899f07010056029859b0029012660d8504802b014c69a87410ce202e42f08197002a17640298273163e013455e8151017217846b282f5163213ac0248d350e8219c441886210442019c54382471ae2022c0dd8213049617242f980f9153e067c18f86550aa226e441c81ed14da06c20f6c2f303da1a6c28642738172178402480151a6a1d043388831032e2e742f08b1909d635942ec8d350e761ce412385bb0b9229142a689a914da269c2b7860905aa21bc301886c8173012405c804d157a2912125c01f101902e600a85d901722d2c2df40b9802a012449e8831173a176469a873b0d8601341028a450ea2092c05c8d350e7626a43048a628173193c05c89a68497136418d835909fd03e61ad863b09d9012600a8d350e8219c402485e11aca0bd407c819784f6213a07cccc50bb22924333804d00ce2a1c123831f0cee16ec2dc81a1034e1464139842d0771012600a85d916b63314026883106b618ec49e83bb0d06012400a85d9127a18ec1ad83bb149233145ce824b00ee20c43418287050a2d6c026835b0c760a9415386110c2a0a4c07c8313061216f428d85870b5a0edc28887ef0222065a1ddc93d198a17645ad804d1062019c12381bb00930a9433b86110c2a0a4c2de851b00920fc42c385ad077513b60e18ac48937176410a802b147a2a7c00d40538b3a20c41ad8053093620144e6449b80a601342768abd093513b61ad805316a9126e5ce8d350e72328c1ad85cb093620dc43888bb0dd622ba24dc35b10cd014e00a8053198a0d6c4988d350e761b0c00a8899173a25841778a6d160e0b642f0872913a5014e0298015198a0d6c2e58b9d101620dc24688ae8243180441c40159062005204cc4ed14d6104c04c83950a4500562ce804d002a000424d8120900b121c4e14015802a201424c89271a6a1cec38a8b75020a17440e486af12b2193c1f28281046d256669a873b16ea17443a08671133a1dec5ce8968900b00541ad8b548ef70a043bd40158002201400a812091bb0cec2a748c9843a2baa452c8d1160e2372402c35b07e501e603a807909791fb617b8674824318ec5ce81208a4f35d44d94083818e020a210c4210a4d1f762f087b4858717fc5e481c305851f060d284e302d10b0e59e82c28a47199c26f85228327064c3ed47a1899a30023a1c30d118d17f617b8d768b2f17342e588c88a93169462a40b985b22292012c3cf072e136c0c88533085e02e401243fb879e0e5c2998cd308460fea12cc259009912762f08af886b711b4519846d15ea0d6a10bc2170fd911b6064883100020d6e026835b069f0d2440641218242152423682a50b2e185430b836308121e643db86510d9206fc64c834f093a2a6417b82d91a5634743ab8205025613ac2f087dc8b2f25bc240897488db152409082a50522185c0268ac10f320d8c236861d100911b65f886a708da0d3c42a8941090e253a236c975090e260a090c54908da20742cd8d350e8219c439d86af0e2a0fcc0908b2712ce0724082828105da11942fc823707c2249a2bccb07119111b6152804d0c2e24bc2364549854a0a4c148804d0c82032224ec9dd14ca24ea090c621093a26943bb87c118e21d043518b2712ce0a040e482f70e860484101449d87e620643d489f90b2e2f4c39d8549067615f21a7cadb069e230c45c88751162227430e82f717010d3e64c834f0c3a1a9c35c849d128215e44a4449d85160bdc3d08959055d0d3e1a78953141a12742fe82f7025a1c9259ac51b0b01087e3f48af9043e02ec3cb4b2b8b9a172c46a49df916225d416d89408da302946374561854a26442b041678716277c0b3803d0da11fc64e387f0957735c455d82488db700ec66686da962f0a041184b0d8b9a15da576c85f090a216a575c28f05d628f452f49df880e277a0d6c4dd027a06b256bcaf708b20d641a38ad70045) (q (ReplayFast.packedGroup 6 0x98c4aa8727078e24ec247892907f633d422043c789da013219fc2b903ee21d41e7852511a60cfc09082f912450cfe15c81f7159221d215cc3cf007a01320fbc95303ee253c0a883fb05720f1c19c858b12aa14ec19f42b98b921874200870f0dda1a4c2b382ef11a60ae449143c7984a2d3c0c784eb079e175c3e283c7023e33843b689530862036c05e87270d6625521fdc457127611ec4a0402589b6175c01283fa8803133c254894e845f1734178822f073f0e7c65741b195a60132017c02f036229e21feca2508262872117c2f1058d00f61a980c90a6a2d242ed8533005e2be4054843b045e0d0401e8a8e865f0d5c19743e58c3a174c38a86af0d5a04141f2823685f3013417685cd07be0ff417c89530b320e1463589550e5a14ec3578135040a156a17cc7c50bb62d241a98ab905f10ff60e381c912a62d2c2ed8b1a87bf17842f1878512a9022639d87390e06328c04443c9955e0f2408d812514a10f265578d8714750ee62008a2e876f1cd4093811b14b50e0e08d812714cd046608c811d0f7e1e740fe81f3022e29521bcc7cd08d506060c083788387070c69482e4861f0c3c1c143a38b52206a1c1c9a1110d0be629a82f886f71754660436f8a6a006a1b6c5e106d714d41cb42c58b9a164c2f182c4858f1734162cb4118d50b0e16186370b3d0a1e14388f709a6217a05bc38b058a33f460582c7016e043a1aac5290ef90cc62eb8331067d02361aa808d0ed9093e2da85d7079e0034046860f0eda1e3c309824f07062d3a19bc5d703020f3419b4331984a04f427b41938f66064c198435191ce23ac47b433189b20cc219fcb4f072e04d46128267031e205213bcae104ed0cc622b848285f3175c5a783cf02710a1e265844684ef0a1c13b85ae85ab1db4346813480ef0d140dc407380ee01cc124429988360e5a127c3a306d5089e274808d0809078633f85b4827323b42de41218272184c09041b98bae13a46b98525079a0d92015c019005633140f0409789ba0ff403c402b8c76093c00a80190a8a078404b80010fd6138c0d2888f102e2974175813f0832075c0dc820b0716013401582ff0fde11843b8874b1752141c31c85e90b89025e27181a5111e199c35580970cc6089a0f0c5450032093c00a81c7148a2a4c310833903c109d62748af706dd093e254804d04be291204ac095005508be2eb83c908462a02113cd03183906061bd833082871f3428a4139879e2982090c4e9079e0e5c41a81430ee5034e2eb83cf072e034c54f853281a713a41e781390979023e4cd8846805700ac463404f8ba22aca015c21d091100662cd849f0032193469a873b0e2a119c00c802b05de013c32684a9009a093c04783890c9e175c69a87410e321cec38183d702420db40428977076e1f543e880d30bc21b3c1df8b8b12e1034e69a87410ce2359458c85f318320be40c084f501a632fa090c4a9044e02141db8299130102161478084805700643268d350e761c542338275009e006432684a9009a093c04785d71a6a1ce465187410e321cec381802b045e0db4090422f8c42366427780890bc2198422a86cf0fa60efc58182d510f5048669a8739194621b4117887d0dd622aa015c33f1b32178401585e302410cfe4368299116d09d602780190c9a12a4026824f011e34d43a0871910de1de414c88bd0a7608bc43f82f714e219d2047cd350e761c5426d8b7f05721b8c047881704ea14a42274275826a10b41098414811f023c1aa876c849f013402784a90032193c69a8001077209d417882ef093e12a448388db051e093c48042758712193402785d71a6a1ce4651873b0e061c541ef82750a760cfc044860508aa152c0e4885a867f14ec69a87410ce21cec35787150c420f5c42e8043020a0a040e485e10bf232cc3be84370a5a08141188491067d09d6326873919461cec38187150e7a013c13a835108cf14a430a844f9a7a152a1a8cd990bc21f9c2eb863b01120d4422787cb19f10f7e3278d3510be0bb443f828f07bd0ee6026804f0952006431d84ed07720bc42548a88877312a402684ed095225fa1a8cd990bc202242de8453077e1ea4147870484eb217455588b6845f085413985d7010a00ac40385e1011e2f0460c40899b321f743234085842a2aa44cf8089108d006602785d71a6a1d0438c873b0d5e119c0268ad10982006445083511ae6021414c822f16720bdc1dc86750a7609d2117c8a109821164325854509862bac0e48281045d021656f84cf09750066260864b009e175c69a87410ce21c641e78b7f09da238414c89fb0a76006409a83b90bc2346458c85f302860874275808489db0f3c2eb845706a21534612818f10810ae610a8a970cfa0ae2261c4ed0986132442f44ed920e133c42e44bb898621b2042c431010a2a7a233c4a9009d10b61cb8b4f0bc234321dccd350e761b0c53682d9073f1784102877c856f014c17583d3028a008a0acc2b711aa0bc443b404f8a8a013c0ac839e856f0bb4177885682b3166c15b804f002a071c2e78d350e72328c3108159037a298c41b89a8837b17641478aa9042a06f215bc5cf009e34d43a08671056e2b842b783b9051e10b423382f1138d119e3bd8aec885b18ec1ef82f10fe10f7e459824f11590ee62e78d350e8219c431d83b90ef61fc21dcc5cf15c215bc69a873b0772) (ReplayFast.packedGroup 6 0xf3c09e808d08360eec08f41e18982034c0dc8b7f1ab2013407b82d300ce088407381e100f62d24153838b011a0c6a0f0c4c116fe3564033822101ce0e1414381e1109906e607b84c117c20b542ea82d1009a196c3fb80e701a6019c11081ad0ea6043c32481f919e214ac555892b03ca1c4c145862f03b6182c0dc81e709a211444e041e783722ba44ec41b98996133457489b48217166414081c9153903de06980e701ee1e943aa81a881ef039c6ac812104e50236046824e81a7019c11084c101a620c40858be101ee00ac2368a6e8217175c4dc40d39372175c26080d317c2167407b40d3838e26e403380e70c96193c0698a6f021603dc69a86210e761abc2bb819384a6156a085c66507e9034e26080cf17c203da067ca470055019e07382c905b6042c0e981e700ce03dc53782cd180e071c310876b067206e2033c0e703ce0b2408580910bbe13041e7813d0eda033c5bf806708461f240c981350a66034c109804103e1079e164810b01ce13040f383cf019e2dfc033842301221db409e85df0f92064c09a821301a6010411183450099034e2ef83cf135a033c0488ac3163e105c3fe80d28327185430685430b720b2c3c8406781221db409e83cf0bbe0e5c49e85c10c261854306820f184a064c165806683cf0b2408581d305b603dc0158a6e82170b6c16480e70d0a079c090810b148e233c01588f906d6178408f431b872606d41c742fd85a2122a16dc2c905ab1e9407342c986a213041fb8d59148e00ac12c81f8853b34d46ac428793de132c509427392de132c4c14223882a348401142118b3a19d20f3c8fd0996244a09ec13d08be30920d4c1a90fbe257a0d4c4cb0f71042e46b84cb11b5039e0f380e70352006408584c11562224208fc62d0c9e0bdc32f875b0d860b6420f8d2a81cf22442ed84c101ce2f8408540e7912222841b684c103ce238413982f71a32088c4508b7f104a13ac5db80e7001e1fcc1ad40e7823e1304450889103ce238413982f71a32176c111882509d62edc32c8b7f0a6e157412c87f30796039a08fc8a11122079c470827305ee346417a862d069a0d8410883c7050d01e65db811f0a6a04d410e836100f109ce0f388e10c5a2244450822319da0b2432f422383ce23841d2875c83cf09cc0f382230351079e448827313f6192c0f3810b0b3a188c31e87410ce2304c21888a117960d9a139c1e70216167444888a10c9609cc0d48831038e18843b58cb3067214a416a427383ce22445a4847c8447224445085350049079e40d81e70352088c2d3804c8447224426082230f620a1a111c38513f5079e26088910bb62f820c9c4e9019e1ff425c41199a86221a084c4e708b103e6554821502121dfc13982e9085232f407c40c98bb20854084877f0852334c65e88868133176455482150c2a006a03dc0990bb2064c52381e7019201ec4c480990b5a1c1c1848119049a35c41d0411986160c2452381e700f62624147809916c608544098abb0231064e03d8989051e2aa404c40c980f626241478ba3013101ee04c825900f6283c523895505160bdc4928a0280f7026450b861d148e255403d89f115ba28542e48193118a0bbc0644193813201ec4f88add09b2013456b819305260a7203dc0990bb2285c523895510a2118c5ad8a150c5a0bdc2658d910446231416d81c7039e01ec0e58415066101ee2e485d913ae29a421984a10bc224f41f6831b00f62eaa16dc2fd0131088e2e484cb05ee18b430e82ef1b26369c34982db1a3a1d6c2f0870f0d9213ac16c8993040a275c11182fa85b71d8c328865f0cc213442f084eb1326275a064c4cf05b61a9c42a8a0e8133026450a80c913ae10cc48c842b118a01f41f484cf009a0a040cd822f142e0d5c19183fd1aae294c6b08a1a86470a042e682f1017230040e38322845f18741bb40c9813210ac4628a15099e24640648a170c3a104a064c3e906ba176c2728919013210ac4628a15099e214429a811f031603245078589038e13bc32c85b1050208bc01e83b1079a28ac3e5831505450fa621588c501322854267891905e2291c4aa89f10c3e013431685cd0d261bbc33883e913ae104c1a985db118a133c30f86cb0e1214d408f842d141d104e14085cd05e2285c6c881c90b0614a411743e98502173421983e90ef617dc1df849d1b21026650189190856231452389550132262414582f70c621aec3618d27090204b420940998e0e246421588c5148e255417381070952275c03e848113e2137c04c8a491432175405c81c9142d10ae523842b0952069427186ab02d235ac35f83c8885b13bc37087dd18b510ae50a84871405104e5078aff13e10bf60268abd198a129214ac4b71751099625183b083872ca44eb41878bfe087414a82650386061a132c63705fa0b3413242c385fa0b3416144079aae2c820c3c2cd030d10163f48af90a36367a200c4e3034a2b6435a816a87c7193c1f143fb8b9a31aa1efc5d119010f1e2ce8b0c874b1cf4638433f85ee07f64448b2e83eb10ac46941f3956a07cc0fe81f5186d07ce54d81f3151900fe2738aff192a2a4c22d803e85f301041ab8a5c828305041d242b9880e2972131c93b0996253a0fbc2b903ee21d456482b903ee21d4090892304c60be4469426387be253c19f8339057207dc43a8953079e175c3e280cf0862))) (q (ReplayFast.packedGroup 6 0x109208fc5cb0ef503e6268823281ef14ec27b40f388661e82077cce3129d032607c80c881db0d2428040eb86ba139400240e781760e02072c99b0cae068a022c0451352260a05bc2f1016d038e0ed82811a95011617e898105a233c448f81e50089038635c871281bf178c2c88c1881bb293c45840d792ea041c49140d595e627f204fc09f11a503462cc854e81870d5c06140c78aa6087a061c5a5031502fe51a83f9063d02de26a85d30cd102ce180831e8143211c172409f8392254a04ec53b0f45020e0fb894880cb2a7c3e9406183d2336202cc7f91499012e2ed8cc10241011e2298088808b076c001403b8c461c342b1403181160922016c02d19e224d40188691005a0b4401a403185fa00b601689e7019e27aa016c02d04b223da016c0670b9a00b40c3896905da00c4016822100670b3c31a804d10620a3417e83a3016d00b649a8033005900d60f28002806724d401982ed12d218b417888a3009a1734015859d0aee279c2f085e30a6a0d6c4f48a7303c615fa019c033006a16744f540358b260bf44f440338b9a019c0198669009a24d430d861d13d6279c17e84950b521a445144033926a1cf4638802d93d60bf4168869103ca00b2018c81913d500b61688002804f194c62f832d0639000e0138031188e00d45ff80030a2e312467d8c41005a0ed41d58c4b18861a1c36e86d71ade2d5c0198c1680072d5c0188c4719f6310401a8bff0006046c2328b9b030a333c549804509d213740b28bd9007631142d08a38807700ec58883dd136e129c1d88c48808b00d45ff811b1736333c01d87b302d900c6018803b9ae2009a018c003006231040bc80268063000c0188389073601945454031804e2c4401d80090072305c5ab80471896151c61083e1006200d45ff804500961b64232834280970f84063803517fe19ec37b8759087205440ab850904da2f62023c00300ca0eb42818c42808b103c2068c4d1462312201dc003199500d60928b56805b0194001c003004f049c545400381c2311c0018c4301be30d42f785f1189a05cc625400381aa2c4406e8bff0006038462380bf005a310401383d707b631141958d8b052a128c5ec815502e200d409880eb01e21cdc5cd40358a1e1a3c34c819c804f038462380dd17fe0354588802701a100b606e8bff01aa2c440708c4707c2034437b86d9006a2d5a013c6f50cf200b2001c0e1188e312428580e1188e31240d4800318860114588803b17fe03740718a8b186a009c0238c45013a09f4041404781ba2a2c0718c35008e0384623840d035202fc02584390dea19e4094871e8097038c61a80dd151601ac02580e1188e103405f80a9014a0f5c1f085bb188230c43cb825100b234546a88d4f0f1605ec5cd8bd901e6043a02cc22504a20cac10481af0356305c415845f01de1a5201dc04700d6012c0708c47081a06a405f817500c201646a786f301ee345421c8a8b07ae0f6c1f080df188a310461a803b0be2312c1d9813c80c3011c0708c47081a06a407b8a8b01be30d412a8251187e30c403086f70dea1b7c37485bb188a0c9c1ed837108220f0423c8bd909462e6c170814e80c306a40708c47017e10e41ed85bb1889011e6268047186a037c0718122808f03842f78c46808b035c5ff80d501cd000e6248003008a31140308a8b01be011c61a4061808a31140238c3501c6047a023c25704a20394626404581c2311c20680450dea1ba433c8047186a03640718b1117fe0f6c016404781c2311c12a825704a230fc6268c31008e2c4404f8c4101da1a540308a8a813f030c3ac84a3094e05440598bd880c302a419483a706fd011e13d80d50f9e31340708c4701da0c9462040458352038462380bf08720f6c1ec8b111882036461a82570371000e0018b1101b230d40708c470bde17c46268c4b0ada334a001c0e1188e312420681a9017e01ac0018b9b008e05fc34086890de61b4c21c83d707b6311428d84a308ea13e2001c0e1188e312420680bf0152029c050800317fe03745cb8a8b186a011404f80610f662f620dcc5f1189a03b46254127824e2d5a04fc1a901c2311c05f86f3087217bc34a83e1189a03b4620409d9516009c0228c3500d60384623840d035202fc05383db010610e411082250de61ef46188061013a29e45ec82e1187d000e03580e1188e3124206819903721b5402c8003013e31141ed83c2813f011454580e1013e32941d6851f189619142ce883a837306a40708c47017e1bcc21c83e107b63104622809f074e039a0d4c0e1188e02a41c48399072231041ea8c42827b0cac2dd8369186215540d78c1682530894072c5bb1861038607080e502472a2c08fcbff01ef048c5ab40e782522a2a016c02d16ad023629c8c58810318742e486a680cf023407b80670c9e0204015892b03f2189c1e38c7106b6178439d81c70d5e08e42ad4081811a019c14080f70b3a18ec07381510c96193c1548187053a00540d4873b0e82071c35786a30ce2156c101823703fe0fec2fc825d040e033401383e3010219ec34e85e303b9034e1e7802e811b047c07380d300ce088409080f70982010c5bf85e1027a023414c411f81a60db407b804300cd03de07b81b91ab201340f082cd04c60bdc08f8b49016a01ea08fc1b903c20b3413184c101a62dfc6ac80f705a6019c11080e70bae) (q (ReplayFast.packedGroup 6 0xcec16c8061059a252206fc0190126283448681c90c3a22e429f84a91395024e04983a9009a037c04981d1003227942d482aa81bf024c00c834b0b5202ae24089f681270064019804d012620bc48688b9000a0a0431989e50c3e0b1403d8b4905ae272c29f81c7069e1522049c04d0b520c1a00cc04d01be175c0758019015618840198b450b921734484835b03aa073429a8b4906a60ef448580a7169a024c15d8d7c81d7033c06f814d0bb60d6c0e681d5003202ac0268a7f0a6a03ac5a4835300ce0ef42d982ba829b037c182810384be013206fc0190c4200cc00a81c701be25742ce8bd30e761d0435786710326078447140df81be00cc40c40df803200cc061c64b0c4233442e688e88033291c0618259015600cc00c894512f22c1c5058103029a0b6406f8819170a238a0a6c2f705161b1436486bd0ec608344f94103928a167453640df840a171c2f08da2818709645238019018502ae0f780ab0c42186c01988b517a61cf416089c90952030e502848513e502ae3a3862100660d6c12c81c717a6167439d87410d5e19c40c9885d06b6071c2ce862117a61cec35787410ce2064c39e81cd03aa096430d82c111d203ac0814033806602ac14780c305e2037c4848a97042a1c1c5b183090616361459e8d710791037e055870703ea037c05580c305862524178890d051e176454b821516c60bd4180830b01ea2e740a68599157602d408e807b03ef15943e941f5815607be161801881bf1d54055c0c305de037c4be8cf101560bf44bd891c81bf030c177803303c225e2061c033116a030c0f088b8818733c405582fd10da076c45b403380660964061885d05de2362061c2ed05e221f2019cba10066061c43680c303ee22e40fa81db0155030e0198ba110ba0134140818710da19341ad813d01be29cc2f081f515f22d242d28b3480672e8432682f1030e01344668033121a0d6c0e3805703ea030c081c8f508fe23fa02bc62d03b6037c1b9828300ae00ee3b387390d721d0433881db0b2a18b45a685e304fe304c206803b03de181c2988103056100ce31d82fd03ea0bc448680330156076c46641f783ee0bc417e890c83ef0bf445c41f592160bc445b41f18b2215ca0f7c52f007507a60dd8da283cf0d241e241c38276106a0c9c19307f506be31d85911969065e2c48aa70aad04d602682cd0269014e0298d088207014c081416380a6353a09ac5a50baa29fc0cb82a281ef368c03d403d879a00f2079cb49136d02be50280f3139102ae16882fd006901e611e8a5c80e32b8c0d28667009a1064221843d108e1d9418f406f894601bc0388261185d01c6251806f00e209841d8407180e204b45f48a23000a0b3418b830b131a2fb417b8953128224cc2e78b3280e304b45f482ef099205445e6819b059a01c457e894f08aa0bdc39240718cce0a5a037c075015602bc57b8b7d0e8e1f8c3c1882f05de04b426488230a0e13cc256870b0d9234ac3e282cd17d1001653f835702c607540e680050cae32843e6806f053e0b3431c85350c3101be1978a950e0e0d8c1ab8a43072a0ec46178a2d181207340ea87cd000a33cc339865712d6328415186930d4e01ec01a82930ce2328c0d780ef0452047c0e14065842a14ec032808f198d01b630f8744809f0bc4027406985020e7c163405380a601a45e9862100a501ae33f87f280d3291c39d806b00a600ac36180710f7601b403487d880db01b403782de80d31ce4651821500a6189c54b82f50cbe02d42f08da500d101c612c806b80a600ac035879f15ca0d6c39d870300da01c403c879509621e3407b8789163a199c581879a81ef01c4036873b0e0612c43c686e707fe08d43cd40798e72328c39d86e700f21e241ff8b5b0f3501e629a805306d6136c09a85e104e229e40258bd100f101ae39d86af0b9a03dc0e3806a81ef014c015873b0d861cf4036807106b61eec09e8d27002a17842f187d9095201a414788330f0a1c14413406b80d601bc58b408b8c3a1f92043c087011603dc2de85c30426205404b4053802607bc3c081e700a61e9c25487ff03d21754117884883d3014c3d381e709521ffc2e981ef0f021354178806d00e229245ad84df105a203c258861f196d014e0f781e70cce2b742ec880f03e21b1c0f487e1170a36ec3ff878109a601c40358053173a14a429a81c710920cec24b41e983de1e04036806f05de0b7414581e883e3079c333806d00e21c242588dbb1059023e4cf85d9042a023a0f7c1ef0f4e079c1bd88490ba201ac03781c90502166411886b1041612a4376880f11ba1ffa0f7ccc503cd07a652387c283cf004c41f84871041005e00b801f13620e2a0f2c3d711190786523801881eb1afc07a41dd860607ba0dcc5bf0e9e170a027c52b0b1e013a0d7c62903ea34720d5c9050056240a0d4ca35147e1482098c2fb0c0a04c20d1c2f7016903d617580f505d102ce6ab80b2833b0bd405a418585ee100a0bcc345066d05d619d8b5f026105ce19c8a9282332b3440440b18a6a02c41b78cd30231042657b810882e31874366416d89be29642384165805e0d6a0aac2f718a5053e263845509e61acc594875b0e2a1c0c255858a8143356c050413d8c4e0f1a046c41d011904c626883f08253139c56b4127898a315a092c4c518d9048e33385aa815b02b410b41218b26) (ReplayFast.packedGroup 6 0x1841f980090b3a0362004c03300c2031c3a380e5010e232400440e58066033c40e405194ba086c2db80390fde014206cc0cf0219031e01980a1819e265a04dc015011300cc067804d04be175c6558b5480c314ec6dc8061010a018410a853b032236e400a8a97051e073c0e5808f056d018601980cf009a018412f8b8516a9018601980cf148e176400a806116b61894044859d17a61ce435c81cb012f13ac2ec8b5b019e025c2788aad129615ec0224097819e25cc4e18dab106e22bc0e780968113033c0198a470112084404d82f7090a24fa04dc0cf090a25ca044ca470066033c2ce8aad0ce901860678033148e189400c85d90a76018404488e3013613cc2ce863d16321cec2f087030141026e067861b12e622bc6d589ae811300640308033019e33143c9848d12e616743f64061819e00cc52386250bb214ec30d8921126224fc2e58bd308aa2ccc0448871198a252a019c5d5009a00cc31d8ca1056900ce2ea804d01da140412c835b1692031c030853b037229fc05681cd026a00d401185a50cce0504019832101ce1f3a019c04d1692175429d80ed018e06e4280825906b6018410d8a7f015a0734011813502821fbc1bd809b0cce169417380e90066039406c40e984b2039e6ae85271005036606c86b5063d03960d3837c81b329fc6b68d33080a03a454f40c7809a1754650863b16b60ad2062c6390665010e17187690085030e3b884eb0cea0bd456c86630d5503065ed86aa815f0984026406b835a29fc03540ad83aa0d6a055c395003102863da8c9c813b1f6c00c409389ce15840b382a48013013412f816d0012075c00a408d8b9e237202bc4e704be273c40f80210a86015a036c067035e20e2003c007148e254a003c06d130e0a2c17b80071402249400c40079402291c4a9806d130e001c46182ef12ae12044f7406d80da024c500808d090e284a046ca010902082c4f7406d940218ac147806d142613c454b8b6305ea04ac330875b0e063534046801880db28040368b85198a006456d8095851e2a5c0fd8b62812702540368a1315fe024a04acb9d038e245c14085cd11860bc400c8aeb0992081404a8caf0206102204ac9170502173446182f113aa1dd403e822b143a287c1848d57048e2a12046c707173a0b340368a13000e230c0cd884b0396073c5398415011a2a5c2ec821506160c2455d879c811b0a3c0fb85ac80db212c036808788ae199c26b804d158205f434f808708de068409140878042029c056406d93de12045004007811a06940438a01000e1f5c4c34007841627bc66085c7000e254c48b82ed05ee15ec0df806d09522752046ca13013a261c2058092810f13745638087012a0c6404640958f5e021e04a8653010d02566628a13059a0c344a98abf012a261a043c84b06ca007c22e83d319ea021a046c653011a261c12682490f5e0c5c1888d6f148e254c0dd82f71545001e6628cc1034a138c1668007004e03640b7409d948e254c04ac58d140100fe5498477192a00fc062892f0181024e5d689ee811b212c09f84dd042a0ba4072819f108d020610d80a080cb263c02240618baa14d40494057836a06e201ec2f503e100ae015863b0c3622bc2b381aa806b175404681e88033004c03080cf148e013400c806506f60964030803d1a6a00d43a088cd128619c4021811f0bc624b45a48946807b16740304035809a0064032837b04b2018469a87410ce200d401e832f11ea278c016811f01e500f601a806500c2013400c837b04b200f400c8907140e078c09e8b490bc2101201ec49100c100d60328061009a0d6c2af85e3038e027412c862100320f1c0ed88d900ae00d40ea80810baa29fc274803d0129027602680610032019412c859d1a6a1cec1bd8a7f06b6071c04e84e9007a0fd45a486c30032186c197884d00ce0c5c1668169025602ac3568d2b0b9a2332055c64d05da242c02b88cc813b0194030835b00320964169859d1a6a1d04338873b06f6175404e80ed065e019c05582ed120e23a4391890a8157186c06186ac813b14d42ea81b914f2039c01740938372031c10c8a7880cb00640328cc5003201940d2866709c601843108909013a167402182810bc2178c2d18a0b0d5210c429d80150ee21fac4478ba914ba1712032c09312f200640328909140a20a40308621013a167402182810bc2178c2d18a0b086210cc29d89c9009a1df422585d70fce089c383821d0e850196049897910520184310801917a616743a087390e32328c0c385d9042a25144cd80650a7a06f45208a0a81272814030862117a61d04338873b0dce167404980190bb202bc4e482b308660dd460985e114161b3c1df87170672042405540af80c2013400c8275015712444f0409380c2186c48482ed013a167402182810bc602bc50585d7148e251469a873b0d8629b404982d880c3006405589e50416018206fc5e10bc603da04ec5c90b9a2422049c5e1013902062e685cb11d1006600980188067333466584430df1006600c803300c330a4504403380320134030803315b6097c31940618032024c2e48a0c806700640308b25006600640498a0d0c3a22e42cc86690dda1bf425489cb01022b744f2408181fe04c2030c0190126283401980df0952272c2cc808102e21b0439685f50bc2178c03d87d315ba36944be89e5040a)))) (q (q (ReplayFast.packedGroup 6 0x172461e40fb8a8205e2042c747010903de06f865e81e7019c26280ef96b60062071c1910efe14ec17a8b1300f5031e03d819d0191030607780c701c6115c52680c081df040c06340cf8d9e01ea063c0c7019e175c5ad80c18182040c03340ed80d60bdc021406f80de0204017858d0061001e04c818500a9000e001800681ab000c06a40658006019206fc00301bd03ae00189de8107000c041406f800601ba002c003000903a60018a8281cf000c49c409f8006027a072c00301dd037600180dc81af000c06b407b800601ea071c00315b50366001896a81a7000c2f640cf800618ca066c00306c5032e0018afc818f000c3db40c580061e62061c003181d03060018bf08177000c40040b780062042057c00313b902b600189408143000c4ba409b800626fa04cc0031265025e00188f0811f000c4e2408980062742043c0031139020600188be80db000c432406b800624ea030c00311f90176001891280af000c4a7405580062592025c00311bd011e00189228087000c4b7403d8006234a01dc003110900e600189048063000c458402f800621d2014c0031151006e3808ca3166233b200ac4570031002620d808e8007006c12c80030a120282001c0150012033c0018a11008a2c1c523894a8007006c6628002803700a400d8a47002a002406788a5122900a60048a470c422f4c39c8ca30b3a0054067801b0006173414085a3086219b4422898512a20bb4372802909d61dc40364029803600540018103007d006e00a8003001229fc29a837b06b600bc1df801b09d2040c2da819701a6112c69a80190e761c0c426831702d204ac2588b030059006e00189910062006c001837b0012167469a87410ce20d6c0e38a47007200a447d4039802a0024176891b01c625b2018c01b00060dec004859d1a6a1d043388621002a00c41768045023e0f1c2f189628063000c1bd80090b3a34d43a08671007600a600a85e30052020446a4029948e15e41ba85588037000c1bd80670012167452380151086011c4464015800600541bd828f0932000c00a8a7f001200a400c85d5009a0d6c02b82bd003634d2014c01506b6000c5d0804b00d5006e016873919461cf438283bf13322be200ac0090c76061c0148d910b5a34d43a086a3003609ec6ab8015038e0e2c101811500aa1c1c189811c802b000c00a844b062a337a00dc28f054a00a400180cf003608743468401132d006e00180290832061c1c581150e8e002431d85ad1b222a4417f80310836006c1c386570e0e0c2c0b78d6b023900c600180290832061c1c58115001218ec2d68d9100721c1c185811c805308542ec800302a2002431d8d910b5a30cc69a87410d462e744cd802900620a3c5b1802b0386126a014c1c7042a088413d8285047e07fc10180990612017462e402585720a92001ca47009a0024014853500061d9c39c8ca3007a097c25480250086006201ec00900520d6c12c80ad0a6a29fc31d803d02ca01841ce83d3102e33e2030c02904b2000c3108767007a011c3a086710b2a018413b883902b2214c2f181a301030dd4022406180520964001862106b600f40238595039a02b42ea8a7f1492295c260883909321ea2023c597160e2caa01ec04d001200a41ad8259000616540e680ad0a6a175453f863b051e00f401186410302006403080470cce020417a8d650bc2031457c4081950a101c0a4406194fe07341478639028500f6004802900060a3c29a863b0c72186407d803d1509014e0668052808f1d9c39c8ca30087126401685e31b3100ae05d8080800700a429a85d5009a0024030800304be12a4012859d003234d439e802b114e011c45e402b80ce186c2b3400380c200a41ad81c700121884001889b0b3a2f4c178873b0e821abc338819280070184014825900120794001804300560bc440c402b8006002424c88a6800701840048029092a0d6c0e680ad0a6a175453f863b0c36167411a87cd1a6a00ac3a0873d000619c405b811f19cd018601482590baa0024310861b10c62f4c39e806111de0b0424c8445046a127c4884061801200a412c804d04be12a447d803b89222442015c29f19f100a601587670e721ae42ca80290bb2013400480cf0c7630cc01d80af04be005431c81cf039601845a680970f2501860678215051e2a5c175814305ea05143c98674807700a401586210076076c58387670e72328c3a087190b2a01840de85e30ac50186067880a8077033c24c8936805700a42ec8009019e00ac5088235093227b2015c0cf001212144ff40298b3a0184026802904be0024067863b196a033c030802b0cda243a015c0611a6a1cf4026802904be019c243802a8053033c03080090052165424f8a1080530fcc0678061001234d43a086a3002a0cd40e38beb011215bc4de81db1a96080401480cb0075018600480cf0c7612a41f980611b22230448a89a306bd0186067806109520054004863b0b5a0fcc0448aa5038e1dd42ca81db010e2d7458a80cf1a9615bc0ad822d10c102260048621019e23444a8893110e2276c2ca85d308e5018606784a900c2021e3bb8aff11c50186004863b07e6364406c40098012018404480c709c6167404d81a5018600ce44780c0801300cc0678a47018e018404480010012193c4ed877711c6189c04388810e9a2f4a004c0890066) (q (ReplayFast.packedGroup 6 0x2462f085e3019d021603a82f7016203b2041c083023e2032041c04d167e03ea03bc04505de020203ac057092601aa038c07300ea177c03880ef00b60304523808300ee07f203cc04508f6028203bc10f05de0bdc03c40758bbe01c4077805b0102291c09f407180b601cc038803b170a00a404084ef0dc21c243b086e5148e00ba039c085173901c602d84a90182043c038802d008613bc1778cb701a901c603882ef016101c608786a701f21c04096807080b7177c0268db50122016c039807706c901ce03a841700e503966d480c881c301ec02e804500ae039417b828b055a0384555413f805e00c42c6803a8277054406e803905e22cb202dc31700b504e60d8800e826f17542c241358086134402a4127898a1344041809880f318b408c80790ead046e05a807b0c5a190c32f875f0ce21d6c38a804d15a617d400181eb0119046631686a70eae1b042f082d9040a2b3a087c10f0a120ad2087c1190b92000c0d881d3001e043a08cc5cd0b8e0364655805c822f06340a5411589d60272087c5cb011103ce14780f2821b0bec2a581c9012d042e0c18d828207007414d81b7036a28f46c140f3947a360c17540d5824e12bc0968028816710cc01640b189260112038c0450dc2010a012c0250baa330415a8025000a0132012c071030e02c405980f309ce044c012810301aa0a3c152870704ca030c1408ba50626198c0b74103816603cc0588003090e023c219828f054a071c2cc828102e60432012c4e7004903ce03882b4816701c408182b480e302cc004828f01e604dc03880070ee214ec12d8ad5085e35742e282e115b10326064852081f313145ac40f385d6138c00482b917390096004813f051e009417540c98842096a058c0b10012082c59340b180121fc2054c5e10bc60efc067400996ce04ec03a828f057e002455440858e0e0a3c2ef81d10006166404282150a761e1c0798abb0b5a0472007c0070bba03bc054800f009902a6026843d0152001c0e985dd198a199c5638535019202c42ae85710a3e28dc18982a08193109c09c40b183a2001a007c007198a074c0588af91596007c00781e68163177425a80b0800f12a40018d910216331407c807b0a5618a42f1874916260bd40648a47000d03e60858add00063644085866701f204d456340f980f614ac02080f900f6053c05740f988a603e2085c0791b22034c001807b148e18a408583850079042e03d852b0cce31dc39087190e221c543af872f0216025c17d85f30cba0bcc03040798bc601ea036c0cd007601b403c802e806710fc0194101826a199c0d081450a4102de52380a5009a000414780b700561fba05bc28f0002013409a8a4915e200ac0a4812281670a3c09a81a5027e05ac175868d0549029633381a10165028e240803880a30574028816080b30a2c17b810080a3012c03e805480830104026801300b200dc02880290cce028c05280af016e0c2c153832104d502de17a8013016e199c28f8521087a110c09a884707de010a052c1ed0147028c3338059009a004c02881a1014a0c4c0d38041148e01ac05780bf020e043c0768b9d0e7e04641408a9700c1043e5d983b9076e13cc1d5813516f1029652382a30e0e0a9c14980ed0642043c1348ba681470104026801300b2014401b8a470052199c28f8521063e110c09a8153008603b41f780ae8083010428986670026016401b80a3063e014427081350cae291c13d809b09d6172c052807b0b261cc2052c029184e28fc12d83c9014a063c6b8815301da2bea051c0590026014402081350cae291c03582f5032a02d403d8c2704b50106275805100b2004c523806b00820bd405180af00860a2c080c1070cdd028e0208195009a004c02c8051016e199c38382ff061629ea020c01300b200dc52480510052040402080a305de010a080c01300b2291c0288667063e069c0808b9d150a2a4439f86bf047a046414080608203199c0098059006e0c7c0d08a4700a200a40768101076e35c46b782a514fa046c573815717050406009805900a2291c0358043051603b408040a3802601645248051148e199c02080ed022a068418982a3054e184430a832101460eda08ac0510026016401b8a47149201042e384eb01820452020c04d0026016401b8a4700a202dc5ce828f150a2a4469f82410d7e12a404d8c1b00810456035804301da0454145866f022e289a0a9c177173904560768c7c80f303042e686690d7a29940184051806e004c08a40418baa01e40208050822b03fc06dc481006100de01b856a817b0e3439982e1038100de0d28667017a0c7c3558575034a138c0b48cc1048600dc3d983c8817b1aac2ba80db0cce138c0d2842102d2063c6628ae303ba013421f8d6b17b6002c08a83c880b3004c26f8667009a291c5218b870352016436d81530792069c0d080bd153e36442d68382817b0684189830b034e137c333804d02a6290c1ac8347149a295c130880d0c2606cc17c82790fde02f464d85c482b716640014159802a04f4235414b8946052a097c4a3025d006625f8018829b0f4c00c414989f600620a2c4fd003105060a28018827f04fc00c413d89b2006209ac4d7003100fe4c8803e81eb173c0ba40f38bfe03d200bc293002d029e23180f28057029c0154035806a125208fc5d9186500161258004821b) (ReplayFast.packedGroup 6 0x116c00540198022097c00280030c3a034c01380c1022200640168035013a04ac0a386d1005e0bbc35386c11a5600ca01ac027018213ac585802f05de1a9c1228033815a121c02b402f81ae0154032804508662e42016c0110222030c132812f00de035c0328b9280330044088825f03121a2c3d58449013a01bc06180d700aa2eec022400b801200042ec8011009a00141498751002e002c51a831701fa19640c1814b0279002e00880090002002c3a88293003e176429d804d04be195409e8019161e36942e185e91595006605f831f022e03f2005c001003a00440058db906f100260008db90022013412f8009007d0006008804d04be000400c8025007d0066008804d000a26ac0888001001a097c01680330eea006401a802f0062020408384f115dd00d601a8011001a00040198019009a00144d5802d04be1dd40cd803701862c24591810b1a6500de0ac8010806b0044026825f000a003401a8002806700b4008804d000a097c062800d000603340138033006b0174117808880670044026800500061874015c19b0182004435386cb19461a5c0af84870256028407580ad022a1b92013c13f01010066147802b0a76099413381890092306c09e8015153e109c61385c50032194c0138289017a0c7a016c011009a097c06e800d005a00a6008804d04be1fc406e807d090e0222010c111018609940978aef160204b406b400d8036004410580c1009a137c3338041000a000c30e825f15ba0364066806d001a1b2c34b805103320324072888a801b0034008804d15ba00040b682910036082c0028003019a26ac29d84df0182097c00a810108d2051c19c809d0032109c09181df038a071c06c859919b10036008804d15ba00040b6800d000a2974008804d02da0034010880c80370044105804d0e8e05b400e801b016e0874079401b80221d1c1304011948e0044169804700360334019810f006a000c204817101161cb435b8029007a00bc04f83df0ab602e42cc85830bc208141aa80988053004416980470036033401980350006102401b807b021e0bdc08c803b00220b4c023801b019a0164014403b80220bdc316803305a6011c00d80cd000605c435d828b055a076408784090cd60abc0788c970b321d6c372817b02aa17942f386690dda0434296803b041a00e201dc59902e21a8414081c9020a080c600833d00a500d601b807b00220b4c02680470b4a00ec17b80430bc200d455087e90316160453c826f161e0e9c0f94043802200ec17b804705a6326400d80cd0066043c0aa87570eba187c35e8a65015d00ee1e8806a806f178c0088033008e164c0d1803d00d60bb430f82c6803700dc15a4011802212a415a40118022006c01284810141006e008861f00660134023801b007603340258055045e0b1405c800300f6071c09b401b851e061c01580470e8e013402180a5016e1fbc06d80470082028c229828f0c3e00cc08782f10d4e12041e8813b0df6006a021c61f0066011c087804301fe1204065813a808700c4016c487010100460238043004a00b43ba80e7056a0104008402d815e12a4243802c80b3011c0308033021e187411781c90b32160c04d852900d100ce03384a90182019c01281350c9e011c1bd80030b3200cc030809b050207241f286bb015e2994523806a80670304033837b00061664260804d004a04d40d28047021e134404b828100b210c401985f90f8220c4396812b1a6e049a02cc4d100ce03040478025026a1dc42758a4700b2049a023ca4700b601cc0e880030b32011c04d806b0c5a01c4059802d00ea17640878a97042a0bd406f84a080e31764038810f198a030401480ef135e010c04a80ae808f011c03c828b00e607440018599038e0884087862d05ee176405380830676023408d8cd90e261c6c38e85e70bca02441778ca30d721bc435283bf19da325c15783e707d605fc21a85ef02c6080c33c807e81071764038805b021e023c0418087135e121c0778088810733142c6808880f3011c03981cb039e016c03c80bb00aa0a3c00480c1042a17640638b630a76170c06f812b011e1fec011c14d0282008a03cc073038e07440018599010602343898ca3008e18b403c8a97042a176417a80f68107023438d86ff0676010409285d901dd011e03981d1000616640e3807100b6026419d808d0e261c6c38a8ca30de21cb40418047010a015c02080f508a202b2042c717077e038a041c5990162015c2ec871701520dd2039c07100b601cc0d880030b3202140358099173a011c058808300ad02c6035810f0082331405882ef005d02c626886930cd21c3c37e8130810b01c408782b5198a02145ce85d901de120405089af00610216662802900e2043c5ce85d9015e010c59980ee80eb02bc2c6804280e7003c03d807300e9020e23d80ac80e702d45ce833e80e3016c30f85fb0812026c0e881b1027220c403d802d00d6178c090405b80b6074c204405b8bbe013403883bf00e612a40e980030162016c2188a470bd6020c0e380cf0476170c29d807b010a292a067c04d00e20efc03980b100b610c42f58083038e291c2ef809103a6000c254810f06820ce4042865f0eb61c5406840b1948e326202dc5df00e20efc048805b03a612a403980c1021e291c0ad8a210be6113403b872b09e2328c07481550159))) (q (ReplayFast.packedGroup 3 0x18e4004800b019a001412f80c51932000c30e8027005200ac070400d8022013412f8009000218e4005828f052236dc49786171582009c0148b05004e004419a80210155002e008800504be009455e812913760a7c0494009802200046db804d000a00744d58751002e36442d6800909ce042402f8113075e0472004c011009a097c00289ab01a6000c000807b0a561d440e38d910b5a36dc00e816d002e030400480270b0601dc17784870141002617385d9152e08541878abb02390006008804d04be14ec0008db90012002c1478191173a267c10a8b630266072c01180f3003e2b2a005c00900020044006804d0032) (q (ReplayFast.packedGroup 2 0x340e38011009a001412f80c5000218e4004800b018236dc03d800300361c1c00a80630156030c00b8701003a04ac2568039009e00c200ec011009a0014001800100f6097c062800d038e005c6518c9916d62a1200bc71309650056081801519a9003600682a4800f0004008804d000a001c02680110002) (ReplayFast.packedGroup 1 0x4c523804d000236dc31c80090016000c0078019173a004414781330c72072c0a14003800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22545 : (runProg 6 (evenMask 217) (s22545,get4 s22545 0) p22545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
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
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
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
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h44 h56 h63 h64 h74 h76 h84 h90 h94 h96 h107 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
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
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u108 := (R u44 Z2242 44)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s22545 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4548,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z5805 u107 107),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1974,Z7417,Z1974,Z1974⟩,(R u57 Z2939 57)⟩,⟨⟨Z269,Z4973,Z269,Z269⟩,⟨(R u56 (R u20 Z1195 20) 56),Z6795,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z7749 u28 28),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,Z3382⟩,⟨⟨Z493,(R Z5278 u107 107),Z493,Z493⟩,⟨(R u96 Z1582 96),Z6929,(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R Z2449 u107 107),Z3733⟩,⟨⟨(R u7 Z725 7),Z5567,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1814,(R Z7178 u28 28),Z1814,Z1814⟩,Z2662,Z4115⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4615 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,Z6245,Z1076,Z1076⟩,⟨(R u71 Z2012 71),(R Z7512 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z318 71),Z5013,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z6837,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R u44 (R u12 Z2262 12) 44),Z3509⟩,⟨⟨(R u44 (R u12 Z555 12) 44),Z5425,(R u44 (R u12 Z555 12) 44),(R u44 (R u12 Z555 12) 44)⟩,⟨(R u96 (R Z1658 u94 94) 96),(R Z6995 u28 28),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,(R Z2503 u108 108),Z3786⟩,⟨⟨(R u96 Z794 96),(R Z5674 u107 107),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u44 Z1836 44),Z7232,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u20 Z2686 20),Z4232⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4668,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1115,(R (R Z6738 u28 28) u74 74),Z1115,Z1115⟩,⟨Z2069,(R Z7589 u28 28),Z2069,Z2069⟩,(R Z3119 u122 122)⟩,⟨⟨(R u7 Z335 7),Z5042,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1386,Z6876,Z1386,Z1386⟩,Z2348,Z3589⟩,⟨⟨Z637,(R Z5479 u107 107),Z637,Z637⟩,⟨Z1736,(R Z7059 u74 74),Z1736,Z1736⟩,(R u121 (R u117 Z2550 117) 121),Z3862⟩,⟨⟨(R u65 Z854 65),(R Z5718 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,Z7294,Z1893,Z1893⟩,(R (R u117 Z2769 117) u125 125),Z4362⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4931,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1148 7),Z6758,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2131 u107 107),Z7661,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z367 71),Z5248,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1487,(R Z6900 u74 74),Z1487,Z1487⟩,(R u126 Z2388 126),Z3647⟩,⟨⟨Z678,Z5536,Z678,Z678⟩,⟨Z1757,(R Z7121 u74 74),Z1757,Z1757⟩,Z2632,Z3885⟩,⟨⟨(R Z964 u84 84),Z5762,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1937,Z7337,Z1937,Z1937⟩,Z2825,Z4415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4568,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1046 u53 53),Z5821,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1981 7),Z7442,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2947 57)⟩,⟨⟨Z289,Z4992,Z289,Z289⟩,⟨(R (R Z1231 u84 84) u120 120),Z6807,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u44 Z2250 44),Z7776,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3390⟩,⟨⟨Z509,Z5286,Z509,Z509⟩,⟨(R u96 Z1637 96),Z6943,(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2454,Z3739⟩,⟨⟨(R u71 Z740 71),Z5579,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1818,Z7191,Z1818,Z1818⟩,Z2666,Z4211⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4628,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1084,Z6441,Z1084,Z1084⟩,⟨(R u71 Z2019 71),(R Z7525 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 Z322 71),Z5019,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1341,(R Z6842 u28 28),Z1341,Z1341⟩,Z2313,Z3521⟩,⟨⟨(R u44 (R u12 Z564 12) 44),Z5452,(R u44 (R u12 Z564 12) 44),(R u44 (R u12 Z564 12) 44)⟩,⟨(R u65 Z1689 65),Z7003,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2507,Z3823⟩,⟨⟨(R Z806 u76 76),Z5687,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1850,(R Z7250 u28 28),Z1850,Z1850⟩,Z2706,Z4248⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4687,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1126 u94 94),(R Z6742 u74 74),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2080 u120 120),(R Z7594 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u62 Z3189 62)⟩,⟨⟨(R u7 Z339 7),Z5211,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1391,(R Z6887 u74 74),Z1391,Z1391⟩,(R u62 Z2358 62),Z3596⟩,⟨⟨Z647,Z5486,Z647,Z647⟩,⟨Z1741,(R (R Z7072 u28 28) u74 74),Z1741,Z1741⟩,Z2581,Z3873⟩,⟨⟨(R u20 Z877 20),Z5726,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u117 Z1900 117),Z7298,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u62 (R u56 Z2783 56) 62),Z4384⟩⟩,⟨⟨⟨Z194,Z4955,Z194,Z194⟩,⟨(R u71 Z1163 71),Z6765,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2183 u108 108) u122 122),Z7676,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3319⟩,⟨⟨Z386,Z5260,Z386,Z386⟩,⟨(R (R Z1497 u94 94) u125 125),Z6909,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u126 Z2394 126),Z3663⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z5544,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1761,(R Z7139 u74 74),Z1761,Z1761⟩,Z2643,Z4056⟩,⟨⟨Z969,Z5769,Z969,Z969⟩,⟨Z1948,(R Z7359 u28 28),Z1948,Z1948⟩,(R u117 Z2863 117),Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4584,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1054,Z5838,Z1054,Z1054⟩,⟨(R u7 Z1990 7),Z7476,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2957 121)⟩,⟨⟨Z293,Z5002,Z293,Z293⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6812,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u44 Z2254 44),Z7798,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3446⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5293,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u96 Z1642 96),(R Z6961 u28 28),(R u96 Z1642 96),(R u96 Z1642 96)⟩,Z2482,Z3763⟩,⟨⟨(R u71 Z748 71),Z5658,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u44 Z1823 44),Z7197,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u56 Z2671 56),(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4650,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1099,Z6714,Z1099,Z1099⟩,⟨Z2030,(R Z7568 u28 28),Z2030,Z2030⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z327 71),(R Z5027 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1365 u28 28),Z6849,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R Z2320 u61 61),Z3530⟩,⟨⟨Z621,Z5458,Z621,Z621⟩,⟨(R u65 Z1698 65),(R Z7040 u74 74),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2522 57),Z3829⟩,⟨⟨(R u1 Z823 1),Z5696,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1857,Z7259,Z1857,Z1857⟩,(R (R Z2717 u84 84) u120 120),(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4704,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1132 7),Z6749,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),Z7603,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u7 Z343 7),Z5216,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R (R Z6891 u28 28) u74 74),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,(R u62 Z2365 62),Z3611⟩,⟨⟨Z652,Z5494,Z652,Z652⟩,⟨Z1749,(R Z7080 u74 74),Z1749,Z1749⟩,Z2598,Z3877⟩,⟨⟨(R u90 Z908 90),Z5736,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u117 Z1911 117),Z7309,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u62 Z2790 62),Z4393⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4960,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),Z6779,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u122 122),(R Z7695 u28 28),(R (R (R Z2188 u74 74) u108 108) u122 122),(R (R (R Z2188 u74 74) u108 108) u122 122)⟩,Z3335⟩,⟨⟨(R u1 Z398 1),Z5266,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1520 62),Z6918,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u63 Z2407 63),Z3677⟩,⟨⟨(R u7 Z707 7),(R Z5552 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1787,(R Z7153 u74 74),Z1787,Z1787⟩,Z2647,Z4084⟩,⟨⟨(R u20 Z976 20),Z5781,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1954,Z7380,Z1954,Z1954⟩,(R u56 Z2897 56),Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4600 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1062 117),Z6033,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1996 7),Z7495,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z297,Z5006,Z297,Z297⟩,⟨(R u121 Z1277 121),(R Z6829 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u44 (R u12 Z2258 12) 44),Z3469⟩,⟨⟨(R u12 Z548 12),Z5305,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u96 Z1652 96),(R Z6982 u28 28),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2495,Z3780⟩,⟨⟨Z758,Z5667,Z758,Z758⟩,⟨(R u44 Z1829 44),Z7216,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u56 (R u20 Z2679 20) 56),Z4226⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4655,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,(R Z6731 u74 74),Z1103,Z1103⟩,⟨Z2052,Z7581,Z2052,Z2052⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u71 Z331 71),Z5034,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1374,Z6858,Z1374,Z1374⟩,(R Z2342 u125 125),Z3572⟩,⟨⟨Z629,Z5468,Z629,Z629⟩,⟨Z1712,(R Z7047 u74 74),Z1712,Z1712⟩,(R u121 Z2542 121),Z3858⟩,⟨⟨(R u65 Z847 65),Z5710,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1866 u108 108),Z7278,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u117 Z2758 117),Z4344⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4927,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u7 Z1141 7),(R Z6754 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),Z7641,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z363 71),Z5227,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1469 u61 61),(R Z6895 u74 74),(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u126 Z2380 126),Z3635⟩,⟨⟨Z663,Z5530,Z663,Z663⟩,⟨Z1753,(R Z7100 u74 74),Z1753,Z1753⟩,(R Z2608 u122 122),Z3881⟩,⟨⟨(R u20 Z919 20),(R Z5754 u107 107),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1925,(R Z7322 u28 28),Z1925,Z1925⟩,(R u126 (R u117 Z2807 117) 126),Z4399⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4969,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1177,Z6787,Z1177,Z1177⟩,⟨Z2207,(R Z7735 u28 28),Z2207,Z2207⟩,Z3373⟩,⟨⟨(R u65 Z430 65),Z5271,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u63 Z1571 63),(R Z6922 u28 28),(R u63 Z1571 63),(R u63 Z1571 63)⟩,Z2423,Z3696⟩,⟨⟨(R u7 Z719 7),Z5560,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1792,(R Z7162 u74 74),Z1792,Z1792⟩,Z2657,Z4096⟩,⟨⟨(R u20 Z983 20),(R Z5796 u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1969,Z7398,Z1969,Z1969⟩,(R (R u56 Z2904 56) u64 64),Z4532⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4554 u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5809 u107 107),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1975,Z7421,Z1975,Z1975⟩,(R u57 Z2940 57)⟩,⟨⟨Z270,Z4974,Z270,Z270⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z6796 u28 28),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u44 Z2247 44),(R Z7754 u28 28),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3384⟩,⟨⟨(R u12 Z496 12),(R Z5279 u107 107),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u96 Z1584 96),Z6934,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R (R Z2450 u107 107) u127 127),Z3735⟩,⟨⟨(R u71 Z733 71),Z5570,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1815 u107 107),Z7179,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2663,Z4116⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4616 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,Z6281,Z1077,Z1077⟩,⟨(R u71 Z2013 71),Z7513,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z319 71),Z5014,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z6839 u28 28),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,Z2295,Z3512⟩,⟨⟨(R u12 Z557 12),Z5429,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u1 Z1663 1),(R Z6998 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2504,Z3787⟩,⟨⟨(R u96 Z798 96),(R Z5678 u107 107),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u44 Z1838 44),Z7242,(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2694,Z4235⟩⟩,⟨⟨⟨Z88,Z4675,Z88,Z88⟩,⟨Z1118,(R Z6739 u74 74),Z1118,Z1118⟩,⟨Z2074,(R Z7590 u28 28),Z2074,Z2074⟩,(R (R Z3120 u108 108) u122 122)⟩,⟨⟨(R u7 Z336 7),Z5045,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1388,(R Z6884 u74 74),Z1388,Z1388⟩,(R u62 Z2351 62),Z3591⟩,⟨⟨Z641,Z5481,Z641,Z641⟩,⟨Z1738,(R Z7062 u74 74),Z1738,Z1738⟩,(R u121 (R u117 Z2551 117) 121),Z3864⟩,⟨⟨(R u65 Z856 65),(R Z5719 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1894 u53 53),Z7295,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R (R u117 Z2770 117) u125 125),Z4363⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4932,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),Z6759,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,Z7667,Z2136,Z2136⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z368 71),Z5252,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1490,Z6901,Z1490,Z1490⟩,(R u126 Z2390 126),Z3649⟩,⟨⟨Z680,Z5537,Z680,Z680⟩,⟨Z1758,(R Z7122 u74 74),Z1758,Z1758⟩,Z2635,Z3886⟩,⟨⟨(R Z966 u84 84),Z5763,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1939,(R Z7343 u28 28),Z1939,Z1939⟩,(R u63 (R u56 Z2830 56) 63),Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4571,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1047 u53 53),Z5823,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1984 7),(R Z7447 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z290,Z4994,Z290,Z290⟩,⟨(R u57 Z1248 57),(R Z6808 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z7779,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,Z3427⟩,⟨⟨Z519,Z5287,Z519,Z519⟩,⟨(R u96 Z1638 96),Z6948,(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u44 Z2459 44),Z3741⟩,⟨⟨(R u71 Z742 71),Z5653,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1819,(R Z7192 u28 28),Z1819,Z1819⟩,(R u56 Z2667 56),Z4212⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4631,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1086,Z6521,Z1086,Z1086⟩,⟨(R u71 Z2021 71),(R Z7529 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u71 Z324 71),(R Z5021 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1358,(R Z6843 u28 28),Z1358,Z1358⟩,(R Z2316 u61 61),Z3522⟩,⟨⟨Z599,Z5454,Z599,Z599⟩,⟨(R u65 Z1692 65),Z7017,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2509 57),Z3826⟩,⟨⟨Z811,Z5688,Z811,Z811⟩,⟨Z1851,(R Z7251 u28 28),Z1851,Z1851⟩,(R Z2713 u120 120),Z4316⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4688,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1127 u94 94),(R Z6743 u74 74),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2081 u120 120),(R Z7595 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u7 Z340 7),Z5212,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1392,(R Z6888 u74 74),Z1392,Z1392⟩,(R u62 Z2360 62),Z3603⟩,⟨⟨Z649,Z5488,Z649,Z649⟩,⟨Z1743,(R Z7073 u74 74),Z1743,Z1743⟩,Z2582,Z3874⟩,⟨⟨(R u90 Z895 90),Z5730,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1902,Z7301,Z1902,Z1902⟩,(R u62 (R u56 Z2786 56) 62),(R Z4386 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4956,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),Z6767,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u122 122),Z7677,(R (R (R Z2185 u74 74) u108 108) u122 122),(R (R (R Z2185 u74 74) u108 108) u122 122)⟩,Z3326⟩,⟨⟨Z387,Z5261,Z387,Z387⟩,⟨(R (R Z1498 u94 94) u125 125),Z6911,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2401,Z3670⟩,⟨⟨(R Z702 u94 94),Z5545,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1762,(R Z7145 u74 74),Z1762,Z1762⟩,Z2644,Z4064⟩,⟨⟨(R u20 Z971 20),Z5772,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1949,Z7364,Z1949,Z1949⟩,(R u117 Z2864 117),Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4592 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1056 117),Z5841,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1992 7),Z7489,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2961 121)⟩,⟨⟨Z294,(R Z5003 u107 107),Z294,Z294⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6816,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z7801,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,Z3447⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5296,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u96 Z1649 96),Z6965,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2484,Z3775⟩,⟨⟨(R u71 Z749 71),(R Z5663 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1824,Z7199,Z1824,Z1824⟩,(R u56 (R u20 Z2673 20) 56),(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4651,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1100,Z6723,Z1100,Z1100⟩,⟨(R u56 Z2044 56),Z7572,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z328 71),Z5029,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1369,Z6850,Z1369,Z1369⟩,(R Z2321 u61 61),Z3531⟩,⟨⟨Z623,Z5462,Z623,Z623⟩,⟨(R u65 Z1703 65),(R Z7042 u74 74),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2535 121),Z3830⟩,⟨⟨(R u65 Z840 65),Z5700,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1860,Z7262,Z1860,Z1860⟩,(R (R Z2718 u84 84) u120 120),(R Z4336 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4922,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1135 7),Z6750,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z7613,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z344 7),Z5220,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1447,(R Z6892 u74 74),Z1447,Z1447⟩,(R u62 Z2367 62),Z3613⟩,⟨⟨Z653,Z5497,Z653,Z653⟩,⟨Z1750,(R Z7089 u74 74),Z1750,Z1750⟩,Z2599,Z3878⟩,⟨⟨Z909,Z5738,Z909,Z909⟩,⟨(R u117 Z1914 117),Z7311,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u62 Z2792 62),Z4394⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4961,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),Z6780,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2194 44),Z7699,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3339⟩,⟨⟨(R u65 Z424 65),(R Z5268 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1521 u26 26) u32 32),Z6919,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,(R u63 Z2413 63),Z3689⟩,⟨⟨(R u7 Z713 7),(R Z5553 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1788,(R Z7158 u74 74),Z1788,Z1788⟩,Z2648,(R Z4086 u107 107)⟩,⟨⟨(R u20 Z977 20),(R Z5790 u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1962,Z7383,Z1962,Z1962⟩,(R (R u56 Z2899 56) u64 64),(R Z4518 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4603 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1064 117),Z6041,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1997 7),Z7499,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z298,Z5007,Z298,Z298⟩,⟨(R u121 Z1279 121),Z6830,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u44 Z2259 44),Z3473⟩,⟨⟨(R u44 (R u12 Z550 12) 44),Z5421,(R u44 (R u12 Z550 12) 44),(R u44 (R u12 Z550 12) 44)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z6983,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,Z2500,Z3782⟩,⟨⟨(R u12 Z771 12),Z5670,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1831,(R Z7217 u28 28),Z1831,Z1831⟩,(R u20 Z2681 20),Z4227⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4665,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,(R Z6733 u74 74),Z1108,Z1108⟩,⟨Z2057,Z7582,Z2057,Z2057⟩,Z3071⟩,⟨⟨(R u71 Z332 71),Z5036,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1375,Z6864,Z1375,Z1375⟩,(R Z2344 u125 125),Z3574⟩,⟨⟨Z631,Z5471,Z631,Z631⟩,⟨Z1729,(R Z7051 u74 74),Z1729,Z1729⟩,(R u121 (R u117 Z2544 117) 121),Z3859⟩,⟨⟨(R u65 Z849 65),Z5711,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1867,Z7284,Z1867,Z1867⟩,(R u117 Z2761 117),Z4347⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z4928 u107 107),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u7 Z1143 7),Z6755,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),(R Z7646 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z364 71),Z5228,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1470 u61 61),(R Z6896 u74 74),(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u126 Z2382 126),Z3641⟩,⟨⟨Z669,Z5532,Z669,Z669⟩,⟨Z1754,(R Z7101 u74 74),Z1754,Z1754⟩,(R Z2610 u122 122),Z3882⟩,⟨⟨(R u20 Z926 20),(R Z5755 u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1928,Z7326,Z1928,Z1928⟩,(R u126 Z2815 126),Z4400⟩⟩,⟨⟨⟨Z247,(R Z4970 u107 107),Z247,Z247⟩,⟨Z1182,Z6791,Z1182,Z1182⟩,⟨(R u44 Z2243 44),(R Z7742 u28 28),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3375⟩,⟨⟨(R u65 Z431 65),Z5272,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1574 u32 32),Z6923,(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2429,Z3708⟩,⟨⟨(R u7 Z720 7),Z5561,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1794,Z7173,Z1794,Z1794⟩,Z2658,Z4100⟩,⟨⟨(R u20 Z986 20),(R Z5797 u107 107),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1971,Z7400,Z1971,Z1971⟩,(R u57 Z2935 57),Z4535⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4560,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,Z5817,Z1023,Z1023⟩,⟨Z1976,Z7428,Z1976,Z1976⟩,(R u57 Z2945 57)⟩,⟨⟨Z286,Z4977,Z286,Z286⟩,⟨(R u96 Z1210 96),Z6804,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u44 Z2248 44),(R Z7761 u28 28),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3385⟩,⟨⟨(R u12 Z499 12),(R Z5283 u107 107),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u96 Z1585 96),Z6937,(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R (R Z2452 u107 107) u127 127),Z3737⟩,⟨⟨(R u71 Z736 71),Z5572,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1816 u107 107),Z7182,(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2664,Z4196⟩⟩,⟨⟨⟨Z35,Z4624,Z35,Z35⟩,⟨Z1079,Z6305,Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z7519,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z320 71),Z5015,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z6840 u28 28),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,Z2299,Z3515⟩,⟨⟨(R u44 (R u12 Z559 12) 44),(R Z5445 u107 107),(R u44 (R u12 Z559 12) 44),(R u44 (R u12 Z559 12) 44)⟩,⟨(R u1 Z1666 1),(R Z6999 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2505 u108 108),Z3789⟩,⟨⟨(R u96 Z800 96),Z5681,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1847,Z7245,Z1847,Z1847⟩,Z2695,Z4246⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4676,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1121,(R Z6740 u74 74),Z1121,Z1121⟩,⟨(R Z2077 u120 120),(R Z7591 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R (R Z3121 u108 108) u122 122)⟩,⟨⟨(R u7 Z337 7),Z5049,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1389,(R Z6885 u74 74),Z1389,Z1389⟩,(R u62 Z2354 62),Z3593⟩,⟨⟨Z644,Z5482,Z644,Z644⟩,⟨Z1739,(R Z7070 u74 74),Z1739,Z1739⟩,Z2560,Z3866⟩,⟨⟨Z859,(R Z5723 u107 107),Z859,Z859⟩,⟨(R Z1897 u53 53),Z7296,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R u117 Z2771 117) u125 125),Z4364⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4935,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1158 71),Z6761,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2151 44),Z7673,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R u71 Z369 71),Z5256,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6902,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u126 Z2391 126),Z3651⟩,⟨⟨Z682,Z5540,Z682,Z682⟩,⟨Z1759,(R Z7126 u74 74),Z1759,Z1759⟩,Z2640,Z3947⟩,⟨⟨(R Z967 u84 84),Z5766,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1942,Z7347,Z1942,Z1942⟩,(R u63 (R u56 Z2833 56) 63),Z4474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4582,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1049 u53 53),Z5826,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1986 7),(R Z7451 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2955 121)⟩,⟨⟨Z291,Z4996,Z291,Z291⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6809,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u44 (R u12 Z2252 12) 44),Z7782,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,Z3430⟩,⟨⟨(R Z540 u76 76),Z5290,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u96 Z1639 96),Z6950,(R u96 Z1639 96),(R u96 Z1639 96)⟩,Z2463,Z3756⟩,⟨⟨(R u71 Z745 71),Z5655,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u44 Z1820 44),Z7195,(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2668,Z4215⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4643,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1090,(R Z6557 u28 28),Z1090,Z1090⟩,⟨(R u71 Z2022 71),Z7533,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u71 Z325 71),(R Z5022 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1363 u28 28),(R Z6845 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R Z2318 u61 61),Z3524⟩,⟨⟨Z609,Z5456,Z609,Z609⟩,⟨(R u65 Z1694 65),(R Z7037 u74 74),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2515 57),Z3827⟩,⟨⟨(R u1 Z814 1),Z5691,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1854,(R Z7254 u28 28),Z1854,Z1854⟩,(R (R Z2714 u84 84) u120 120),Z4328⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4702,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1128 u94 94),(R Z6745 u74 74),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2082 u120 120),(R Z7596 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u7 Z341 7),Z5214,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R Z6889 u74 74),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,(R u62 Z2362 62),Z3608⟩,⟨⟨Z650,Z5489,Z650,Z650⟩,⟨Z1744,(R Z7075 u74 74),Z1744,Z1744⟩,Z2585,Z3875⟩,⟨⟨(R u90 Z899 90),Z5732,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u117 Z1903 117),Z7304,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u62 (R u56 Z2787 56) 62),(R Z4388 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4958,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),Z6770,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2186 u74 74) u108 108) u122 122),(R Z7688 u28 28),(R (R (R Z2186 u74 74) u108 108) u122 122),(R (R (R Z2186 u74 74) u108 108) u122 122)⟩,Z3328⟩,⟨⟨(R u1 Z389 1),Z5262,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 Z1509 62),Z6912,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2402,Z3672⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z5546,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1763,(R Z7146 u74 74),Z1763,Z1763⟩,Z2645,Z4068⟩,⟨⟨(R u20 Z973 20),Z5774,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1950,Z7367,Z1950,Z1950⟩,(R (R Z2876 u120 120) u127 127),Z4495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4594 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1058 117),Z5845,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1993 7),Z7490,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2962 121)⟩,⟨⟨Z295,Z5004,Z295,Z295⟩,⟨(R u121 Z1274 121),Z6818,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u44 Z2256 44),Z7825,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3449⟩,⟨⟨(R Z545 u107 107),Z5298,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u96 Z1650 96),Z6969,(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2488,Z3776⟩,⟨⟨(R u71 Z751 71),Z5665,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u44 Z1826 44),Z7200,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u20 Z2675 20),Z4223⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4652,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1101,Z6725,Z1101,Z1101⟩,⟨(R u56 Z2046 56),(R Z7578 u28 28),(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z329 71),Z5030,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1372,Z6854,Z1372,Z1372⟩,Z2334,Z3533⟩,⟨⟨Z625,Z5466,Z625,Z625⟩,⟨(R u65 Z1704 65),(R (R Z7043 u28 28) u74 74),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 (R u117 Z2538 117) 121),Z3833⟩,⟨⟨(R u65 Z843 65),(R Z5708 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1863,Z7266,Z1863,Z1863⟩,(R u117 Z2746 117),Z4340⟩⟩,⟨⟨⟨Z141,Z4925,Z141,Z141⟩,⟨(R u7 Z1137 7),Z6751,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),(R Z7633 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z361 71),Z5224,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1450,(R Z6893 u74 74),Z1450,Z1450⟩,(R u62 Z2368 62),Z3620⟩,⟨⟨Z654,Z5501,Z654,Z654⟩,⟨Z1751,(R Z7096 u74 74),Z1751,Z1751⟩,Z2602,Z3879⟩,⟨⟨(R u90 Z910 90),Z5741,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1919,Z7314,Z1919,Z1919⟩,(R u126 (R u117 Z2803 117) 126),Z4395⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4964,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),Z6782,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2196 44),Z7703,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3341⟩,⟨⟨(R u65 Z427 65),Z5269,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,Z6920,Z1553,Z1553⟩,(R u63 Z2415 63),Z3690⟩,⟨⟨(R u7 Z714 7),(R Z5557 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1790,(R Z7160 u74 74),Z1790,Z1790⟩,Z2649,Z4090⟩,⟨⟨(R u20 Z980 20),(R Z5791 u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1963,Z7386,Z1963,Z1963⟩,(R (R u56 Z2900 56) u64 64),Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4604 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),Z6057,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2007 71),Z7501,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z316 7),Z5010,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1280 121),Z6832,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u44 (R u12 Z2260 12) 44),Z3501⟩,⟨⟨(R u12 Z551 12),Z5423,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u96 (R Z1655 u94 94) 96),Z6986,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,(R Z2501 u108 108),Z3783⟩,⟨⟨(R Z782 u32 32),(R Z5672 u107 107),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u44 Z1833 44),Z7221,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u56 (R u20 Z2684 20) 56),Z4228⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4666,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1109,(R Z6735 u74 74),Z1109,Z1109⟩,⟨Z2061,Z7586,Z2061,Z2061⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u71 Z333 71),Z5037,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1376,Z6867,Z1376,Z1376⟩,(R Z2345 u125 125),Z3575⟩,⟨⟨Z632,(R Z5474 u107 107),Z632,Z632⟩,⟨Z1732,(R Z7055 u74 74),Z1732,Z1732⟩,(R u121 Z2547 121),Z3860⟩,⟨⟨(R u65 Z851 65),Z5712,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1869 u108 108),Z7285,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R (R u117 Z2766 117) u125 125),Z4348⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4929,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),Z6756,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),(R Z7650 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z365 71),Z5229,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1472 u61 61),(R Z6898 u74 74),(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u126 Z2384 126),Z3644⟩,⟨⟨Z675,Z5534,Z675,Z675⟩,⟨Z1755,(R Z7105 u74 74),Z1755,Z1755⟩,(R Z2611 u122 122),Z3883⟩,⟨⟨Z943,(R Z5759 u107 107),Z943,Z943⟩,⟨Z1931,Z7332,Z1931,Z1931⟩,(R u126 Z2816 126),Z4403⟩⟩,⟨⟨⟨Z267,Z4971,Z267,Z267⟩,⟨(R u20 Z1183 20),Z6793,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u44 Z2244 44),(R Z7743 u28 28),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3378⟩,⟨⟨(R Z436 u74 74),Z5275,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u96 Z1580 96),Z6924,(R u96 Z1580 96),(R u96 Z1580 96)⟩,Z2431,Z3710⟩,⟨⟨(R u7 Z722 7),Z5564,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1797,Z7174,Z1797,Z1797⟩,Z2660,Z4103⟩,⟨⟨(R u20 Z989 20),(R Z5800 u107 107),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1972,Z7412,Z1972,Z1972⟩,(R u57 Z2936 57),Z4546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1028,Z5818,Z1028,Z1028⟩,⟨Z1977,Z7438,Z1977,Z1977⟩,(R u57 Z2946 57)⟩,⟨⟨Z287,Z4991,Z287,Z287⟩,⟨(R u96 Z1222 96),Z6806,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z7770,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,Z3388⟩,⟨⟨(R u12 Z503 12),Z5285,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1605 u127 127),Z6940,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R (R Z2453 u107 107) u127 127),Z3738⟩,⟨⟨(R u71 Z739 71),Z5575,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1817 u107 107),Z7185,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2665,Z4200⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4627,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,Z6313,Z1082,Z1082⟩,⟨(R u71 Z2018 71),Z7520,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z321 71),Z5016,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z6841 u28 28),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,Z2310,Z3519⟩,⟨⟨(R u44 (R u12 Z561 12) 44),Z5448,(R u44 (R u12 Z561 12) 44),(R u44 (R u12 Z561 12) 44)⟩,⟨(R u1 Z1672 1),Z7001,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2506 u108 108),Z3792⟩,⟨⟨(R u96 Z804 96),Z5685,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1848,(R Z7248 u28 28),Z1848,Z1848⟩,Z2700,Z4247⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4686,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1124 u94 94),(R Z6741 u74 74),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2079 u120 120),(R Z7592 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R (R Z3123 u108 108) u122 122)⟩,⟨⟨(R u7 Z338 7),Z5208,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1390,(R Z6886 u74 74),Z1390,Z1390⟩,(R u62 Z2356 62),Z3595⟩,⟨⟨Z646,Z5483,Z646,Z646⟩,⟨Z1740,(R Z7071 u74 74),Z1740,Z1740⟩,Z2576,Z3868⟩,⟨⟨Z864,Z5725,Z864,Z864⟩,⟨Z1899,(R Z7297 u28 28),Z1899,Z1899⟩,Z2772,Z4380⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4952,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1161 71),Z6762,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2161,Z7675,Z2161,Z2161⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R u71 Z370 71),Z5258,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6908,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u126 Z2393 126),Z3661⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z5542 u107 107),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1760,(R (R Z7131 u28 28) u74 74),Z1760,Z1760⟩,Z2642,Z3955⟩,⟨⟨(R Z968 u84 84),Z5768,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1945,(R Z7356 u28 28),Z1945,Z1945⟩,(R u63 (R u56 Z2834 56) 63),(R Z4478 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4583,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1053 117),Z5830,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1987 7),Z7455,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2956 121)⟩,⟨⟨Z292,Z4997,Z292,Z292⟩,⟨(R u121 (R u90 Z1268 90) 121),Z6811,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u44 Z2253 44),Z7785,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3441⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5292,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u96 Z1640 96),Z6953,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u44 Z2472 44),Z3757⟩,⟨⟨(R u71 Z746 71),Z5657,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1822,Z7196,Z1822,Z1822⟩,(R u20 Z2670 20),Z4216⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4644,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1098,(R Z6713 u74 74),Z1098,Z1098⟩,⟨(R u71 Z2023 71),Z7567,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z326 71),(R Z5023 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1364 u28 28),(R Z6846 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2319 u61 61),Z3528⟩,⟨⟨Z620,Z5457,Z620,Z620⟩,⟨(R u65 Z1695 65),(R Z7038 u74 74),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2521 57),Z3828⟩,⟨⟨(R u1 Z817 1),Z5693,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1856,Z7258,Z1856,Z1856⟩,(R (R Z2715 u84 84) u120 120),Z4332⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4703,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1129,(R Z6746 u74 74),Z1129,Z1129⟩,⟨Z2083,Z7599,Z2083,Z2083⟩,(R u62 Z3193 62)⟩,⟨⟨(R u7 Z342 7),Z5215,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 Z1427 96),(R Z6890 u74 74),(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u62 Z2364 62),Z3610⟩,⟨⟨Z651,Z5492,Z651,Z651⟩,⟨Z1746,(R Z7076 u74 74),Z1746,Z1746⟩,Z2586,Z3876⟩,⟨⟨(R u90 Z907 90),Z5733,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u117 Z1905 117),Z7308,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u62 Z2789 62),Z4392⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4959,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),Z6773,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z7691 u28 28),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,Z3333⟩,⟨⟨(R u1 Z392 1),Z5263,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 Z1510 62),Z6914,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u63 Z2404 63),Z3675⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z5549,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1764,(R Z7147 u74 74),Z1764,Z1764⟩,Z2646,Z4080⟩,⟨⟨(R u20 Z974 20),Z5777,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1951,Z7377,Z1951,Z1951⟩,(R u56 Z2888 56),Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4598 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1060,Z5855,Z1060,Z1060⟩,⟨(R u7 Z1995 7),(R Z7491 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2963 121)⟩,⟨⟨Z296,Z5005,Z296,Z296⟩,⟨(R u121 Z1276 121),Z6823,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 (R u12 Z2257 12) 44),Z7832,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,Z3456⟩,⟨⟨(R u12 Z547 12),Z5301,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u96 Z1651 96),Z6976,(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2489,Z3778⟩,⟨⟨Z754,Z5666,Z754,Z754⟩,⟨(R u44 Z1827 44),Z7209,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u56 Z2677 56),Z4224⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4654,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1102,Z6726,Z1102,Z1102⟩,⟨(R u56 Z2050 56),Z7579,(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z330 71),Z5031,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1373,Z6857,Z1373,Z1373⟩,Z2336,Z3534⟩,⟨⟨Z628,Z5467,Z628,Z628⟩,⟨Z1706,(R Z7044 u74 74),Z1706,Z1706⟩,(R u121 Z2541 121),Z3854⟩,⟨⟨(R u65 Z845 65),Z5709,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1865 u108 108),Z7267,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u117 Z2755 117),Z4342⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z4926,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u7 Z1139 7),Z6753,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),Z7637,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z362 71),Z5225,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1461,(R Z6894 u74 74),Z1461,Z1461⟩,(R u126 Z2377 126),Z3633⟩,⟨⟨Z657,(R Z5523 u107 107),Z657,Z657⟩,⟨Z1752,(R (R Z7097 u28 28) u74 74),Z1752,Z1752⟩,(R Z2607 u122 122),Z3880⟩,⟨⟨(R Z913 u84 84),Z5745,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1924,Z7320,Z1924,Z1924⟩,(R u126 (R u117 Z2806 117) 126),Z4396⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4968,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),(R Z6783 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2198 44),Z7713,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3372⟩,⟨⟨(R u65 Z428 65),Z5270,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u63 Z1566 63),Z6921,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u63 Z2420 63),Z3691⟩,⟨⟨(R u7 Z716 7),Z5559,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1791,(R Z7161 u74 74),Z1791,Z1791⟩,Z2652,Z4092⟩,⟨⟨(R u20 Z982 20),(R Z5794 u107 107),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1966,Z7387,Z1966,Z1966⟩,(R (R u56 Z2902 56) u64 64),Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4614 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1070,(R Z6061 u28 28),Z1070,Z1070⟩,⟨(R u71 Z2010 71),Z7506,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z317 7),(R Z5012 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 Z1316 90),Z6833,(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R u44 (R u12 Z2261 12) 44),Z3505⟩,⟨⟨(R u44 (R u12 Z553 12) 44),Z5424,(R u44 (R u12 Z553 12) 44),(R u44 (R u12 Z553 12) 44)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z6993 u28 28),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,(R Z2502 u108 108),Z3784⟩,⟨⟨(R u96 Z787 96),(R Z5673 u107 107),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u44 Z1835 44),(R Z7228 u28 28),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u56 (R u20 Z2685 20) 56),Z4231⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4667,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R Z6737 u74 74),Z1114,Z1114⟩,⟨Z2067,(R Z7588 u28 28),Z2067,Z2067⟩,(R (R Z3118 u108 108) u122 122)⟩,⟨⟨Z334,Z5040,Z334,Z334⟩,⟨Z1377,Z6869,Z1377,Z1377⟩,(R Z2346 u125 125),Z3579⟩,⟨⟨Z635,(R Z5475 u107 107),Z635,Z635⟩,⟨Z1734,(R Z7056 u74 74),Z1734,Z1734⟩,(R u121 Z2548 121),Z3861⟩,⟨⟨(R u65 Z853 65),Z5715,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,Z7292,Z1871,Z1871⟩,(R (R u117 Z2767 117) u125 125),Z4352⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4930,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1146 7),Z6757,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),Z7654,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z366 71),Z5233,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1473 u61 61),(R Z6899 u74 74),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u126 Z2386 126),Z3645⟩,⟨⟨Z676,Z5535,Z676,Z676⟩,⟨Z1756,(R Z7112 u74 74),Z1756,Z1756⟩,Z2613,Z3884⟩,⟨⟨Z956,Z5761,Z956,Z956⟩,⟨Z1935,(R Z7333 u28 28),Z1935,Z1935⟩,(R u126 Z2818 126),Z4404⟩⟩,⟨⟨⟨Z268,Z4972,Z268,Z268⟩,⟨(R u56 (R u20 Z1189 20) 56),Z6794,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u44 Z2245 44),(R Z7748 u28 28),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3380⟩,⟨⟨(R u12 Z453 12),(R Z5277 u107 107),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u96 Z1581 96),Z6926,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R (R Z2448 u107 107) u127 127),Z3713⟩,⟨⟨(R u7 Z723 7),Z5566,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1813 u107 107),Z7176,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2661,Z4114⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z5802 u107 107),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1973,(R Z7413 u28 28),Z1973,Z1973⟩,(R u57 Z2937 57),Z4547⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22545 ok22545)
