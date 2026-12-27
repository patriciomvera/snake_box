import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s39109 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342673) (lf 999906875724562440) (lf 90117)) (node (lf 6644097059) (lf 119856096477274) (lf 7674737338654227218470) (lf 6644097059)) (node (lf 128107132035271) (lf 9150566939844758159404) (lf 128107132035271) (lf 128107132035271)) (node (lf 129757943210180) (lf 1117018059967381604) (lf 129757943210180) (lf 129757943210180))) (node (node (lf 24740957921293) (lf 3359103) (lf 127555697999884) (lf 24740957921293)) (node (lf 130304007577741) (lf 981884780365135896) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 9150593966940080570422) (lf 7449747535) (lf 7449747535)) (node (lf 62129856929895) (lf 1130534358286712852) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10403094675) (lf 864785695783780396) (lf 828753600967917590) (lf 10403094675)) (node (lf 101717107957927) (lf 7084369465202851627036) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916741) (lf 900825485704495168) (lf 14295916741) (lf 14295916741)) (node (lf 136905775456441) (lf 138004279935018) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51129237069837) (lf 9060614202) (lf 936849888300892192) (lf 51129237069837)) (node (lf 15235326147) (lf 1026906484464451612) (lf 15235326147) (lf 15235326147)) (node (lf 15101305037) (lf 8265096220299510841420) (lf 15101305037) (lf 15101305037)) (node (lf 3522841) (lf 792716001010696200) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1204359) (lf 3408225) (lf 5534689831825006821388) (lf 1204359)) (node (lf 6912598055) (lf 1035953267681312868) (lf 1044957170749915178) (lf 6912598055)) (node (lf 99740291233317385788735498) (lf 954863182198292534) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407143526599) (lf 138004682154094) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7527046286980976582794) (lf 85770966892568) (lf 720657306655916052) (lf 7527046286980976582794)) (node (lf 909359) (lf 918839882200645656) (lf 909359) (lf 909359)) (node (lf 16040845519) (lf 105560230330426) (lf 16040845519) (lf 16040845519)) (node (lf 16040706222) (lf 1130494776270176282) (lf 16040706222) (lf 16040706222))) (node (node (lf 10537312403) (lf 100064618299446) (lf 7674728322658879438870) (lf 10537312403)) (node (lf 136352328261814) (lf 1026906483658801180) (lf 136352328261814) (lf 136352328261814)) (node (lf 2023575) (lf 9150539929242110165056) (lf 2023575) (lf 2023575)) (node (lf 2105565) (lf 1130514570432561222) (lf 2105565) (lf 2105565))) (node (node (lf 990878240020267148) (lf 105560230330379) (lf 936839987327189028) (lf 990878240020267148)) (node (lf 112713432342723) (lf 9150404810258172526636) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101321375) (lf 8486529206778466173004) (lf 15101321375) (lf 15101321375)) (node (lf 3457321) (lf 792721498568917000) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483134469) (lf 3391851) (lf 7231799293808627335180) (lf 2483134469)) (node (lf 162730942447652) (lf 9329049706) (lf 909834889216999492) (lf 162730942447652)) (node (lf 51132727140421) (lf 864791191529979958) (lf 51132727140421) (lf 51132727140421)) (node (lf 1117020816129425608) (lf 114357061681160) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1433735) (lf 125353386082328) (lf 7674593213570546450452) (lf 1433735)) (node (lf 7583703057) (lf 1026937269984591896) (lf 7583703057) (lf 7583703057)) (node (lf 101553901283135817486237712) (lf 112157300195386) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056439) (lf 1130511269347491872) (lf 2056439) (lf 2056439))) (node (node (lf 18143619768341) (lf 1026920779659116598) (lf 891797393312612378) (lf 18143619768341)) (node (lf 4362526767) (lf 7822320292945868685340) (lf 4362526767) (lf 4362526767)) (node (lf 1794139) (lf 105560633327680) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 693631310173929480) (lf 3293443) (lf 3293443))) (node (node (lf 10671579287) (lf 109960223391816) (lf 15570763812) (lf 10671579287)) (node (lf 7822338331541218279556) (lf 8265006130714777223212) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123710025113761) (lf 1008922872280514644) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195197) (lf 765703198936973320) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1677795333) (lf 3375481) (lf 765688905285795852) (lf 1677795333)) (node (lf 1417261) (lf 819749693805658136) (lf 1044943978355015748) (lf 1417261)) (node (lf 130306155323589) (lf 9150503894947532996662) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 1130514566540247052) (lf 1941613) (lf 1941613))) (node (node (lf 5436219409) (lf 1026906486276390940) (lf 6272586621870053474326) (lf 5436219409)) (node (lf 1466531) (lf 7517061144) (lf 1466531) (lf 1466531)) (node (lf 14698586323) (lf 1026943867054456890) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 1130500274633703462) (lf 8121147495) (lf 8121147495))) (node (node (lf 85232590957989897477251082) (lf 116557292929082) (lf 765699900402073632) (lf 85232590957989897477251082)) (node (lf 141300197630113) (lf 8412670146501176623132) (lf 141300197630113) (lf 141300197630113)) (node (lf 1810525) (lf 8412697192288196706376) (lf 1810525) (lf 1810525)) (node (lf 3162383) (lf 81366276538376) (lf 3162383) (lf 3162383))) (node (node (lf 106113677910173) (lf 1008922871206674443) (lf 828759099599880230) (lf 106113677910173)) (node (lf 13893165251) (lf 8486421102795223040044) (lf 13893165251) (lf 13893165251)) (node (lf 15369789635) (lf 1026940569324912730) (lf 15369789635) (lf 15369789635)) (node (lf 3227975) (lf 101166881308680) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286731) (lf 3490133) (lf 936857579513495560) (lf 286731)) (node (lf 12013854883) (lf 1026943867054456839) (lf 1044949473899970598) (lf 12013854883)) (node (lf 15638012101) (lf 1008900882047959084) (lf 15638012101) (lf 15638012101)) (node (lf 61029808136231) (lf 1117019159479058534) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 42334217805837) (lf 3473791) (lf 1044946173620207628) (lf 42334217805837)) (node (lf 129753983303820) (lf 105557411708952) (lf 129753983303820) (lf 129753983303820)) (node (lf 6375989319) (lf 1035927977370370102) (lf 6375989319) (lf 6375989319)) (node (lf 7584211047) (lf 1130494776001740822) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013723795) (lf 954857688331354156) (lf 1044926383081701398) (lf 12013723795)) (node (lf 135802102669463) (lf 8043600157037493141532) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832803989) (lf 8043699256020504772672) (lf 14832803989) (lf 14832803989)) (node (lf 16712016057) (lf 1130514568956166192) (lf 16712016057) (lf 16712016057))) (node (node (lf 85837127663781805736280084) (lf 136348502523962) (lf 7674728328156437577760) (lf 85837127663781805736280084)) (node (lf 15235375299) (lf 1116978477548830748) (lf 15235375299) (lf 15235375299)) (node (lf 14832738461) (lf 954875278705459276) (lf 14832738461) (lf 14832738461)) (node (lf 3326235) (lf 936831191234035720) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335435) (lf 3539297) (lf 6124985642184786214924) (lf 1335435)) (node (lf 100617059360931) (lf 125351842578443) (lf 1071957878195994672) (lf 100617059360931)) (node (lf 8043708269824413548682) (lf 1035927976698921014) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407143297191) (lf 137998775795720) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647185) (lf 100064886702104) (lf 7305631310497920057364) (lf 647185)) (node (lf 11745452199) (lf 1026926274868150296) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412361) (lf 954873077803057210) (lf 53331750412361) (lf 53331750412361)) (node (lf 1657386792662171728) (lf 138001058578458) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14295408773) (lf 864791188308672523) (lf 8191246163922941165590) (lf 14295408773)) (node (lf 3959840811) (lf 1116978477548388380) (lf 3959840811) (lf 3959840811)) (node (lf 14966907031) (lf 981890279399964736) (lf 14966907031) (lf 14966907031)) (node (lf 974943) (lf 1130534361642156102) (lf 974943) (lf 974943))) (node (node (lf 2214846487) (lf 1116998269764829248) (lf 101166478606372) (lf 2214846487)) (node (lf 125907840311491) (lf 954857684640153644) (lf 125907840311491) (lf 125907840311491)) (node (lf 1843297) (lf 1035940071998275660) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 936836688792256520) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3539307) (lf 693631310845132812) (lf 10000375941)) (node (lf 58827026571307) (lf 774704900767711256) (lf 1071964475802632260) (lf 58827026571307)) (node (lf 100344827939109294114947140) (lf 8043681236124437119030) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136355080093896) (lf 138004682096648) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1695919) (lf 136348502523928) (lf 936849887495585812) (lf 1695919)) (node (lf 106114751766673) (lf 1026940568519524376) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556937) (lf 1008922871206674490) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056419) (lf 1130525562998865952) (lf 2056419) (lf 2056419))) (node (node (lf 1261025489527685140) (lf 100062672109579) (lf 7453232287984164061210) (lf 1261025489527685140)) (node (lf 483359) (lf 900805694495195164) (lf 483359) (lf 483359)) (node (lf 52232909840411) (lf 8043699260418551283784) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 765688905285599240) (lf 3482023) (lf 3482023))) (node (node (lf 1318945) (lf 981896878281670732) (lf 127556502716452) (lf 1318945)) (node (lf 8412670172896167501956) (lf 864785693971841068) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15101206689) (lf 9150611997831264501844) (lf 15101206689) (lf 15101206689)) (node (lf 3309887) (lf 936839987327189000) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4899151881) (lf 3473785) (lf 828753600296828940) (lf 4899151881)) (node (lf 59926672416811) (lf 918828887084204056) (lf 1044949475913236548) (lf 59926672416811)) (node (lf 121509793800333) (lf 954863183674900534) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315742765) (lf 1130485979774369812) (lf 7315742765) (lf 7315742765))) (node (node (lf 11879587985) (lf 85771236016156) (lf 828750302432985110) (lf 11879587985)) (node (lf 12416606357) (lf 7084324429206577840156) (lf 12416606357) (lf 12416606357)) (node (lf 1728707) (lf 1117015860944044090) (lf 1728707) (lf 1728707)) (node (lf 7986798647) (lf 1130517866820010022) (lf 7986798647) (lf 7986798647))) (node (node (lf 120407060603027) (lf 119856096297018) (lf 828753601639006240) (lf 120407060603027)) (node (lf 140750441808032) (lf 9150539909450900865052) (lf 140750441808032) (lf 140750441808032)) (node (lf 6241869853) (lf 1008916274808094792) (lf 6241869853) (lf 6241869853)) (node (lf 3293455) (lf 882786895388639240) (lf 3293455) (lf 3293455))) (node (node (lf 123708011454621) (lf 1035944471588290644) (lf 8781442903887011250214) (lf 123708011454621)) (node (lf 1646665) (lf 8043735273822407524396) (lf 1646665) (lf 1646665)) (node (lf 1035953273856082082) (lf 119854284488794) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457353) (lf 999895880608120840) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548899) (lf 3473755) (lf 936859778536783880) (lf 548899)) (node (lf 1017911383730471075) (lf 1035951066443415563) (lf 1044931881982099498) (lf 1017911383730471075)) (node (lf 58829174317131) (lf 1035922479409578028) (lf 58829174317131) (lf 58829174317131)) (node (lf 128108608643271) (lf 137999045009434) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 81000834017453136196747268) (lf 100064618266635) (lf 7305586274501646270484) (lf 81000834017453136196747268)) (node (lf 3288719399) (lf 119852807700504) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 1116992771199991862) (lf 14027448519) (lf 14027448519)) (node (lf 7584210991) (lf 1130511268676403222) (lf 7584210991) (lf 7584210991))) (node (node (lf 7748434236364146507923) (lf 1035922479140667399) (lf 7674638250666331865110) (lf 7748434236364146507923)) (node (lf 1107986675685277846) (lf 819740901605031964) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1827027) (lf 918839884616663104) (lf 1827027) (lf 1827027)) (node (lf 893021) (lf 138004279984176) (lf 893021) (lf 893021))) (node (node (lf 88521223397525) (lf 918839886160166976) (lf 8191246169420499304480) (lf 88521223397525)) (node (lf 46734412161093) (lf 7527091331768779194412) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338127) (lf 981896876067078220) (lf 6510338127) (lf 6510338127)) (node (lf 3522845) (lf 765696601867108360) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597603) (lf 3457381) (lf 7231790286609372577804) (lf 1597603)) (node (lf 1035923583015338118) (lf 126453166194790) (lf 8781532981377116962864) (lf 1035923583015338118)) (node (lf 981897982089117834) (lf 7379562420672666271798) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8781695141208057757862) (lf 137999849668616) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1187975) (lf 9328607256) (lf 747678904554389524) (lf 1187975)) (node (lf 1450033) (lf 1116998268757737496) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 109958276907066) (lf 62127843418185) (lf 62127843418185)) (node (lf 1657386792527724592) (lf 1130517866014703642) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 30238650343447) (lf 918834388602028086) (lf 1044957169407737878) (lf 30238650343447)) (node (lf 4094124077) (lf 8043645193033766928412) (lf 4094124077) (lf 4094124077)) (node (lf 2040021) (lf 1008911876761583680) (lf 2040021) (lf 2040021)) (node (lf 17249018049) (lf 1130525566220091472) (lf 17249018049) (lf 17249018049))) (node (node (lf 253979) (lf 918844284475113544) (lf 882802288551657508) (lf 253979)) (node (lf 125908377215173) (lf 1035922479140782124) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457348688) (lf 8265123246295321624660) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522861) (lf 93461307228168) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1105927) (lf 3441009) (lf 7305604284502109274124) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 918820090991050776) (lf 127556637884486) (lf 90067113590792198824411146)) (node (lf 114912724082885) (lf 900819988549009462) (lf 114912724082885) (lf 114912724082885)) (node (lf 59930565173291) (lf 1130491476795719692) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 2214731789) (lf 819740903416971292) (lf 1044942875622146068) (lf 2214731789)) (node (lf 864788446912544912) (lf 1035951066443415576) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 941365585509941392) (lf 116555749425210) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1859763) (lf 138000520839204) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 1116992772206690358) (lf 7305703371390492999706) (lf 1269787)) (node (lf 1581121) (lf 8265060165114212745244) (lf 1581121) (lf 1581121)) (node (lf 12765570287955624935450) (lf 918844282260521032) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3227913) (lf 891789696731021320) (lf 3227913) (lf 3227913))) (node (node (lf 53328528777241) (lf 1035940071326973963) (lf 127556636950564) (lf 53328528777241)) (node (lf 12027628456416746422278) (lf 8412616112101741101100) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 6913040483) (lf 116555749605460) (lf 6913040483) (lf 6913040483)) (node (lf 3506497) (lf 792726996127137800) (lf 3506497) (lf 3506497)))) (node (node (node (lf 221195) (lf 3219847) (lf 1044928581433901068) (lf 221195)) (node (lf 26941055082509) (lf 1026915279751708696) (lf 1044949476047454278) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 8412697182392592056374) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693645) (lf 1130496974890811412) (lf 7315693645) (lf 7315693645))) (node (node (lf 1204243) (lf 819749693805658123) (lf 8191075027137100775446) (lf 1204243)) (node (lf 1507476) (lf 8043555121041219354652) (lf 1507476) (lf 1507476)) (node (lf 1744981) (lf 1117018059967332410) (lf 1744981) (lf 1744981)) (node (lf 2023655) (lf 1130534359494672422) (lf 2023655) (lf 2023655))) (node (node (lf 981870491076804746) (lf 125353654517818) (lf 1044926383752790048) (lf 981870491076804746)) (node (lf 5033730115) (lf 981870488190664732) (lf 5033730115) (lf 5033730115)) (node (lf 6241820749) (lf 9150611991234194735176) (lf 6241820749) (lf 6241820749)) (node (lf 3211543) (lf 999880487445102600) (lf 3211543) (lf 3211543))) (node (node (lf 1008911880453079196) (lf 116557561593940) (lf 936849888703545382) (lf 1008911880453079196)) (node (lf 44535120437257) (lf 954857686116761644) (lf 44535120437257) (lf 44535120437257)) (node (lf 13134604257418382180388) (lf 1026943867859796064) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3244363) (lf 108863999754248) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204357) (lf 3277151) (lf 127557308121096) (lf 1204357)) (node (lf 1368103) (lf 123154631311456) (lf 936849888971980842) (lf 1368103)) (node (lf 58829979607107) (lf 1116987273641852972) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407277777063) (lf 138001997799494) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112711552966797) (lf 126452897726475) (lf 5903651739295679725588) (lf 112711552966797)) (node (lf 385067) (lf 7114014744) (lf 385067) (lf 385067)) (node (lf 14966972619) (lf 981890277923356730) (lf 14966972619) (lf 14966972619)) (node (lf 7449927759) (lf 1130525562327777302) (lf 7449927759) (lf 7449927759))) (node (node (lf 46730922074117) (lf 94567328989228) (lf 936849887629803542) (lf 46730922074117)) (node (lf 12953526455) (lf 918820090991296540) (lf 12953526455) (lf 12953526455)) (node (lf 2023647) (lf 8412670166292385923136) (lf 2023647) (lf 2023647)) (node (lf 2105595) (lf 1130512371275055172) (lf 2105595) (lf 2105595))) (node (node (lf 121506840682645) (lf 1026926274868150279) (lf 1044957170078826528) (lf 121506840682645)) (node (lf 55531042021381) (lf 8412535047308448284716) (lf 55531042021381) (lf 55531042021381)) (node (lf 12913153249393756454942) (lf 8486511192379956658252) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277089) (lf 127553683800072) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409359877) (lf 3408231) (lf 8191020978444014092300) (lf 1409359877)) (node (lf 3288653861) (lf 1117019160485757030) (lf 1044946176036126768) (lf 3288653861)) (node (lf 44535388921869) (lf 8265006136212335362102) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835916005) (lf 138001863180296) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1302667) (lf 112159246352408) (lf 999880487445233684) (lf 1302667)) (node (lf 4362477613) (lf 1008918473160097816) (lf 4362477613) (lf 4362477613)) (node (lf 53331750363153) (lf 981896874993221690) (lf 53331750363153) (lf 53331750363153)) (node (lf 974931) (lf 137999446999072) (lf 974931) (lf 974931))) (node (node (lf 10256632915856606773254) (lf 981884783385329718) (lf 828750302701420570) (lf 10256632915856606773254)) (node (lf 4094009373) (lf 864776897476165660) (lf 4094009373) (lf 4094009373)) (node (lf 15101239497) (lf 1026926275673751616) (lf 15101239497) (lf 15101239497)) (node (lf 3195139) (lf 1130534363252768862) (lf 3195139) (lf 3195139))) (node (node (lf 778271) (lf 1026930675263766600) (lf 999895880608120868) (lf 778271)) (node (lf 117111747289221) (lf 7379562415175108132908) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101321437) (lf 9150566961834990714964) (lf 15101321437) (lf 15101321437)) (node (lf 3359035) (lf 108856349065224) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 3359091) (lf 828750301761896460) (lf 581639)) (node (lf 783720904639398026) (lf 1035913683047514136) (lf 127557308973136) (lf 783720904639398026)) (node (lf 121509793849541) (lf 8265060179407863906358) (lf 121509793849541) (lf 121509793849541)) (node (lf 13355938164705535475786) (lf 792710508083281932) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 3288473609) (lf 918820095219302428) (lf 7674755343157132083220) (lf 3288473609)) (node (lf 3959873587) (lf 1035953265466703896) (lf 3959873587) (lf 3959873587)) (node (lf 6107603027) (lf 1035947767908483130) (lf 6107603027) (lf 6107603027)) (node (lf 958565) (lf 138002668584996) (lf 958565) (lf 958565))) (node (node (lf 50031738740763) (lf 105557411708939) (lf 7674728324857902694426) (lf 50031738740763)) (node (lf 1441187618913386528) (lf 918820093407363100) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 9224371956933029675210) (lf 8412670170690432434248) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244301) (lf 127552744161288) (lf 3244301) (lf 3244301))) (node (node (lf 53330676293657) (lf 1117004865827602443) (lf 130857453862948) (lf 53330676293657)) (node (lf 12027736546106338197510) (lf 7822338316140471222316) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181492323) (lf 1008926170412744794) (lf 7181492323) (lf 7181492323)) (node (lf 3195205) (lf 936842186350477320) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1269899) (lf 3441021) (lf 882806691430170636) (lf 1269899)) (node (lf 90673421238059478307602444) (lf 100059450884120) (lf 1044957172897398858) (lf 90673421238059478307602444)) (node (lf 1695823) (lf 8412724203990356328502) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 1130512368053829652) (lf 15906676909) (lf 15906676909))) (node (node (lf 5570224147) (lf 94567328596012) (lf 101165136379926) (lf 5570224147)) (node (lf 3691307031) (lf 774704904928591900) (lf 3691307031) (lf 3691307031)) (node (lf 12544308438262509879316) (lf 7517061178) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 206716307161204) (lf 1130512369530224682) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 18143888236557) (lf 9060565050) (lf 7305703374689027883040) (lf 18143888236557)) (node (lf 6644359235) (lf 1008892085552283676) (lf 6644359235) (lf 6644359235)) (node (lf 14832853205) (lf 109958679838792) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 720658405899026440) (lf 3326231) (lf 3326231))) (node (node (lf 2617548835) (lf 1035947770123173978) (lf 7305793449980110340134) (lf 2617548835)) (node (lf 114912455614661) (lf 8412697176895033917484) (lf 114912455614661) (lf 114912455614661)) (node (lf 1062977070778040516) (lf 123152819372128) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3457357) (lf 130854232637448) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 127556502716424) (lf 155653)) (node (lf 3422904355) (lf 1117012562409111559) (lf 8191246172719034187814) (lf 3422904355)) (node (lf 15638012103) (lf 8412724198492798189612) (lf 15638012103) (lf 15638012103)) (node (lf 1892455) (lf 1117018059967430756) (lf 1892455) (lf 1892455))) (node (node (lf 42333143965709) (lf 3383707) (lf 7674728317161321299980) (lf 42333143965709)) (node (lf 96768634470540) (lf 100062672109592) (lf 96768634470540) (lf 96768634470540)) (node (lf 5302214727) (lf 1026920777712959542) (lf 5302214727) (lf 5302214727)) (node (lf 7584211051) (lf 1130488178931875862) (lf 7584211051) (lf 7584211051))) (node (node (lf 12013707411) (lf 900814492534374444) (lf 7231871356900223533078) (lf 12013707411)) (node (lf 101717107957911) (lf 7379517370382741323804) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916693) (lf 900825486107148352) (lf 14295916693) (lf 14295916693)) (node (lf 16712130745) (lf 1130534359763107882) (lf 16712130745) (lf 16712130745))) (node (node (lf 18143888187405) (lf 7516667915) (lf 127555698163744) (lf 18143888187405)) (node (lf 13624729795) (lf 1035913683316555804) (lf 13624729795) (lf 13624729795)) (node (lf 15101304989) (lf 8412670172889455689804) (lf 15101304989) (lf 15101304989)) (node (lf 3195163) (lf 101165136265224) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335431) (lf 3440993) (lf 5682263784414951669772) (lf 1335431)) (node (lf 6912663591) (lf 1035953265466703883) (lf 882806693846089776) (lf 6912663591)) (node (lf 113813212455107) (lf 981884780365168694) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407143526567) (lf 137998104625160) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7527046286980775231620) (lf 94560952975367) (lf 6125039689778361270292) (lf 7527046286980775231620)) (node (lf 11879702699) (lf 954868679756480536) (lf 11879702699) (lf 11879702699)) (node (lf 8781650092566125297862) (lf 105560632983610) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131407076245678) (lf 765696606900404250) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14295408787) (lf 100059450884107) (lf 8191237156723686408214) (lf 14295408787)) (node (lf 4094124075) (lf 1035913683047759900) (lf 4094124075) (lf 4094124075)) (node (lf 14967005383) (lf 8265123235300205346880) (lf 14967005383) (lf 14967005383)) (node (lf 1941725) (lf 1130517868967493702) (lf 1941725) (lf 1941725))) (node (node (lf 990879889489035404) (lf 105562176880704) (lf 127554489204772) (lf 990879889489035404)) (node (lf 117111478853827) (lf 864785690750566444) (lf 117111478853827) (lf 117111478853827)) (node (lf 14967070927) (lf 1026932872340865100) (lf 14967070927) (lf 14967070927)) (node (lf 3195179) (lf 101165807435784) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3441003) (lf 7453160222693544607756) (lf 4630618117)) (node (lf 162730942447624) (lf 136347495776267) (lf 936856486981271620) (lf 162730942447624)) (node (lf 59928820162629) (lf 9150449851752004452406) (lf 59928820162629) (lf 59928820162629)) (node (lf 136355080093924) (lf 138002668584968) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1695879) (lf 126452897726488) (lf 8191102047635353419796) (lf 1695879)) (node (lf 62126769446929) (lf 116555346771992) (lf 62126769446929) (lf 62126769446929)) (node (lf 101553901350691461298487312) (lf 112157702848570) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023651) (lf 1130512368859136032) (lf 2023651) (lf 2023651))) (node (node (lf 13745439023113) (lf 1026920779927552054) (lf 6272640667264605274138) (lf 13745439023113)) (node (lf 532535) (lf 8043681221830785957916) (lf 532535) (lf 532535)) (node (lf 52233044189259) (lf 1116998268758081600) (lf 52233044189259) (lf 52233044189259)) (node (lf 3318163) (lf 720652908340805640) (lf 3318163) (lf 3318163))) (node (node (lf 14966579355) (lf 1117002667811340360) (lf 130854232637476) (lf 14966579355)) (node (lf 8412634141899923931268) (lf 8412580083304722071596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101305041) (lf 9150593983432754987092) (lf 15101305041) (lf 15101305041)) (node (lf 3309885) (lf 101166210138120) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1677860873) (lf 3408249) (lf 792710503452672012) (lf 1677860873)) (node (lf 26941055131685) (lf 94561892663320) (lf 7674755369545411149892) (lf 26941055131685)) (node (lf 114912724033677) (lf 8043735279319965663286) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194667) (lf 1130517865075179532) (lf 7584194667) (lf 7584194667))) (node (node (lf 10805715085) (lf 1035913683047514123) (lf 7231817313704694988822) (lf 10805715085)) (node (lf 1466515) (lf 136347495776280) (lf 1466515) (lf 1466515)) (node (lf 14295916739) (lf 1035951066443415610) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 1130511269750145062) (lf 8121147447) (lf 8121147447))) (node (node (lf 85232590957988797898440714) (lf 116557561364538) (lf 891800691847495712) (lf 85232590957988797898440714)) (node (lf 106115221553312) (lf 8486457122796149047324) (lf 106115221553312) (lf 106115221553312)) (node (lf 6510321755) (lf 981894677043822664) (lf 6510321755) (lf 6510321755)) (node (lf 3211535) (lf 747678904554258440) (lf 3211535) (lf 3211535))) (node (node (lf 123705863954589) (lf 1008922874092453972) (lf 7305703377987562766374) (lf 123705863954589)) (node (lf 15503777987) (lf 918828889097732140) (lf 15503777987) (lf 15503777987)) (node (lf 15369789603) (lf 9150612001129799385178) (lf 15369789603) (lf 15369789603)) (node (lf 3260743) (lf 882802288551657480) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548875) (lf 3539285) (lf 999907975236206600) (lf 548875)) (node (lf 15235080355) (lf 1026943869403299936) (lf 1044957170481479718) (lf 15235080355)) (node (lf 15638077641) (lf 9150593961442522431532) (lf 15638077641) (lf 15638077641)) (node (lf 13208400242012121219142) (lf 136347495825514) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 80999653353768227677749252) (lf 3506559) (lf 1044949472155140108) (lf 80999653353768227677749252)) (node (lf 129754184654988) (lf 109955995090968) (lf 129754184654988) (lf 129754184654988)) (node (lf 7449731143) (lf 9150620988537844842550) (lf 7449731143) (lf 7449731143)) (node (lf 62129856897103) (lf 1130496975025029142) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14161207443) (lf 981879286095626284) (lf 7453250300183650320406) (lf 14161207443)) (node (lf 135801968320663) (lf 8264961085922410414108) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295802005) (lf 8265060184905422045248) (lf 14295802005) (lf 14295802005)) (node (lf 1153058410315186360) (lf 936845487368699952) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 85837127663781805736280076) (lf 136347495383051) (lf 8191237162221244547104) (lf 85837127663781805736280076)) (node (lf 8338874188302428700867) (lf 819749694074175532) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1826911) (lf 9150539935839179931724) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 999881586956746760) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597579) (lf 3375461) (lf 6272559594774731063308) (lf 1597579)) (node (lf 127005875298467) (lf 125353654616164) (lf 7305793455477668479024) (lf 127005875298467)) (node (lf 927853687049044106) (lf 100062672142390) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 135805189808295) (lf 137999044263944) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647215) (lf 3892510727) (lf 7453205263087864905748) (lf 647215)) (node (lf 16040452267) (lf 1035933474257109016) (lf 16040452267) (lf 16040452267)) (node (lf 62127843434569) (lf 981894675969933370) (lf 62127843434569) (lf 62127843434569)) (node (lf 1657386792662171696) (lf 1130511268944838682) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 954848892909928580) (lf 864791193341919286) (lf 1044943975268007958) (lf 954848892909928580)) (node (lf 3959775259) (lf 7379562406379015110684) (lf 3959775259) (lf 3959775259)) (node (lf 1108007568218308758) (lf 9150566950839874437184) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 909407) (lf 1130517869235929162) (lf 909407) (lf 909407))) (node (node (lf 270367) (lf 1116998268757737483) (lf 936842186350477348) (lf 270367)) (node (lf 125908377182403) (lf 981879282807029804) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690051153) (lf 112157703094348) (lf 53332690051153) (lf 53332690051153)) (node (lf 3375405) (lf 999887084514967560) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 6125012663782550487052) (lf 13221601413)) (node (lf 58827831877675) (lf 85765799510040) (lf 909835988728627270) (lf 58827831877675)) (node (lf 100344827939109294114947084) (lf 8265042165009354391606) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136355080077512) (lf 1130484879725854732) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 7600842271574581133446) (lf 136347495104523) (lf 1071957876316946452) (lf 7600842271574581133446)) (node (lf 864788446912544912) (lf 119853881704472) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085556881) (lf 1026937269984591930) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056403) (lf 1130534359092019232) (lf 2056403) (lf 2056403))) (node (node (lf 1261021641035644936) (lf 100064887128118) (lf 6494019610548032061466) (lf 1261021641035644936)) (node (lf 450607) (lf 9150485866255372320796) (lf 450607) (lf 450607)) (node (lf 50033349713947) (lf 8265060189303468556360) (lf 50033349713947) (lf 50033349713947)) (node (lf 3514795) (lf 792710503452475400) (lf 3514795) (lf 3514795))) (node (node (lf 35736342749209) (lf 1008918475777507404) (lf 909835981346619428) (lf 35736342749209)) (node (lf 1630279) (lf 9150449846254446313516) (lf 1630279) (lf 1630279)) (node (lf 17248821409) (lf 1035944469642133588) (lf 17248821409) (lf 17248821409)) (node (lf 3350935) (lf 999890383049900040) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760533807327459983364) (lf 3506553) (lf 7453232280287582666764) (lf 79791760533807327459983364)) (node (lf 24741897609229) (lf 954857684640038936) (lf 1044957172494745668) (lf 24741897609229)) (node (lf 130305886822541) (lf 954863184077553718) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194661) (lf 1130488178797658132) (lf 7584194661) (lf 7584194661))) (node (node (lf 14027071633) (lf 1116978478555529244) (lf 7231844335302459260950) (lf 14027071633)) (node (lf 1507506) (lf 7379472334386467536924) (lf 1507506) (lf 1507506)) (node (lf 1728659) (lf 1035953265466703930) (lf 1728659) (lf 1728659)) (node (lf 16712130791) (lf 1130525563401519142) (lf 16712130791) (lf 16712130791))) (node (node (lf 711654513434574986) (lf 123154631229498) (lf 7231871362397781671968) (lf 711654513434574986)) (node (lf 1153027619828400288) (lf 8265123215508996046876) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6510321749) (lf 9150593976835685220424) (lf 6510321749) (lf 6510321749)) (node (lf 3326223) (lf 891794094777597960) (lf 3326223) (lf 3326223))) (node (node (lf 123708011454609) (lf 1035944469373550603) (lf 882806693175001126) (lf 123708011454609)) (node (lf 44535120453701) (lf 8265096202707324796972) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 1117012562409242714) (lf 1876069) (lf 1876069)) (node (lf 3490121) (lf 127555160375304) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 999910174259494920) (lf 77978150488493595035746308)) (node (lf 6778298403) (lf 123152416636935) (lf 882806693443436586) (lf 6778298403)) (node (lf 50032947060803) (lf 1035922479812231212) (lf 50032947060803) (lf 50032947060803)) (node (lf 128108608643239) (lf 16845283364) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 112710479126669) (lf 9060171787) (lf 7674521155976508391444) (lf 112710479126669)) (node (lf 401455) (lf 123151745237016) (lf 401455) (lf 401455)) (node (lf 14966989007) (lf 900825483422728250) (lf 14966989007) (lf 14966989007)) (node (lf 7449960551) (lf 1130512368188047382) (lf 7449960551) (lf 7449960551))) (node (node (lf 1220629) (lf 1035922479140667403) (lf 8781442895090918227990) (lf 1220629)) (node (lf 9076626847213796245654) (lf 9150404801462079504412) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728711) (lf 9150503900445091135552) (lf 1728711) (lf 1728711)) (node (lf 892989) (lf 1130534360165761072) (lf 892989) (lf 892989))) (node (node (lf 88521223397517) (lf 954868683447631936) (lf 1044943975939096608) (lf 88521223397517)) (node (lf 55530505183301) (lf 7822239236948668891180) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510338079) (lf 981896876469731404) (lf 6510338079) (lf 6510338079)) (node (lf 3178785) (lf 792718200033984520) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7158066364012550996100) (lf 3506533) (lf 7305577262904345001996) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 126452897808486) (lf 7674737344151785357360) (lf 1035927981061849222)) (node (lf 1679437) (lf 7527136373262611120182) (lf 1679437) (lf 1679437)) (node (lf 9076843046387410583718) (lf 138000118136840) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1302673) (lf 105557411430407) (lf 792714901499183124) (lf 1302673)) (node (lf 4362477615) (lf 954873077803057176) (lf 4362477615) (lf 4362477615)) (node (lf 62128917192781) (lf 109958679560250) (lf 62128917192781) (lf 62128917192781)) (node (lf 974965) (lf 1130525562596212762) (lf 974965) (lf 974965))) (node (node (lf 84022336846697872777953286) (lf 918834388870463542) (lf 720660605190799386) (lf 84022336846697872777953286)) (node (lf 4094124061) (lf 8265006121918684200988) (lf 4094124061) (lf 4094124061)) (node (lf 1843401) (lf 1008911877164236864) (lf 1843401) (lf 1843401)) (node (lf 17248821441) (lf 138004280246352) (lf 17248821441) (lf 17248821441))) (node (node (lf 6375596059) (lf 954873081225707592) (lf 891809487940616228) (lf 6375596059)) (node (lf 117111478853765) (lf 94565114003500) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457348640) (lf 8412697198885266473044) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3309873) (lf 96760244764680) (lf 3309873) (lf 3309873)))) (node (node (node (lf 73735) (lf 3457393) (lf 720652908609404940) (lf 73735)) (node (lf 90068884478223274941366282) (lf 954848888546885656) (lf 936859785516154954) (lf 90068884478223274941366282)) (node (lf 121510062301387) (lf 9150485880549023481910) (lf 121510062301387) (lf 121510062301387)) (node (lf 59930564976683) (lf 137998104821772) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 3288473613) (lf 85770967138332) (lf 7674737328758622568468) (lf 3288473613)) (node (lf 105564995960976) (lf 123152416636952) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229322158224) (lf 1117009263874179130) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1728691) (lf 16845832228) (lf 1728691) (lf 1728691))) (node (node (lf 50029859676187) (lf 1116992771199516683) (lf 891813891624452122) (lf 50029859676187)) (node (lf 4362575921) (lf 8412634117704157593628) (lf 4362575921) (lf 4362575921)) (node (lf 12765561280206010400794) (lf 9150503904843137646664) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3260681) (lf 909804095508938760) (lf 3260681) (lf 3260681))) (node (node (lf 53330676293661) (lf 112159515033676) (lf 999913472794427428) (lf 53330676293661)) (node (lf 98531217785703672605851654) (lf 900814490588217388) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181475939) (lf 1117009263874359380) (lf 7181475939) (lf 7181475939)) (node (lf 3522881) (lf 101166478606344) (lf 3522881) (lf 3522881)))) (node (node (node (lf 352267) (lf 3375485) (lf 828759097855049740) (lf 352267)) (node (lf 90673421238059478307651620) (lf 94565113888792) (lf 1044957172628963398) (lf 90673421238059478307651620)) (node (lf 8707854109071898132620) (lf 981884781439172662) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693613) (lf 1130500273425743892) (lf 7315693613) (lf 7315693613))) (node (node (lf 1543675923) (lf 819749699509993516) (lf 1044923084546768918) (lf 1543675923)) (node (lf 1499191) (lf 8264916049926136627228) (lf 1499191) (lf 1499191)) (node (lf 51132995625029) (lf 126450951569466) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781943) (lf 1130500274902138922) (lf 16577781943) (lf 16577781943))) (node (node (lf 981871590588432522) (lf 126452897726522) (lf 8781397864592202580000) (lf 981871590588432522)) (node (lf 5570601027) (lf 9150566931048665137180) (lf 5570601027) (lf 5570601027)) (node (lf 6241820701) (lf 1035937872572366920) (lf 6241820701) (lf 6241820701)) (node (lf 3227927) (lf 127553281097736) (lf 3227927) (lf 3227927))) (node (node (lf 1008911880453079184) (lf 1117009264881107028) (lf 999900283486847014) (lf 1008911880453079184)) (node (lf 1477224663142154308) (lf 954857686519414828) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 130307766132963) (lf 9150612004428334268512) (lf 130307766132963) (lf 130307766132963)) (node (lf 3342667) (lf 114361557975048) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1071971067906097160) (lf 1335429)) (node (lf 3691307043) (lf 123154362925152) (lf 127555698245674) (lf 3691307043)) (node (lf 99739700883462732043010058) (lf 864791188308705334) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805324288199) (lf 138002266234954) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 6346382602072256233604) (lf 9060565003) (lf 693635708891643924) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 7516667928) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 1008911876090232890) (lf 16040714443) (lf 16040714443)) (node (lf 16040902862) (lf 1130534358420930582) (lf 16040902862) (lf 16040902862))) (node (node (lf 10182728842672787832836) (lf 94567329038380) (lf 127555698081814) (lf 10182728842672787832836)) (node (lf 16711622839) (lf 954848888547131420) (lf 16711622839) (lf 16711622839)) (node (lf 1826967) (lf 8486457142587358347328) (lf 1826967) (lf 1826967)) (node (lf 2056429) (lf 1130517868833275972) (lf 2056429) (lf 2056429))) (node (node (lf 720662262378037388) (lf 1035933476472012864) (lf 765703198936973348) (lf 720662262378037388)) (node (lf 97926090784102505085681668) (lf 8486322023603420708908) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321435) (lf 1008918473831350348) (lf 15101321435) (lf 15101321435)) (node (lf 3227943) (lf 87963346403336) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483101701) (lf 3424615) (lf 1044916486805815308) (lf 2483101701)) (node (lf 2617548809) (lf 1117019159478976523) (lf 1044949474571059248) (lf 2617548809)) (node (lf 51132458688581) (lf 8412580088802280210486) (lf 51132458688581) (lf 51132458688581)) (node (lf 128108608659657) (lf 138001997414408) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1433739) (lf 116557292929048) (lf 6494001592850987663380) (lf 1433739)) (node (lf 7583703085) (lf 1026932871938015256) (lf 7583703085) (lf 7583703085)) (node (lf 62127843385361) (lf 1008918473160097850) (lf 62127843385361) (lf 62127843385361)) (node (lf 811091) (lf 1130494776672829472) (lf 811091) (lf 811091))) (node (node (lf 12282159251) (lf 981884783653765174) (lf 7305631313796454940698) (lf 12282159251)) (node (lf 11658630518499585654812) (lf 864776897878818844) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 16711950549) (lf 9150611986836148224064) (lf 16711950549) (lf 16711950549)) (node (lf 3227907) (lf 138004683096174) (lf 3227907) (lf 3227907))) (node (node (lf 10805829787) (lf 1035937874518523976) (lf 127555160375332) (lf 10805829787)) (node (lf 125907840311429) (lf 7527136367765052981292) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101321425) (lf 8412724220483030745172) (lf 15101321425) (lf 15101321425)) (node (lf 3391803) (lf 114354578292744) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1237127) (lf 3391859) (lf 7305631306099873546252) (lf 1237127)) (node (lf 95669055742090) (lf 85769020735512) (lf 1071971072872398928) (lf 95669055742090)) (node (lf 130305886871749) (lf 8412634131997808754742) (lf 130305886871749) (lf 130305886871749)) (node (lf 13355938164705535475754) (lf 1130500272888872972) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 5435957257) (lf 954848891969896476) (lf 1044949472692011028) (lf 5435957257)) (node (lf 3959840803) (lf 125351439925272) (lf 3959840803) (lf 3959840803)) (node (lf 5704933443) (lf 119853881704506) (lf 5704933443) (lf 5704933443)) (node (lf 958549) (lf 138003608223780) (lf 958549) (lf 958549))) (node (node (lf 50031738707987) (lf 112155286781959) (lf 1044942876024799258) (lf 50031738707987)) (node (lf 106115288670369) (lf 9150503880653881835548) (lf 106115288670369) (lf 106115288670369)) (node (lf 9224371956933029675162) (lf 8486457146985404858440) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260685) (lf 675621309442588680) (lf 3260685) (lf 3260685))) (node (node (lf 87045020344130017658339344) (lf 981901276059746388) (lf 6494019617145101828134) (lf 87045020344130017658339344)) (node (lf 13490512067) (lf 8043699245025388494892) (lf 13490512067) (lf 13490512067)) (node (lf 7181459523) (lf 1008926170815397978) (lf 7181459523) (lf 7181459523)) (node (lf 3227973) (lf 999892582073188360) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1400971) (lf 3473789) (lf 891813890684928012) (lf 1400971)) (node (lf 97318390292621) (lf 864791188308672536) (lf 1044957173300052048) (lf 97318390292621)) (node (lf 5436465227) (lf 8486511180285328752694) (lf 5436465227) (lf 5436465227)) (node (lf 15906480301) (lf 1130514567077117972) (lf 15906480301) (lf 15906480301))) (node (node (lf 3422773267) (lf 864785690750451719) (lf 882787994900398102) (lf 3422773267)) (node (lf 7986405415) (lf 774704905331245084) (lf 7986405415) (lf 7986405415)) (node (lf 12544308434414017740820) (lf 136347495776314) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 206716307161204) (lf 1130514568553513002) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 33537319477275) (lf 7114014731) (lf 7674638256163890004000) (lf 33537319477275)) (node (lf 13356277955) (lf 1008892085954936860) (lf 13356277955) (lf 13356277955)) (node (lf 14832853197) (lf 1117002666804592712) (lf 14832853197) (lf 14832853197)) (node (lf 3408153) (lf 82465788182536) (lf 3408153) (lf 3408153))) (node (node (lf 2885984291) (lf 1035947767908483083) (lf 7674728331454972461094) (lf 2885984291)) (node (lf 13490512069) (lf 8486484153190006341676) (lf 13490512069) (lf 13490512069)) (node (lf 129757943210210) (lf 1117015860944126048) (lf 129757943210210) (lf 129757943210210)) (node (lf 3490125) (lf 891820483057057800) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 548869) (lf 3424597) (lf 1071964470836232200) (lf 548869)) (node (lf 6644129827) (lf 1117012563415990362) (lf 1044943976341749798) (lf 6644129827)) (node (lf 14027399365) (lf 8486511174787770613804) (lf 14027399365) (lf 14027399365)) (node (lf 56631493189671) (lf 126451354255462) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 24740957888517) (lf 3408255) (lf 1044942875085275148) (lf 24740957888517)) (node (lf 129754184655018) (lf 100063074762776) (lf 129754184655018) (lf 129754184655018)) (node (lf 6375989323) (lf 1026920778115612726) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929871) (lf 1130491477466808342) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14161191059) (lf 918828891043889196) (lf 7674593214670058078230) (lf 14161191059)) (node (lf 101717107859607) (lf 7527091322972686172188) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 9150485886046581620800) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018089) (lf 1130511270421233712) (lf 17249018089) (lf 17249018089))) (node (node (lf 51129505521685) (lf 9329049658) (lf 7305793446681575456800) (lf 51129505521685)) (node (lf 14161600707) (lf 85769424027676) (lf 14161600707) (lf 14161600707)) (node (lf 14832804045) (lf 8486457149184428113996) (lf 14832804045) (lf 14832804045)) (node (lf 3244315) (lf 882787994900283400) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597575) (lf 3490145) (lf 5903624713299868942348) (lf 1597575)) (node (lf 56628003266595) (lf 125351439925259) (lf 891813893100847152) (lf 56628003266595)) (node (lf 120410416455883) (lf 1008906378532044854) (lf 120410416455883) (lf 120410416455883)) (node (lf 127008828350631) (lf 81371712356360) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 253969) (lf 94567328481304) (lf 6272613642368306118676) (lf 253969)) (node (lf 11879702695) (lf 981890277923356696) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 1116998268757737530) (lf 1712209) (lf 1712209)) (node (lf 131407076245678) (lf 1130496975293464602) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10537312389) (lf 100064886734902) (lf 1044942875756363798) (lf 10537312389)) (node (lf 4094124059) (lf 85769020981276) (lf 4094124059) (lf 4094124059)) (node (lf 14161600663) (lf 8412697187890150195264) (lf 14161600663) (lf 14161600663)) (node (lf 140754267504860) (lf 1130525565549002822) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1302559) (lf 105560632983563) (lf 1071947978161569828) (lf 1302559)) (node (lf 125907571876035) (lf 900814488306401324) (lf 125907571876035) (lf 125907571876035)) (node (lf 14967070879) (lf 1026932872743518284) (lf 14967070879) (lf 14967070879)) (node (lf 3244331) (lf 882793492458504200) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630683653) (lf 3457387) (lf 7674521151578461880332) (lf 4630683653)) (node (lf 162730942431240) (lf 136348502524016) (lf 999906881764573252) (lf 162730942431240)) (node (lf 44535388872717) (lf 7527172402059630149686) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108541542600) (lf 138003608223752) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1433759) (lf 126450682494987) (lf 7674638249566820237332) (lf 1433759)) (node (lf 91882494649641645491191824) (lf 116555749425176) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 101553901350691461298454544) (lf 1117004865827602490) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023635) (lf 1130514567882424352) (lf 2023635) (lf 2023635))) (node (node (lf 18143619768329) (lf 1035927978913873974) (lf 7231871359099246788634) (lf 18143619768329)) (node (lf 483383) (lf 8265042150715703230492) (lf 483383) (lf 483383)) (node (lf 51133398212635) (lf 1116998268758130752) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326211) (lf 76968229961736) (lf 3326211) (lf 3326211))) (node (node (lf 14966579351) (lf 954875280248963148) (lf 891820483057057828) (lf 14966579351)) (node (lf 8412670170696942895236) (lf 8486367059599694495788) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101304993) (lf 1026937270387376212) (lf 15101304993) (lf 15101304993)) (node (lf 3244351) (lf 882796790993436680) (lf 3244351) (lf 3244351)))) (node (node (node (lf 40133852274697) (lf 3424633) (lf 936825693676011532) (lf 40133852274697)) (node (lf 33538393350187) (lf 864785690750451736) (lf 1044946177378304068) (lf 33538393350187)) (node (lf 121510062301325) (lf 8265096208204882935862) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315742821) (lf 1130525561656688652) (lf 7315742821) (lf 7315742821))) (node (node (lf 11879456909) (lf 85771235967004) (lf 7674539171474529533974) (lf 11879456909)) (node (lf 12282388643) (lf 6715389547731715719196) (lf 12282388643) (lf 12282388643)) (node (lf 14295916691) (lf 123152416636986) (lf 14295916691) (lf 14295916691)) (node (lf 974951) (lf 1130512369261789222) (lf 974951) (lf 974951))) (node (node (lf 85232590957989897410068490) (lf 119852807700487) (lf 936836688792289312) (lf 85232590957989897410068490)) (node (lf 140750441873584) (lf 954848890023739420) (lf 140750441873584) (lf 140750441873584)) (node (lf 6241869909) (lf 9150566955237920948296) (lf 6241869909) (lf 6241869909)) (node (lf 3244303) (lf 792714901499052040) (lf 3244303) (lf 3244303))) (node (node (lf 123708011454623) (lf 1026937272333533268) (lf 7674638259462424887334) (lf 123708011454623)) (node (lf 15503843527) (lf 918828889500385324) (lf 15503843527) (lf 15503843527)) (node (lf 15504007363) (lf 1035947768177016922) (lf 15504007363) (lf 15504007363)) (node (lf 3293511) (lf 891809487940616200) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286739) (lf 3359067) (lf 127556636950536) (lf 286739)) (node (lf 12013887651) (lf 1026943869671735392) (lf 1071984265803972646) (lf 12013887651)) (node (lf 1663051) (lf 1026915280154820652) (lf 1663051) (lf 1663051)) (node (lf 13208400242012121219110) (lf 16845283336) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 81000833945388945089052676) (lf 9059893259) (lf 5682272796012252938260) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 112155286781976) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 100063075188790) (lf 7449862223) (lf 7449862223)) (node (lf 62129856897071) (lf 1130500273559961622) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12013756563) (lf 1008900883591462956) (lf 7231916392896497319958) (lf 12013756563)) (node (lf 828762948696850582) (lf 8412535038512355262492) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 121510330671253) (lf 8412634137495366893632) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056411) (lf 1130517867491098672) (lf 2056411) (lf 2056411))) (node (node (lf 85837127663780156267462668) (lf 136348770959418) (lf 1044942876427452448) (lf 85837127663780156267462668)) (node (lf 1613893) (lf 7084369473998944649260) (lf 1613893) (lf 1613893)) (node (lf 53332690034767) (lf 8265123241897275113548) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440925) (lf 127553415331848) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335443) (lf 3391845) (lf 6493920523659648335884) (lf 1335443)) (node (lf 127005875364007) (lf 1117018059967332363) (lf 7674728336952530599984) (lf 127005875364007)) (node (lf 981897982156300426) (lf 100063074795574) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 9076870068535266394310) (lf 137999446966280) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81605370723245044590002182) (lf 9060171800) (lf 8191075026037589147668) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 105560230330392) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192783) (lf 1008916274136809530) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510795824) (lf 1130512368456482842) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1237015) (lf 900819990092513334) (lf 7674755344256643710998) (lf 1237015)) (node (lf 11584825526706189451290) (lf 7527136358968959959068) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1843413) (lf 8412724209487914467392) (lf 1843413) (lf 1843413)) (node (lf 210014640652382) (lf 1130525565817438282) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 6375612447) (lf 1116998270033264704) (lf 127554757672996) (lf 6375612447)) (node (lf 117111747322053) (lf 1008900880973905964) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332689952801) (lf 1117004865827848268) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391789) (lf 127554086502408) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221666949) (lf 3375473) (lf 6272586616372495335436) (lf 13221666949)) (node (lf 58827831894059) (lf 864776894657298456) (lf 936857586492899398) (lf 58827831894059)) (node (lf 100344827939107644646129676) (lf 8412616117599299239990) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 61030211084331) (lf 1130485979237498892) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1187857) (lf 774704907143184412) (lf 7305793440084505690132) (lf 1187857)) (node (lf 105564995961004) (lf 119854284357656) (lf 105564995961004) (lf 105564995961004)) (node (lf 1008921229322191048) (lf 1035944469373550650) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056371) (lf 137999849668644) (lf 2056371) (lf 2056371))) (node (node (lf 1261025489527685128) (lf 100064618741814) (lf 828755800259641370) (lf 1261025489527685128)) (node (lf 450591) (lf 7822338307344378200092) (lf 450591) (lf 450591)) (node (lf 12765570287955625001034) (lf 8412634141893413404744) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3178761) (lf 101164465094664) (lf 3178761) (lf 3178761))) (node (node (lf 53328528793625) (lf 1008918476045942860) (lf 936857579513495588) (lf 53328528793625)) (node (lf 56629748359235) (lf 7822320301741961707564) (lf 56629748359235) (lf 56629748359235)) (node (lf 9445746397716005126304) (lf 1035944470044786772) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3408193) (lf 127554489204744) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1138699) (lf 3539321) (lf 7674593209172499939340) (lf 1138699)) (node (lf 33538124898317) (lf 981879282806915096) (lf 1071984267817238596) (lf 33538124898317)) (node (lf 8707854109071898132676) (lf 9150539923744552026166) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194637) (lf 1130491477332590612) (lf 7584194637) (lf 7584194637))) (node (node (lf 14027202705) (lf 1116978477548142603) (lf 7305631311597431685142) (lf 14027202705)) (node (lf 12349489300) (lf 7527046286976412385308) (lf 12349489300) (lf 12349489300)) (node (lf 14698569923) (lf 125351439925306) (lf 14698569923) (lf 14698569923)) (node (lf 2040055) (lf 138004279902246) (lf 2040055) (lf 2040055))) (node (node (lf 8043492070650799079562) (lf 125351036928007) (lf 7305658338692754096160) (lf 8043492070650799079562)) (node (lf 1597507) (lf 8412697168098940895260) (lf 1597507) (lf 1597507)) (node (lf 6510321741) (lf 1026930673317609544) (lf 6510321741) (lf 6510321741)) (node (lf 3195157) (lf 909808493555515400) (lf 3195157) (lf 3195157))) (node (node (lf 864779649745649808) (lf 116557293109332) (lf 891813892429758502) (lf 864779649745649808)) (node (lf 40136939708425) (lf 8412670155297269645356) (lf 40136939708425) (lf 40136939708425)) (node (lf 13134604257418382426180) (lf 1117012562409291866) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3162443) (lf 1071953475719790600) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3162463) (lf 127556905418760) (lf 1106053)) (node (lf 6778363941) (lf 123154362876000) (lf 891813892698193962) (lf 6778363941)) (node (lf 58829979623499) (lf 94565517049900) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805726957799) (lf 137999850315814) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 95118293049477) (lf 109960223064075) (lf 8191029990041315360788) (lf 95118293049477)) (node (lf 7449485359) (lf 125351036928024) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 918839882200645690) (lf 16040730831) (lf 16040730831)) (node (lf 61030076833871) (lf 1130514567211335702) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 46730922074131) (lf 94565113888775) (lf 882806692101259286) (lf 46730922074131)) (node (lf 1107986675685179542) (lf 864776894657544220) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1728663) (lf 8043735284817523802176) (lf 1728663) (lf 1728663)) (node (lf 761917) (lf 138003608961118) (lf 761917) (lf 761917))) (node (node (lf 86322065875085) (lf 981890280943468608) (lf 1044946174962384928) (lf 86322065875085)) (node (lf 55531042054213) (lf 8043600165833586163756) (lf 55531042054213) (lf 55531042054213)) (node (lf 6376087631) (lf 9150566957436944203852) (lf 6376087631) (lf 6376087631)) (node (lf 3211553) (lf 101165404733448) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1089541) (lf 3539301) (lf 7453151215494289850380) (lf 1089541)) (node (lf 1035927981531652230) (lf 126451354222603) (lf 1044943977012838448) (lf 1035927981531652230)) (node (lf 44535388921925) (lf 7822284278442500816950) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870068535266164902) (lf 138000520839176) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1433745) (lf 105562176487448) (lf 891794094777729044) (lf 1433745)) (node (lf 7583703087) (lf 109958276907032) (lf 7583703087) (lf 7583703087)) (node (lf 62127843418129) (lf 1117002666804314170) (lf 62127843418129) (lf 62127843418129)) (node (lf 958563) (lf 138004279803930) (lf 958563) (lf 958563))) (node (node (lf 10256524826167014998022) (lf 954863185621057590) (lf 6125039693076896153626) (lf 10256524826167014998022)) (node (lf 4362575917) (lf 8412580074508629049372) (lf 4362575917) (lf 4362575917)) (node (lf 2040033) (lf 9150593972437638709312) (lf 2040033) (lf 2040033)) (node (lf 141303889002688) (lf 1130534362313244752) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 253975) (lf 981894678989979720) (lf 909823886718533668) (lf 253975)) (node (lf 125907571875973) (lf 94565516656684) (lf 125907571875973) (lf 125907571875973)) (node (lf 1585320401457250336) (lf 981901274113589332) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3359031) (lf 12348325896) (lf 3359031) (lf 3359031)))) (node (node (node (lf 188423) (lf 3482023) (lf 6125039685380314759180) (lf 188423)) (node (lf 90068884532267570048622602) (lf 981870486713761816) (lf 127556906319946) (lf 90068884532267570048622602)) (node (lf 130306155323595) (lf 7822338321638029361206) (lf 130306155323595) (lf 130306155323595)) (node (lf 61030076604459) (lf 1130494775330652172) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5435957261) (lf 85771235573788) (lf 8191246162823429537812) (lf 5435957261)) (node (lf 105564995944592) (lf 123152819290136) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229187940496) (lf 1008926169741606970) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1126035161941164210) (lf 138001997414436) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 50029725442067) (lf 1116992772475125814) (lf 936849887898239002) (lf 50029725442067)) (node (lf 4362575905) (lf 8486421093999130017820) (lf 4362575905) (lf 4362575905)) (node (lf 122610245001371) (lf 8043735289215570313288) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 936825693675814920) (lf 3178765) (lf 3178765))) (node (node (lf 35736342700049) (lf 112159246647372) (lf 127557308121124) (lf 35736342700049)) (node (lf 12027736542807803314182) (lf 900814490990870572) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6778806339) (lf 1117009263874408532) (lf 6778806339) (lf 6778806339)) (node (lf 3547567) (lf 882798990016725000) (lf 3547567) (lf 3547567)))) (node (node (node (lf 614411) (lf 3391869) (lf 7231916387398939181068) (lf 614411)) (node (lf 90673421238059478307651596) (lf 94565516541976) (lf 1071984267951456326) (lf 90673421238059478307651596)) (node (lf 8707854107422429315212) (lf 981884781841825846) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315497005) (lf 138001058529300) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812111379) (lf 94561892663303) (lf 765694402843934742) (lf 1812111379)) (node (lf 3691405351) (lf 8412490002516081475612) (lf 3691405351) (lf 3691405351)) (node (lf 46734814781461) (lf 126451354222650) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023607) (lf 138001058709546) (lf 2023607) (lf 2023607))) (node (node (lf 1286173) (lf 126450682773515) (lf 6494019613846566944800) (lf 1286173)) (node (lf 5033746499) (lf 8412724189696705167388) (lf 5033746499) (lf 5033746499)) (node (lf 6241755165) (lf 1035937872975020104) (lf 6241755165) (lf 6241755165)) (node (lf 3277079) (lf 1071938082556772360) (lf 3277079) (lf 3277079))) (node (node (lf 1008911880453062800) (lf 1117009263874179083) (lf 127555698212902) (lf 1008911880453062800)) (node (lf 1477220814650114056) (lf 9150539918246993887276) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 128108474425541) (lf 1035951066711900256) (lf 128108474425541) (lf 128108474425541)) (node (lf 3375437) (lf 122058139484168) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597573) (lf 3342687) (lf 127558247759880) (lf 1597573)) (node (lf 6912532515) (lf 1117015861950873696) (lf 1044942877098541098) (lf 6912532515)) (node (lf 99740291179273090748661770) (lf 900819985864540214) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805324288167) (lf 138002668888144) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7526974222789667537028) (lf 9060614155) (lf 6125012668180596998164) (lf 7526974222789667537028)) (node (lf 385063) (lf 136347495383064) (lf 385063) (lf 385063)) (node (lf 14966972615) (lf 1026926274868150330) (lf 14966972615) (lf 14966972615)) (node (lf 16040902830) (lf 1130491477735243802) (lf 16040902830) (lf 16040902830))) (node (node (lf 83418980732527781374738436) (lf 1116987273641295883) (lf 7305793441184017317910) (lf 83418980732527781374738436)) (node (lf 136902151184567) (lf 981870486714007580) (lf 136902151184567) (lf 136902151184567)) (node (lf 2023623) (lf 954868681233039424) (lf 2023623) (lf 2023623)) (node (lf 2056413) (lf 1130525565414785092) (lf 2056413) (lf 2056413))) (node (node (lf 990879889489084564) (lf 1035933474257109003) (lf 101166210138148) (lf 990879889489084564)) (node (lf 97926681079912863791333380) (lf 819749697295401004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025195679) (lf 1008918474234003532) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260711) (lf 747685501624123400) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630585349) (lf 3457383) (lf 8781316788803793485836) (lf 4630585349)) (node (lf 3288653833) (lf 9060614250) (lf 1071984266475061296) (lf 3288653833)) (node (lf 59928551710789) (lf 8486367065097252634678) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835915977) (lf 111058526748680) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1695883) (lf 119855827861528) (lf 828753600833699860) (lf 1695883)) (node (lf 62126769446957) (lf 112157702848536) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192721) (lf 1026932871938015290) (lf 62128917192721) (lf 62128917192721)) (node (lf 811059) (lf 1130496975696117792) (lf 811059) (lf 811059))) (node (node (lf 12282224791) (lf 1008906381149601846) (lf 765696601867190298) (lf 12282224791)) (node (lf 4362559543) (lf 9150449837458353291292) (lf 4362559543) (lf 4362559543)) (node (lf 16711950537) (lf 1035933474525855808) (lf 16711950537) (lf 16711950537)) (node (lf 3252619) (lf 666609712007053320) (lf 3252619) (lf 3252619))) (node (node (lf 10805829783) (lf 1035937872303685643) (lf 108863999754276) (lf 10805829783)) (node (lf 125908377182341) (lf 7822284272944942678060) (lf 125908377182341) (lf 125908377182341)) (node (lf 17248821471) (lf 8486511196778003169364) (lf 17248821471) (lf 17248821471)) (node (lf 3522875) (lf 122052099211272) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1368199) (lf 3473779) (lf 7453205258689818394636) (lf 1368199)) (node (lf 94569476931722) (lf 85769423388696) (lf 130857454469230) (lf 94569476931722)) (node (lf 112713566560397) (lf 918834386655871030) (lf 112713566560397) (lf 112713566560397)) (node (lf 13355938164705535279146) (lf 1130511268005314572) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 3288604689) (lf 1008892087498440732) (lf 5903651740395191353366) (lf 3288604689)) (node (lf 3959840787) (lf 125351842578456) (lf 3959840787) (lf 3959840787)) (node (lf 5704933395) (lf 119854284357690) (lf 5704933395) (lf 5704933395)) (node (lf 2023543) (lf 138004682096676) (lf 2023543) (lf 2023543))) (node (node (lf 85231410240267290920763402) (lf 112155286781963) (lf 1044949473094664218) (lf 85231410240267290920763402)) (node (lf 141300197695665) (lf 8043735265026314502172) (lf 141300197695665) (lf 141300197695665)) (node (lf 9224371956933029609626) (lf 954873079279550536) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293453) (lf 693635708220506120) (lf 3293453) (lf 3293453))) (node (node (lf 87046200935750735069642768) (lf 1008922871206674439) (lf 828755801064947750) (lf 87046200935750735069642768)) (node (lf 127007083520195) (lf 8265060173910305767468) (lf 127007083520195) (lf 127007083520195)) (node (lf 7181459491) (lf 9150593986731289870426) (lf 7181459491) (lf 7181459491)) (node (lf 3162439) (lf 127554757672968) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1663115) (lf 3506557) (lf 909828289194442764) (lf 1663115)) (node (lf 130304007577771) (lf 900819985864507416) (lf 1071984268622544976) (lf 130304007577771)) (node (lf 5436465223) (lf 1008906379203444790) (lf 5436465223) (lf 5436465223)) (node (lf 130307430383788) (lf 1130517865612050452) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 5570256915) (lf 864785695515344940) (lf 936831191234150422) (lf 5570256915)) (node (lf 65424633159703) (lf 9150359765465805717532) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726246480931749908) (lf 136347495825466) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 206716307161204) (lf 1130517867088445482) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 15944730714125) (lf 9329000506) (lf 882806692772347936) (lf 15944730714125)) (node (lf 13624713411) (lf 9150593952646429409308) (lf 13624713411) (lf 13624713411)) (node (lf 14832853149) (lf 1117002666804641864) (lf 14832853149) (lf 14832853149)) (node (lf 3424537) (lf 747680004065902600) (lf 3424537) (lf 3424537))) (node (node (lf 2886000675) (lf 119856096428122) (lf 8191237165519779430438) (lf 2886000675)) (node (lf 128106595147973) (lf 981879283881033772) (lf 128106595147973) (lf 128106595147973)) (node (lf 127558718603460) (lf 1117015860944175200) (lf 127558718603460) (lf 127558718603460)) (node (lf 3178833) (lf 909834881834975240) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155659) (lf 3473749) (lf 909835981346619400) (lf 155659)) (node (lf 11476983971) (lf 1117012562409111563) (lf 8191291208715307974694) (lf 11476983971)) (node (lf 128107132035269) (lf 1008900881645305900) (lf 128107132035269) (lf 128107132035269)) (node (lf 65428391780423) (lf 1117019159479009382) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 42333143932933) (lf 3441023) (lf 1044943974596919308) (lf 42333143932933)) (node (lf 1062946280693907596) (lf 1116992771199516696) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731147) (lf 9150611981338590085174) (lf 7449731147) (lf 7449731147)) (node (lf 62129856929839) (lf 137998775910422) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10403111059) (lf 918828891312324652) (lf 8191102048734865047574) (lf 10403111059)) (node (lf 135802102669479) (lf 7822239228152575868956) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832804037) (lf 7822338327135587500096) (lf 14832804037) (lf 14832804037)) (node (lf 17249018041) (lf 1130512369932877872) (lf 17249018041) (lf 17249018041))) (node (node (lf 51129505521677) (lf 136347495383047) (lf 7453367399271520305184) (lf 51129505521677)) (node (lf 15235342531) (lf 1116978477548781596) (lf 15235342531) (lf 15235342531)) (node (lf 14832803997) (lf 954875278302806092) (lf 14832803997) (lf 14832803997)) (node (lf 3277083) (lf 891795194289242120) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204363) (lf 3514795) (lf 666609713080860684) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 125353386180708) (lf 127555698294832) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 1026920777309962294) (lf 120410282221763) (lf 120410282221763)) (node (lf 135805726941383) (lf 137998641561608) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385041) (lf 100064618266648) (lf 828750302298767380) (lf 385041)) (node (lf 16040468655) (lf 1008911876090232856) (lf 16040468655) (lf 16040468655)) (node (lf 62127843434573) (lf 918844280247222330) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856716849) (lf 1130500273828397082) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14295474325) (lf 864791193073483830) (lf 7674737329858134196246) (lf 14295474325)) (node (lf 33539064422427) (lf 85769423634460) (lf 33539064422427) (lf 33539064422427)) (node (lf 16577716423) (lf 981890278997311552) (lf 16577716423) (lf 16577716423)) (node (lf 974959) (lf 138004280164422) (lf 974959) (lf 974959))) (node (node (lf 2214846491) (lf 105562445316160) (lf 792726996127137828) (lf 2214846491)) (node (lf 117111747289283) (lf 918828887084318764) (lf 117111747289283) (lf 117111747289283)) (node (lf 1008928926708908190) (lf 9150611993433217990732) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260715) (lf 891800691847462920) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630814725) (lf 3506539) (lf 1044917586317459468) (lf 4630814725)) (node (lf 1400875) (lf 136347495825419) (lf 127556503666756) (lf 1400875)) (node (lf 51132458639373) (lf 7822320307239519846454) (lf 51132458639373) (lf 51132458639373)) (node (lf 1117020816129425608) (lf 16846225416) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695903) (lf 9060614168) (lf 891813891221798932) (lf 1695903)) (node (lf 106114751783085) (lf 1117009263874179096) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085573325) (lf 981901273039798330) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023603) (lf 1130517866417356832) (lf 2023603) (lf 2023603))) (node (node (lf 18143619751945) (lf 100064618692662) (lf 7305658335394219212826) (lf 18143619751945)) (node (lf 483375) (lf 8412616103305648078876) (lf 483375) (lf 483375)) (node (lf 52232909905995) (lf 7822338331533634011208) (lf 52232909905995) (lf 52232909905995)) (node (lf 3350935) (lf 747674506507681800) (lf 3350935) (lf 3350935))) (node (node (lf 999887088878043286) (lf 954875280517398604) (lf 936856480001851428) (lf 999887088878043286)) (node (lf 8412670172895966150788) (lf 864785693569187884) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17248821457) (lf 1026937270790029396) (lf 17248821457) (lf 17248821457)) (node (lf 3277119) (lf 891803990382395400) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4899086345) (lf 3449251) (lf 127552744357900) (lf 4899086345)) (node (lf 26941055131661) (lf 900814488306286616) (lf 8191291225207982391364) (lf 26941055131661)) (node (lf 130306155323533) (lf 8412670160794827784246) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315742797) (lf 1130534357749841932) (lf 7315742797) (lf 7315742797))) (node (node (lf 14026940557) (lf 85770967580700) (lf 8191048005539336503318) (lf 14026940557)) (node (lf 12282388627) (lf 774704901707366428) (lf 12282388627) (lf 12282388627)) (node (lf 1794259) (lf 123152819290170) (lf 1794259) (lf 1794259)) (node (lf 974903) (lf 1130514568285077542) (lf 974903) (lf 974903))) (node (node (lf 120407194837147) (lf 119855827861562) (lf 127554086535200) (lf 120407194837147)) (node (lf 140750441873568) (lf 954848890426392604) (lf 140750441873568) (lf 140750441873568)) (node (lf 6241869901) (lf 8486511190180933402696) (lf 6241869901) (lf 6241869901)) (node (lf 3260687) (lf 101165002031112) (lf 3260687) (lf 3260687))) (node (node (lf 106113677893777) (lf 1026937272601968724) (lf 1044931881713664038) (lf 106113677893777)) (node (lf 8486430125394151096454) (lf 9150503889449974857772) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504007331) (lf 1035947768579670106) (lf 15504007331) (lf 15504007331)) (node (lf 3342663) (lf 936845484885409800) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548883) (lf 3391835) (lf 1071965570347876360) (lf 548883)) (node (lf 15235113123) (lf 1035951068658057312) (lf 828759099868315690) (lf 15235113123)) (node (lf 50033081294923) (lf 1026915280557473836) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407277777123) (lf 137998105485324) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 81000834017446539126980612) (lf 100064886702087) (lf 828744804740546580) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 116553870163992) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 1116992771199942710) (lf 14027448523) (lf 14027448523)) (node (lf 7584211023) (lf 138001058545686) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161240211) (lf 1008900883859898412) (lf 7305703369191469744150) (lf 14161240211)) (node (lf 1107986675685277862) (lf 819740901202378780) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 990909030104334484) (lf 918839884214009920) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 958557) (lf 1130525564072607792) (lf 958557) (lf 958557))) (node (node (lf 85837127663781805736230924) (lf 900825487650652224) (lf 7674737335355692335136) (lf 85837127663781805736230924)) (node (lf 55531042021443) (lf 7379517379178834346028) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510338139) (lf 8412697194487219961932) (lf 6510338139) (lf 6510338139)) (node (lf 3490077) (lf 720660604922314760) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3424613) (lf 828743704692031500) (lf 1597587)) (node (lf 819750800901554310) (lf 126450951569419) (lf 1044942877501194288) (lf 819750800901554310)) (node (lf 981896882577490058) (lf 1116992771199549494) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9076870068535266394278) (lf 16844619784) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1187979) (lf 3892510731) (lf 1044923084412551188) (lf 1187979)) (node (lf 1071953480082866342) (lf 105560632983576) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 53331750395977) (lf 1026930672914726970) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657386792661942320) (lf 1130514567479771162) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 30238247673875) (lf 900819990360948790) (lf 1044949472826228758) (lf 30238247673875)) (node (lf 4362575931) (lf 7822284264148849655836) (lf 4362575931) (lf 4362575931)) (node (lf 1745097) (lf 8486511185782886891584) (lf 1745097) (lf 1745097)) (node (lf 17249018081) (lf 1130534361910591562) (lf 17249018081) (lf 17249018081))) (node (node (lf 2080595991) (lf 918844284206678088) (lf 101166881308708) (lf 2080595991)) (node (lf 125907840344261) (lf 1026915279751823404) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332555735073) (lf 1117004865827897420) (lf 53332555735073) (lf 53332555735073)) (node (lf 3457325) (lf 1071944679626637320) (lf 3457325) (lf 3457325)))) (node (node (node (lf 107762072780933) (lf 3408241) (lf 6493947545257412608012) (lf 107762072780933)) (node (lf 58827831861283) (lf 900805692213133336) (lf 999907981276201030) (lf 58827831861283)) (node (lf 100344827939109294114897932) (lf 900819988146356278) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 59930565173323) (lf 1130488178260787212) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1140957193) (lf 819740903148535836) (lf 7674728321559367811092) (lf 1140957193)) (node (lf 97318457409680) (lf 1026943867054456856) (lf 97318457409680) (lf 97318457409680)) (node (lf 8265082710607389065360) (lf 116555346772026) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1859795) (lf 138000118136868) (lf 1859795) (lf 1859795))) (node (node (lf 1261025489527668744) (lf 100064887177270) (lf 1044928582373425178) (lf 1261025489527668744)) (node (lf 11732417493144888000542) (lf 8043699236229295472668) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 12765570287955625000986) (lf 8486421118188385828936) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3211529) (lf 882782497342062600) (lf 3211529) (lf 3211529))) (node (node (lf 35736342732825) (lf 1026932874287022156) (lf 999907975236206628) (lf 35736342732825)) (node (lf 56630151028807) (lf 8043681230626878980140) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859683) (lf 9150621005030519259220) (lf 1859683) (lf 1859683)) (node (lf 3440961) (lf 1071947978161569800) (lf 3440961) (lf 3440961)))) (node (node (node (lf 106507) (lf 3187075) (lf 1044926382410612748) (lf 106507)) (node (lf 33538393350181) (lf 1008900880973791256) (lf 1044946177512521798) (lf 33538393350181)) (node (lf 8117504253868195217548) (lf 8265123229802647207990) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194605) (lf 1130494775867523092) (lf 7584194605) (lf 7584194605))) (node (node (lf 936845490254913676) (lf 819749699241558060) (lf 7674566193072293806102) (lf 936845490254913676)) (node (lf 1458324) (lf 7822194192156302082076) (lf 1458324) (lf 1458324)) (node (lf 14698569875) (lf 125351842578490) (lf 14698569875) (lf 14698569875)) (node (lf 16712130743) (lf 1071947978631921702) (lf 16712130743) (lf 16712130743))) (node (node (lf 981871590655615114) (lf 125351036928011) (lf 7674593220167616217120) (lf 981871590655615114)) (node (lf 4765294659) (lf 981870487788011548) (lf 4765294659) (lf 4765294659)) (node (lf 6510321693) (lf 1026930673720262728) (lf 6510321693) (lf 6510321693)) (node (lf 3162391) (lf 936830091722391560) (lf 3162391) (lf 3162391))) (node (node (lf 1008894837821505680) (lf 116557293158484) (lf 909828290939273254) (lf 1008894837821505680)) (node (lf 44535120453641) (lf 8486457131592242069548) (lf 44535120453641) (lf 44535120453641)) (node (lf 13134604257418382426148) (lf 1026943867457142880) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3195211) (lf 107764488110088) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138821) (lf 3211615) (lf 999913472794427400) (lf 1138821)) (node (lf 6778298373) (lf 123152416636939) (lf 909828291207708714) (lf 6778298373)) (node (lf 58829979639883) (lf 1116987273641803820) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407277777095) (lf 138000521404464) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112711552835717) (lf 123154362793995) (lf 1044917586854330388) (lf 112711552835717)) (node (lf 3154468903) (lf 126450682773528) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 954868679756480570) (lf 13893198023) (lf 13893198023)) (node (lf 7449960527) (lf 1130517865746268182) (lf 7449960527) (lf 7449960527))) (node (node (lf 46731190542357) (lf 94565113888779) (lf 891813891356016662) (lf 46731190542357)) (node (lf 1107986125593821334) (lf 900805692213379100) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827015) (lf 8265096213702441074752) (lf 1827015) (lf 1827015)) (node (lf 1711431637323710524) (lf 138004682702958) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 88521223348365) (lf 1008911878707740736) (lf 1044949473497317408) (lf 88521223348365)) (node (lf 55531042086981) (lf 8264961094718503436332) (lf 55531042086981) (lf 55531042086981)) (node (lf 6376087583) (lf 8412724216084984234060) (lf 6376087583) (lf 6376087583)) (node (lf 3244321) (lf 891797393312530440) (lf 3244321) (lf 3244321)))) (node (node (node (lf 872488965) (lf 3359079) (lf 7674512144379207122956) (lf 872488965)) (node (lf 8486322024707295297670) (lf 126453166243942) (lf 8781541988576371720240) (lf 8486322024707295297670)) (node (lf 51132727140427) (lf 8043645207327418089526) (lf 51132727140427) (lf 51132727140427)) (node (lf 9076870067985174806694) (lf 16845832200) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695889) (lf 109960223064088) (lf 936830091722522644) (lf 1695889)) (node (lf 62126769446959) (lf 1117002666804314136) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192777) (lf 954875276826345530) (lf 62128917192777) (lf 62128917192777)) (node (lf 974947) (lf 1130534358689366042) (lf 974947) (lf 974947))) (node (node (lf 10256632915856673923078) (lf 954863185889493046) (lf 6272613645666841002010) (lf 10256632915856673923078)) (node (lf 4362575901) (lf 8486367050803601473564) (lf 4362575901) (lf 4362575901)) (node (lf 2040009) (lf 1026926275271098432) (lf 2040009) (lf 2040009)) (node (lf 3162371) (lf 138004280361054) (lf 3162371) (lf 3162371))) (node (node (lf 6375596055) (lf 1008916276754251848) (lf 936845484885409828) (lf 6375596055)) (node (lf 125908377247941) (lf 1116987273641410604) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401323032608) (lf 981901274516242516) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3424567) (lf 107756703219720) (lf 3424567) (lf 3424567)))) (node (node (node (lf 319495) (lf 3506545) (lf 6272613637970259607564) (lf 319495)) (node (lf 90068884532267569981440010) (lf 1026906483658555416) (lf 999913478834339920) (lf 90068884532267569981440010)) (node (lf 114912724082829) (lf 8043699250522946633782) (lf 114912724082829) (lf 114912724082829)) (node (lf 58830516477995) (lf 1130496974353940492) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 2214731785) (lf 900805696441352220) (lf 1044943975133790228) (lf 2214731785)) (node (lf 1466419) (lf 1117015860944044056) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1026940568519524410) (lf 1728595) (lf 1728595)) (node (lf 991349) (lf 138002265882660) (lf 991349) (lf 991349))) (node (node (lf 50031738724379) (lf 105562176487482) (lf 7305793443383040573466) (lf 50031738724379)) (node (lf 4362477601) (lf 918820093004709916) (lf 4362477601) (lf 4362477601)) (node (lf 120410684874907) (lf 8265096218100487585864) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 999876089398525960) (lf 3195149) (lf 3195149))) (node (node (lf 53328528744465) (lf 112159515082828) (lf 127558247759908) (lf 53328528744465)) (node (lf 12027736546106405347334) (lf 9150485875051465343020) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 6778806307) (lf 8412724223781565628506) (lf 6778806307) (lf 6778806307)) (node (lf 3178821) (lf 891806189405683720) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1155211) (lf 3416479) (lf 1044931879968833548) (lf 1155211)) (node (lf 90673421238057828838834188) (lf 1116987273641295896) (lf 8191291228506517274698) (lf 90673421238057828838834188)) (node (lf 8707854109071898083468) (lf 9150566945342316298294) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676941) (lf 1130511268542185492) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812127763) (lf 94567060160556) (lf 792716001010810902) (lf 1812127763)) (node (lf 30239992635415) (lf 8486276978811053899804) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544308438262509879364) (lf 1117019159478976570) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2039929) (lf 1130511270018580522) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236565) (lf 7114014727) (lf 7231916398394055458848) (lf 18143888236565)) (node (lf 5570617411) (lf 8486511165991677591580) (lf 5570617411) (lf 5570617411)) (node (lf 15101305051) (lf 9150620998433449492552) (lf 15101305051) (lf 15101305051)) (node (lf 3293463) (lf 693636807732150280) (lf 3293463) (lf 3293463))) (node (node (lf 1335331) (lf 1008926172627337306) (lf 1071957877524906022) (lf 1335331)) (node (lf 1477224663142137864) (lf 8265123224305089069100) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 130307766132933) (lf 1035951067114553440) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391821) (lf 15570763784) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 130857453862920) (lf 1138823)) (node (lf 3691372583) (lf 1117015860944044043) (lf 1044943976610185258) (lf 3691372583)) (node (lf 99740291233317385855918090) (lf 918834384642457654) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 128108608413863) (lf 138003608412254) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7527046280383705464964) (lf 136348502523915) (lf 6272586620770541846548) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 900825483422728216) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 1035933474257109050) (lf 16040714439) (lf 16040714439)) (node (lf 131407076245678) (lf 137999044345882) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10182981044251920580612) (lf 1116987274916986924) (lf 7453367393773962166294) (lf 10182981044251920580612)) (node (lf 16711688377) (lf 1008892084880883740) (lf 16711688377) (lf 16711688377)) (node (lf 1630359) (lf 954868681635692608) (lf 1630359) (lf 1630359)) (node (lf 2105581) (lf 1130534361507938372) (lf 2105581) (lf 2105581))) (node (node (lf 990879889489084556) (lf 105562176831552) (lf 891803990382395428) (lf 990879889489084556)) (node (lf 97926681115941660810297348) (lf 819749697698054188) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321423) (lf 9150593979034708475980) (lf 15101321423) (lf 15101321423)) (node (lf 3309863) (lf 765699900402040840) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3359083) (lf 5682272791614206427148) (lf 1409392645)) (node (lf 3288637449) (lf 7517061131) (lf 891820490707484740) (lf 3288637449)) (node (lf 42336231399437) (lf 864791191127326774) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835899593) (lf 138002265882632) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1302663) (lf 123154362794008) (lf 7305658332095684329492) (lf 1302663)) (node (lf 7583834161) (lf 981901273039798296) (lf 7583834161) (lf 7583834161)) (node (lf 101553310987325458780586000) (lf 1035940071326974010) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13651122103079349665842) (lf 1130500274231050272) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 819742003734659206) (lf 1008906381418037302) (lf 792718200034066458) (lf 819742003734659206)) (node (lf 532539) (lf 7527172387765978988572) (lf 532539) (lf 532539)) (node (lf 136354475966664) (lf 9150620994035402981440) (lf 136354475966664) (lf 136354475966664)) (node (lf 3260675) (lf 675616911396012040) (lf 3260675) (lf 3260675))) (node (node (lf 14966595743) (lf 109960223342664) (lf 111063023042596) (lf 14966595743)) (node (lf 8412670172896167502018) (lf 8043645201829859950636) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101321377) (lf 1008922871877861460) (lf 15101321377) (lf 15101321377)) (node (lf 3178813) (lf 15569551368) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1630343) (lf 3252619) (lf 1044923083875680268) (lf 1630343)) (node (lf 95668988559498) (lf 1116978477548142616) (lf 7674737355146901635140) (lf 95668988559498)) (node (lf 121510062301381) (lf 918834387058524214) (lf 121510062301381) (lf 121510062301381)) (node (lf 13355929156955920744490) (lf 1130512367516958732) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 5436088337) (lf 1008892087766876188) (lf 693636808403271702) (lf 5436088337)) (node (lf 1499315) (lf 126450951569432) (lf 1499315) (lf 1499315)) (node (lf 1745107) (lf 1117012562409111610) (lf 1745107) (lf 1745107)) (node (lf 991351) (lf 1130496976098770982) (lf 991351) (lf 991351))) (node (node (lf 85232590831888008332066826) (lf 112159514787898) (lf 747685501624156192) (lf 85232590831888008332066826)) (node (lf 141300197695649) (lf 8265096193911231774748) (lf 141300197695649) (lf 141300197695649)) (node (lf 9224362949183415074970) (lf 9150539933640156676168) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326221) (lf 720657306387382280) (lf 3326221) (lf 3326221))) (node (node (lf 87046201075363972919787536) (lf 1008922873824018516) (lf 7453250308979743342630) (lf 87046201075363972919787536)) (node (lf 15503794375) (lf 8412634126500250615852) (lf 15503794375) (lf 15503794375)) (node (lf 15504023779) (lf 1026940568922259546) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 1071950177184858120) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1155085) (lf 3539325) (lf 936849886958714892) (lf 1155085)) (node (lf 130303739125901) (lf 954863182198259736) (lf 1071984269562069086) (lf 130303739125901)) (node (lf 6376005711) (lf 1008906379606097974) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 1130525562193559572) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 864785690750451723) (lf 127553415446550) (lf 10134659219)) (node (lf 11437512780695877238806) (lf 819740897981153308) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12544308438262509764628) (lf 8412616123096857378880) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 141303956300009) (lf 1130525563669954602) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 33537051025421) (lf 7516667911) (lf 891813892027105312) (lf 33537051025421)) (node (lf 14161584323) (lf 1026906484061798428) (lf 14161584323) (lf 14161584323)) (node (lf 15101305045) (lf 8043735291414593568844) (lf 15101305045) (lf 15101305045)) (node (lf 3490073) (lf 765694402843820040) (lf 3490073) (lf 3490073))) (node (node (lf 3422871587) (lf 119855828041818) (lf 1044942876830105638) (lf 3422871587)) (node (lf 14027399367) (lf 981879284283686956) (lf 14027399367) (lf 14027399367)) (node (lf 129757741859012) (lf 125351842627684) (lf 129757741859012) (lf 129757741859012)) (node (lf 3211601) (lf 936856480001851400) (lf 3211601) (lf 3211601)))))))
set_option maxRecDepth 524288 in
private def p39109 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f9428d8eb2a7cb4f6c735870d19b630fc9e6858b0e56163c75b8ce527c62a6429681e9199e045c59253e38e3a1c641b485cd27c30a9c9d653dba60a4f4c9ed810125ee03149efc0c703863a6439586a11d354f761ef852aa7a730ac373897d0e1a336c61f93cd0e322a649e98367063e33ec9ed81130dfa333c0938123164a05c474e81d10a5a339237ec6d709b2159437e474b8e9620229edc6cd05dd4f4e615897d0e1a336c61f93cd0d9a07249e981bb02e605bc08081e905da339418f858f0ac633ec36b928d09aa16ca9e9cc2b05f204b44bc8c3f279a1b043658ea91d420d6c9e982ad046a18a49ecd3a70a554f5e36f86fa901f21dc40753d5828e38a29dfc1471c55219643388648ed31da40564e8f9d1e4c14754480390ee200a61fc351187e4efa9e9ceb71d4e1c343958eb30b823ac49e8c6a719f14f3e5d9833f178d4f3661f8ca0a7974f045d953c99d6e4f1e3958eb2a78b3a8436686c11d060c5c17c93c3987e30aa9e0c345173930fe1a2833f187d4efe1a18c2aa77b12cc66053bb83d20da29dcc6030d354ede03c825d04b600b406292f6a76b06ec99a53b3a6820daa982c1c126094ec603c870d020206540b8534181c64d029d7c145028639b499a8e4aa75b125435053ab9d4a195475752b3a56638aa9d4c6cb0d8214aa9d3c4a10d414e9624a80caa70712242429382a74708fc76652ff816602e497f53a1a7424e8c72581771c9d4e8e0c181791cd54e867368e9d02fa39429c7c4790d411ece3d980570ece1e740568699044d4df69c7937d1cad4e7e3868efb25ae3be29cec1fd0c12089a9cdc85f0f354e6607b8742a72f3a2c7388e33272b050c099539381b2034c7115391847208f4717538f84e2099c767538d8f2e1d4642f8750a7171c3471f92d71c754e2602a8134a70f195477353858e1a121c24593839dce4b5c772474380aa1d0a9c0c0e101591ee644187b888af1c3403e92d7085a397c22b8f22a6ff037406c8e2ca6fb098c729537b9dce1824790537990e21d5a9bbc70d1d423abc30492d71d594a8e35f871725462162988cf230a523cc2415c5ef0d7e4c44415537590e21e8a9b9c1a702f202b404693718ec221bc3aa536f8d0633ca987c48f261d4db6243848b1e414dae3f38747815a1d1c3b5473d8e7a4da63b280aca6cf02b41e9876526cb217c3f0536380ae0164772536183ee097a9afc60926b54c3e03b870d261d4d760cb81eca6b70dd41ec5359805a097a9abd3351d7d4d56386848709164d4e78492d71e0d4c1603c9304a6a34b5c792534f8ee604ca162c2c501594d369a480aca68f4d1c056534b90be1dca9a4c77310be1d929a3c7670f67186c0994743815a1d9439e877302710b163b482c50e861eca9a2c6551d294d0e03880731d494d0603b819725fd4cfe437876ea63f015498f5303a6061d323c3c84b0f0d4cf63448c10a677081c12f533983f601cc23184571e3e3cbc023837100254cde1a881daa66b064c9925333847a3c4a998c8710f054aee219870d25ae117422b8f291e3e3cd402c847d06de0fac9968f390932169c2d492baa65f21bc3ee532d88fa01640d980ad0eca1cf43f083d0a65721c43b1532981ba076c0569327a6061e4a992c70d264701e40b75301a60205e403b8e66a64302cc165531f81ee4c76056931b8eca4c6639e877302694c5e11e8ef0a62b03fc09f53138eea212c3ce411b82361e543b6c8710ed94c464418858a61f115c21652cb80fa4b2a986c7430f3d4c2e96b852aa6132214983c87710814c16386810702e54c0e4378760a60305d40bb81791d02399c97fc04901354bf63868489090a4bee79492d71e5d214e35587498e92214a97cc4a508d94bde38692f580f205ca979c20904161b52049c58901251bf627c88090dfa1d2e3a5886aa5e315bc0e885b2a5df055c0c452ed85be0bb2975c2bf181d1ed644187b4a5d316c4973c80310ee2082972c57b0e491e363c6880590ce2012971cfd306563e523bfc74b0efd2036441880c85871b540f3c02d005e17a2049c1e70126067a0eac2c303aa0d62970c2a904b122062c28677076e11b2426c72d0d522204441884ca5bf1be496ec5b109ab21944338822899b133405b84d4a5b7006401783c0a5b314a42918110a56f0e0c95b52d780fa125c1c18430a5ab02dc06381eea5a71f8c30dc84b0ee918461f386110c361b52968c0bd018600ca967c717105e219c43c52cd80fa3914965c49908614b26384853ea58f128406552c58b0211ca40ac86f102907d62c0847683e307d405981f0a58719ec39252c18926134a95fc0e9257b0d6c16952bb87a212fc3ee886f0ff94ae615386a2a56f01f424b8428a56b124c26980b30b4d4ace71f85491c894ac603e837d25610fe6248805f07f20dec1f345c1837e170424985a6a56311442478428a55f1b4c17552ad8cf61b2c955c5890e494aa62b384150cce4a9e2a692a58e2e2034951c88310e54a86155825aa53f199c20a865ca53b1b5c37d85ef2537218c416c87710591ebe38b87af10aa21ea94cc6cb252f19ec94ac5810e494a4e2b384150aa54a464418880a51f1b5c946c6e30df94a2e945832f066e2c9a945cb3b0666328a944c33706722f22943cb3b066a2bea272c4e309ca00ca942c66f057a1ac2941c66d0ada112237cc6d70df14a0625884b71b3d) (ReplayFast.packedGroup 6 0x35c0a280730532512c05687610eca21bc42f87550f261dcca0a813306a20d5c078800301e63c3c0b88e7f059605d49d8826101163992a25c1c3018e03143868f371e5a4b5c792848b0d423ce279bc0c7018a120c2438f251e7218a631486a486830d040e182f328423bac9fd8eff02a230fc06380c5017e02e4386822f1e6e00c4a1a84311e7250f632a8f2c86834f7ca1081bb034a031c06280b900a61c34a1e93b51d7605149c1944728863b7c9db825f04c200b4018817108623b340ba8ee700ea0d04438875701163954a04823f1dc10d063b18795015a0d040ed5443a8424e0c9da8151187e069406380c500a601cc14c80ad0eca217c3f094431dce1954a24c6a11de1511e01b80391caa4ec47375443a8424e0c06380b900a61c3496b84311dca0db41be83d107da3b8a9c1c70d270550f606380c5287a50fe24686a125f950f6a1e87e110be1d949fd81bb034a014ca218ebd01ae50fc7808075286a02b4a22c2a11e05510ea1e87e110be1d940a88c3f0376069406380c500a601cc14c80ad01ae50fca0dc655283551069fd8ecea87b50f4a1fd3fb05e64f7c0dd81a5018e031405f80b900a61c34117802d006205c421881751d8a3bec06b814500e60a64056876110de1e4c1a181daa87b4fec1798151187e031405f8053287a195411a8f010c06187c9ad8ef8a87b0bcc06280bf00a608d4301935b1e4e3ca430f8f3a9e4f18a4a1a8f26a8770fb41e954398c0608c2a1bc35105a550d606380c528671864352543181ae4dfc75f542f84763b42a16c48d25f950ae3869429867e308aa13cec525ae3b0aa12c775034a508e0298145026d508611d81c3018e031476d86a10e563b72a0fc72b1e05507642587c6a8371a847655415834a02e4029870d028a04cc0ed80f128294c9e056932703bd506605980c505a54f7e06293dea82f0d4413082caa82b05d40b8533785f23a323cec1a50166031438d82891d724cdc165469583524c94386807902e6040438e81c9034603940788175052e07f403981330ede1dd4437884b0f261d9c3ce81dd015a089c2d4870d00f205cc01084790d2a032c2d382a725fa3ce2a09d34b0f094cae00980ad26561ce23d4c81b0f51503ea078eb6a82310c476b540f86563c0a3edc85f0fb550363e587e6a8170a34a0482991dbd502603b827b04b5501e23c93851de2501615386a0a8074dc405654018ec602b29dac0d7019e3aec9da8e54a7ff03d40798ea1260a3a229fec32b1de54fee03d8a828f9f1f3c1ac533b82864cea9fcc32b02b94fde06b8eb8a7eb03dc09953f3865609429f8c0e9260a1b343608e6b062d4fbe0398250a7db4f5c12087a110d14f5e36b93d682df01e438e870d054a0b2c05980e502de4fae97b810103454f9e19a82b906b130fe75480790e1a1b3461f81bb02de064417753e38546097a61fc949187e0c649f147bb90ee1eea9f2c05301ae06a40ed813326961e5a9d7c0790e1a05bc38e92f70202068c03f9305275d4f8e754930512921b343608310a75f4ebc734933b828e3a1261fcea9129230fc98280790e1a1b34360871b278a4f8c0a381451cd24cec74653e3a60a01e438686cd0d821c6c75f8e85028639b499dd3b102020c5c0b982a501664cec14482caa78b08fc75c81451d0d3aa671593e71c564f144a486cd0d823aa418c83109d534f144a486cd0d823aa418c830ea78b4f149df8ea992920c1475453c5987e3a0c9e28145054a3a749edc0e905a54f5640093d38f961d7a9dfcea104763a7a3aec81b0eb939ae15282d28f9f21943e747478e8e200261fca99067e2ab2541c2070552097a4a4c94915064f6c73593d3277e4f92541c94903924f6c9e9871d0e1a01e49ea8a83038605bc0d1807f187e4f949d78e26987f4f4c9ed894927d64f52541d3d327b625249ea8345187e39fc0a08a82987f1c3463981c9187e4f34395858f18fa4f8c74093eb82824f929ead30527a91d063d4801310361d029efd30527bd4f5673493d527c94fa6152822e8df71bec981c71710c621dc43a47a190aa1e824a4c949068a4f4a4a4c94927d53a3e1f78e75815a4c0c03549499292252c3868c7327b64f4c9f48c3f279a3a3c73581bb25ee05bc01681e91cea31f41ad858f1ce639fc11e85a71cde03241174e8fa7a64f944a493e9187e4f340a18e8f06b64fb47418ea7037a08f409f8ea11d6a00b428d82330c324f229f6c94b0e1a31cc98281bb25ee3a340b7802d047a07a47448c7d045e163c06485a71d3125269e98349068e252c3868c73129230fc9e68e2b260a06ec97b93351c5205bc0788e2303d231f42c78e371c8a0d6c2d38e3508f2034c3a153eba7b63a7473693051d0a38b40a18a82a7b74f4c61f93cd0e1a4f6c03c9305276204040b892f70322031406381c327ca4fac9f781451d920d14639872b0b1e4fb476553ef8e36388c9f782f91c624cec7178e33051209ac9e553ef9c8a30fc9e6870d18e61cac2c78e4927db4f8c63e53eb8d821b2c74c8e2900d214ac1a2872b189e3a6c1ef86a4a7d30d144a353dba7a630fc9e693db1d064f9471581451d523a741ad93e79d4e08fc74f53e5868a2a0a9edc05b01fe04fc06280c7038a3acc39586a11d6d4f4e61f93cd0e1a336c4bc93d327b63a0c9f280ff027e06f40e28eb30e56163c75b93e319c94f969e993db1d06)) (q (ReplayFast.packedGroup 6 0x10c477d544182f22c5a788c33925453a7614c832b001e00440b2841904ad09a61348f11049209a475381e327f63bcc19581a500a61c6ca1a8f131d3a3afc3958f0f038a3a340a2933b02ea05dc0bc8e731cb60a1497f52fd886200c41174e9d837e0b163958f0e84d3031c06286a104d2078c9fd8293058a09249a181a500a61c6497e93cd015a510c3b28e9d1d7a0da442f832b19421f8432a9440a79b121c9e65443837e4bf43958edb847e3b6a97ec23f1db909a60f193fb05260b141249343034a031c05c80530e1a09a475b8ecb281e06f40df8e9b1e7203dc97e80ad0ec61d94438885f0f061f840b285491e5e4b5c2188f2906da0df4a18c3d107da3c7a134c0530492078c16293fb05264d0c0d28269286219549e680ad0eca217c3f09441a79a031c05c80530e1a1cac349941b037e3b1496b84311d860db41be83d307da3b02a0dc0c70172014c3868f2d25ae10c4792836d06fa506a9e6c70d1da212349e6543f875217fa134d3431d5209a4a18cebd282306fc707c72b1dfd09a61a981a5016602e4386832b0e4e1cac1348e0f0f4621c43b180ad1da24f3624581bf26a14f1696b8f2c9c1f0ae412a42698e1a336c24385450a9602b43b188710f061e8c3f7825704aa00440068205040609841338269083a0574951843302ea028470742c5858a0afc0f180c7018a1a8438c81c906d20b1415d93fb0526092438d93c51d6e3c0c1429430a69f217c9a753c583c6031c06280bf01721c3411f93c5045e51049e680310caa50429e2c24903c64fec9a181a500a61a3c056876710961f1c3b0886f0f26072438682f3069e1a0c7548d270656055c77a81db060a4f12162c7190392078c06380c50d420da49fd82490e1a0b1415c8d29194635041258f031d4a1cac0ad8157068a3bfc0e28e8b27cb05149f242c583c64fec06380c50d420a4c38c81c906d209240d2805306ae4d0c1628ca31a821a5ca07536da6da3ca42418f2ea8771d84056543186ae0cac5d141e3818e031435081e2a8573c4430b8f06a84f0cac66a542585420a7477841e383c65086778823b1db9078e0f1872b27bf4f7c7755351a6a23cb2a0dd43b1e394f7e11d8edaa76b3a8411e8ea686831c341a047998caa336a1a0cec5065619542a48cda83c7078c0e28e8904763a1a0f1c6cd0d8204b41a0879927be0c5c0f14ed18e1a121c245942683c7092411d8e9f04763ae411d823d05f20a740df81e328363c541ad8f0e83c74ed47688ed306b631cc0ab858f1602078c61c53b58e1a4ed46115407824e143a42dc87710b61afa9efc3510f320d0409686cd0d820c5c9ef940728351d763ae879ea83702cc062823d05a63c3aa0ac1fd0656502e1308250a80f06fc05980c5047a0b4c75f53df85f20a740968249018e031436086cb0b164f7c3958eb70d4a14ac30b8eb4a7bf50ac19f93b581ee01c40d285950b1e1d0c612853314f2019460e4ecd868650aa3ccc0c5018e1e64a244c738e1a1f1661b834519311e661a08ebb037e1cac77543418f323b3411d812d0d9a1b0418b834104923a7c0d2814501ae0a7411d80c7018a014c386807101ee4fd49f287750ee6212c42f87670f8a02b41a786a102ae3b74639868518e91e667668249068205140d280c500a63a849fa87990ee6395442f87c5276a3b7c14c832b069d3b36124814501ae031402982f91d421e6472a93df02ea05dc73792ff276a3b3438d8284a7ff031c06286a0a7bf1e6472a82491d4205140d280c500a64cec1958edf276b50249c2d3a31dc11e661248ea100e20d040a280d7034a031405c805302f2076c99d87990656212c76f875b04b6098401b808a9d9b01c40d280c7018a502476f8ecd05320cac0fd933b02ee39bc97f826104a21a843d18ef110e24e14a00533b81ee01c43b7815ca61705d498581daa633118c04e530ba6321e5a3b7d3190f090d061a18351028a035c12481a501660314029930b1d4201c49fa876f0eea21bc42587550ece4cec0568ecd007608fc77082cb281609841a08e54a6770d5ca038ee0a61708f4a0c942e8f3b180c352434182f2022a124c1a5018e031405c870d038606eca1093df068209249da8eeb1d76511ca218edf276e097c130802d006205c421881751dce01d43ce83571dc25094a04884b1caa1d6c045479d828a511c9da81db27ca1e649ff884b1cde1d6c9d8808b1ca909260e19305018e03149fd94150eb250fc12447598e1a1b04365807300ea4c2c77d4249a7f606ec0d2805304923af406b879d0eb202b23ced3fb018e031415086a11e051d669ef81bb27f63af40a2941a84934f7c0dd9305034a02e4029870d0eb2092499d81450f3a39b414c8037020202b40b8876102ea21bc3aa808b04d63ae2124c75906824f7c0d280530492000ca1842498eb20d049ef81a50172014c386824902e203c4a18c1330eea212c3b3944a8eb3033c3ac424983760924a188299034a014ca0d80ac8493069402982490eb2506ca25c2990159506e1a093df034a014ca2587648f3b39449d88e6c8eb3054461f81bb018e031406b80db1d8e3944987941b1d8909260ba93fb02a230fc0dd81a500a601fc0678759049209ac056876110de1e4c3ce4759819e0d049ef81a500a6022c3ac944b90be1dcc09b5415a7f60d049ef81bb0386069405980c50172014c3868ec91dfe) (q (ReplayFast.packedGroup 6 0x3c9e3b2885f0ee61d84437879303c64fec99d8ebc9c9b3a4c77c80f727f102ae73f81c51c9a4ffc055840fa79a3b2a055c1e327f609a473480ab02aa055c0ba82492686069406380b300a605dc0bc840f0902121c22b8e951cf6398497f8ed704c207ec12887a510be1dcca08440f82f202ac0aa815725f64c04733847b082e103c1308f351982095476e93390f4a217c39d4e69a73e121c7814e4d83c64fec793941b1cfe0714793815702ea09a412481e327f64d0c0d280b30172014c38680ad0ec61d94438885f0f061e8c3f7877325fa4c6496b8e4d1d963b1474e8655083a0954219808904c202847284e4d82aa055c0ba81c50492078c9fd9343034a05dc0bc94111c9a39a298cc1751d8605dc0bc8e791cbe4bfca058ed4a5fb09240f193fb2686069402980ad0eca217c3b98269018a02fc77c8ebd1d1605149fa82f3046a187c7804f2784d2078c06380c51e4e1a9273fc1e304d23cdc9fd8ecf04924d0c0d280530e1a0cac14c80ad1cfe1d8c43887830f464ffc0ae800d04ae4bf47928f3925ae50f297ec26925f93cde06380c50e1a1a84a168f251e6e4f1273fc17503c64fec1348ecf05320cac1249343034a014c38680ad0ec621c43d193ff25fa3c9479c8ec925ae05dc0bc8f2d1cfe399432a92ff04c2095297ec5490e564bee38692fa9d9f4e7c2a48efe9d231a0c66e4e5d87964ea2134c1e307964ffc12493fb268651240d28053283602b472e8269037a06fc9d44e839c1e3c0a72ed44927fe078c12480c7018a02fc05c870d28a610c4748837d1d5509a612481e327f64d0ca2481a500a64ffca0d80ad0eca217c3b9876110de1e4c72e82691e06517475e42699cba09240f193fb268651240d2805327fe506c056876310e21e8c3c1826901660314195815d001a094413082ce9cef142c29f4e6d886610b272ec24903c64fec9a19449034a014c9ff941b015a1d8c43887a30f0609a405980c5017e02e40ba8e6d1cba4e84741832b282e059400680f504a239dc130804b01353a0e75e81771ce1397673681751d0609240f193fb268651240d2805327fe506c056876310e21e8c3c180b301723b3c19581652632003c0068e5d04a2098404d945907de398a767c1751d0609240f193fb268651240d2805327fe506c056876110de1ff43a680b301723bf475e83ef02f2395c024809d1d9e10cc01d84bf03a201aa743c433097d39b60f193fb04924d0c9ff941b2892069402980ad0ec621c43d181570eca217c98c815502ea1dcc97e81c51d0e50dc7428e6d288b050c09a543782ee50447344e878492078c9fd9343034a3934a088e511d7a50dc75c4e4d9d1639347439437a5fe502e0fd940aa823014c0a28134a63305e475e8eb903f609ac12852fda7fe09240ab8175038e4c640bb817925fa3a043958e7ea5fb3a0c0f180c7018a02fc05c871d0e1a1b3438d80ff1cba04ac175850b28220c1497e846ca823031c05980b90e1a10b404e8e610a92399272ec1e327f64ffca0d944904d209249a181a50166031405f804d0092395ca0b8e5ca633078c9fd93ff2836512413482492686069406380b3018a02fc05c870d1d963af4764941706823b041be84309d0709240f193fb268651240d2805327fe506c056876510be1dcc3b0886f0f263a0ca2994371e063beca088ebd288a4c64a2ed33b1c1d4c661ba876310e21fbc39c876110de1f5ca24824903c64fec9a180b30172014c0ba81771ce23b3c024803b2632027477b843307da106c1ce81550426004aa1bd3ff1d06514c12481e327f64d0ca2481a500a6506c056876310e21e8c195943704a20984a2e5437a7fe3a0ca29832b0492078c9fd934328920694029941b015a1d9c42587c704d202cc06280bf03ee4feca0d822f05e650dc1a7545d84d202cca2dc0c5059d516612481e327f64d0ca2481a500a64ffca0d80ad0ece212c3e3876510be1f8413480b3018a02fc1e9860328af08d416582f306a20d3aa0bc053015a1d9c42587c70eca217c3f0876310e21e8c1f6836f07a6180c118823503ee0bcc1289417069d515610282030cea4a8aa29c1e327f60924a28cc3f289f4eac75b544d8caa108298cc0b301724c6299dc24903c64fec75281a500a64ceaa22c1e327f63af41248ea5034a014c72b81790e563bfc99dc1c51d1605149fa933b067a076aa0dc29928893a0ea2493ff0492078c9fd9343034a031c06280bf0172014c386840d085a10c4228930f08663a0c7818ef705423a440564e8386da0074017803128924ffc12481e327f64d0c0d280c5017e014c14c80ad1d063a443958f1e9d231d9442f87e106da00c402983ed28720f4a741c24903c64fec9a19449034a014c14c80ad0eca217c3f080c5017e3a0c0df943928353a0e12481e327f64d0ca2481a500a60a64056876110de1f5c3aa871d033e3a0c7608e51007a0fb41cd808d09e204ac9d04e838532512412481e327f64d0c0298e83038a3acc78e944f1cc93a0e14c94490492078c9fd934300a651347488e4d1d06513e01e9372a89b09240f193fb268651240d28053053202b43b2885f0ee61d84437874d018a02fc0a2944d1d5600f41f6806aa89b4fd4a25c2f3045d51269ff83cb03c64fec12481a500a6122c244847d26da3adc7818f391e6a4c3c0df81c51cce0cac7658e9b02f2511e0a2933aa887) (ReplayFast.packedGroup 6 0xec0478e66a8ab02ac2a4933b8e563cba055c0ab26765154124533b815651549d680ab2676515615382ad28a73c3ca24c23d1dd54cee99d86a0a87b11ec02983752879510e029943d87de0f4a99dc0ab1e5a3cc4055849f1e4a0fbc1ba80bd08f6036c038805303623c9c77f8299015a1d9442f87e107a61cf6301869c81574cec05582ad054e0a3406480bb0a9206cc038870d27ee4b5c216930f08a210c41b68e5b0d36180c99c805309121cf4a1e4e5b81b2033c72d543d80a61f841e983ed1dc608f478254399de650de11e8edea7ef0ab41538f36a7eb0994951533b81560ab4153828d019202ec2a4870d1e6e4b5c218836d26754f7e3fe84c0a6774cec9d0cee9047a3c3299dc3ff26733b9497fc23d1e0d3cde7848ec1847a3b9a055d3ad01551d0603d825f00463b02055c2490e820a6499c8549036602ac038805325fe3cac07b80db08fe02b43b087630eca21bc438885f0ffa1e0c3d187e102ba1a84795847f01b602f406180b7093e3c841f793191e6e09423a0c5490e1a078c3a0807d093600942185339a75a4ce2760c71b00f6096c76080caa673016c05587410532092435080710a923cac06d81b300a611fc056876510be1f843b188710f461e0c3b0886f0ffa016c05e80b7093e3c841f7931904a23cdc0ae932d801e0f4298cc05303ee00440fe83d328723b9a79bc1750e3a1c6c1308f3701360284025846c9e6f3cac23f8e610112163c25f47418a92078c73f8741273d02ae0558f36a5fb009406540ab8a921c3419580ab0046007c01280c10186097ca214f3786563bfc03d8f2795064f7a124c49b0d4102ae2a4832b04923b3c03d8a831cfe02aa760c0e7051539fe03d82ab04be00c4386849b08610926195854902ae0564038806500a61c342448e7f0492129407584950f0a3bec134807d085a033c01b80cb08660234146940284931524032871d0e1a1c6c0f1807d093610b4218803106da0df423b824901c60ffc06582ab1df939fe244854900e2014c3868741094a12543c28efb1d7a09a403e842d01ae00dc2199373051a1a823c2c4950edf0aac35047418a92019438e870d0e36078c03e849b085a10c4018836d06fa11dc03f824907fe09a4155825e87ff01c406d83ef2659092614682930196097c0728ef283c73bec03d8a8301573b9c053c23b1dad019606280c7049202ac06780db00ca393c758930f0d42514a032c0ab01b6033c06380c50e1a029c0df874108ae1dbc3508e7f00ca3cb479c832b0f3101963958ec1034a09240f193fb26861dbc05381bd1cfe031406380ab01b61d043508e4d0f0a217c3b98e9b01ee3cd479480530e1a04d41ff806519553b061958e7f818a031c0f186a1014e06fc9fd8e828edf02ac06780db018e1d0422b80a7037e03143508e7f268a1d0405381bf0a923c9405580db037e3cc406380b307fe17242694741814e06fc0de8e5c882339949878f308683399c9878f3484d33bfc72b8efd0a924c3c77d40a78156035c0678e5101b63b1c9878ec503c64fec75e93ff1d96195438680a706560dc466d8ec10826118c66040a78156035c0678e5101b63b1c9878ec503c64fec75e93ff1d961954053824926860d041958ec9038a3a1407b93f700a600ec0fd874104ad02ae0f18249018e0314386826901563ab496b862928a502ae134824903c64fec9a181a5018e031402980ab082206f40df933b1e6e02b43b188710f061e8c3f7876f0c521c343b792d71d0650f4726d4371d351dbe74994371df1104605582690492078c9fd9343034a031c06280530e1a4fd40e2933b27fe10443b792d71e4e4bf43c188710ec602b49d0832b19b6393434b8ecaa5fb0cac0b04f27818a031c0f18269267609249fd9343034a014c7348f27015910469ff93f5038a02ac134824903c64fec9a181a5018e014c38692fd2632511c96b93a101ee0cac66d81650d2e1e1476592fb10be05e423d84110e76399c79a8cb926723b72a23cf291d864db4240817908ad4c6697e93ff018a031c0f1826927ea4cec0e280ab04924fec9a181a50166014c38680ad0ec621c43c187a30fde4c0498c92d7287b4fe4a1bc0f728170cac0b253f99d2a3a74a26531986564c6297ed3ff018a031c0f1826927ea4cec0e293fb1cd24bf29fac1e327ea0314063826926754fd69ff81e304d23cdc055824927f64d0c0d28053015a1d8c43887a30f064d0c0d293f502c20cac74153f5834a02cc74193010e1a0cac98c8cdb25ae4f36395943ca6033b2c980832b04c2059400682508ed71dac05640ab84d209240f193fb2686069406380c500a61c3405581bd037e4cec7678f37065602b43b188710f061e8c3f793ff081e4b5c73f92ff279a03dc0ae53cd9c3e4d163958f2c9c3f15a419586550a92152c74e825504ae107470f87270672515297fce990a923a5273fcf390a924bea207cf290e563c92055c26903c6069406380c50e1a39fc0e280ab26764bfc9a2876f25ae18a419593a11c9a103a9d0ce9b090e3a52726c053288d1dbe0e282690492078c9fd9343034a014c7618e931c9a03dc0a2876ea68b4fec77c86291cd14cee14c93fb1df218a4a0d52ff815639fc0e282690492078c9fd9343034a031c06280530e1a02b43b188710f061e8c72692d70c523c9c97f815d001a03dc12b93451d354bfe73f80ab0656)))) (q (q (ReplayFast.packedGroup 6 0x152e05b854581920b3a12ac32b053206c4038854b0a8a3a7432a841d04ae095433a800d03f60814101872702ba0ce470992a28c0f4ce433f83cb08260a6403881b100a602b43b188710fde1e8c3c1832b0d921b0431b860726df4dec70ad36f19e9181e33f86c107961b2431b832b053206c4038854b0a8a3a7432a841d04ae33cc12a8675001a07f410282030c0e057470a8f10a67302ac99c93b91e5e51b62509468a773104c14c80710362014c056876510be1f843b188710f461e0c05580650e1a3a74a3680c9055a169c1e883ef1ded4ce699c93b91e6d2106420887728e7221439653b988260a6403881b100a602b43b2885f0fc21d8c43887a30f06091c0558e9d1db63b8c78a82af27720f62a36c413053201c40d88053015a1d9442f87e10ec621c43d1878301563a7476d8f14a67302ac99c8ec91e5d4ce6209829900e206c402980ad0eca217c3f0876310e21e8c3c180ab00ca1c3474e8edb1dc63c542d382a71ded3c5603280530e1a3b8c2d383d90c061a9477bc5bb1e693b8e24984a11e693b6e0298f14882706c405580710e1a104c03e92d7093210c40188edb04922a0c73f825f05464ce42459332849301f4386849908620df403285a7085a10340a8871d0e324e7c77b848b08fa0fb47818efd261e09242e084c91cae067c1538ebd06d205e4779835716553b6e386849900fa10c41be836d00624b5c0298edb150639fc12f9425054602b43b2885f0fc24ccc99c805307a20f641f686091dc53b6e386849900fa10c41b6840d00a64e7c76d87e110be1d94056828d0492506a209c0ab28ce104c28b936c882751b415081b1015601c402980ad0eca217c3f0841327f63bec9c2946f8a2e3be29c2d3fb06ea4e1476dc06500a61c342d383d107de3b6a9c2c37527f6014c2498efd1e2b0fbc1e84413a8da0a840d880ab1e2a104c9c280ab28de51c628b8ee4a8df145c97f5385854206c49afcf3700e239b49c24ed78b763ba2736c37500a6394e056876510be1f84a37441380f601c402980ad01560a8c767825b04be09840fb8e530a2e3c843b188710e721d84437875500e2014c76a8e5f0076104a729c07100a602b43b188710e721d8443787551ca600ec11d8ee71caa0dd47364e538ec621c439c876110de1d5403880531dae394c1ba80371cdb39b40454f15854201c40d88053015a1d9442f87e11df63b7c9af8ef90a523c529afc05326bd51be30483d8a8db02aca339420a8d7124c2dd85a6a8433c0c03d8a832841519e250946728d30ab4350546789423b243b79438a8c751547908ef908f61e147915455890611f477d87851e553c9e149829d1dc13c5670f8e8a9db716ec77e4ec98942501270fc0f704d30be43a140ab815609a470f8ec90823104403881b106563b6a208c0cf01b6104276dcf151db63c3a78ec6a70d2633e278ac70d25ae3c5479c8f2509160a6c02980ad0ec221bc3b2885f0fc23c7402e876310e21e8c3fe8065054a4bf47988f272886180c11881f70d26095a793c29b00fa1c341b68011085e095c219868309813c7679c8f250916014c775860907ad3b261348e1f1d923bfa78ac70d25ae3c941f683ef1e3a4ac47984ec980fa3c9a70fc0ab04d23ce47968e1f01ae03640678ec91e1e39947678eff0caa0caca2a82a5257e3c52a2ac0db1e623ce4a2a946328cb1a2467c54638d921b0467980670c5e100465854559dd63ce436486c11e4a502631b937d8c1233ca767c2a32811387e1348f2d015609a479c848700e2014c0d882a1015a1d8c43887830f461fbc76793fb1dfe19541958e1f04ae00340ae4ecf815609a479c848700e206c402982a1015a1d8c43887a31dd63b3c77f8655065607f412b4ecf84d23bac0558f39090e01c40d88053054202b4767823d1e1d3b3e03d876310e21ce43b0886f0eaa09a403880530546502412d825f1cca09840fb80370827517404584131cdb0554009426981565154134937d036601c476782a528ca3b3c1528e6c9d9f518c14c94671cdb1caca16829900a602b43b2885f0fc21d8443787fd0eaa1c3496b8f291e263b3c03e870d06823cd4133848f1cda5172a33c72b00ca4bf4a168053015a1d9442f87e10ec221bc3fe870d25ae3ca47678f34a86302dc169537da8aa02ac9be807d0e1a0324218837d06da0a3496b942d036601c40299431015a518e06780db0e560d02a18c72b0eca217c3f0942d00a650c4794545f87da0f4297ec07d0e1a4bf29bec0ab28aa09a40d980710e564df2a2cc37d01ca11da9bed37d019e036c1a0537d853250b402980ad0ec21d94437885f0ffa1f84999870d25ae3ca403e942d00ca3b3c79a92fd891e03b497e84309d9f014c1f7807d0e1a163c1e884bf06da10cc21743ff8d061a249b78157170509a6a2a807d015650b40d9807100a61c34a2c80c9051a10b4218843306da0df4a2f93fb054a3b3c77b8ef307fe00f406c8269015a01fc3b0886f0eaa4df4047545fa8b2517c1519462a8cb036406d8e5b261e3c32a31c0ab28c31cac999d3331de1517e055941ea8b35154055945f28b24feca0f545f80fa019406680d9019e036c134825f0046032c2478f0d2812398aa2cc0ab284a5154a1681b300e2014c056876110de1d543959458a8bb00dc047545980fa01c4032870d1e06096c12f8261006210bc76e84332576) (ReplayFast.packedGroup 6 0x1e0c05480a7065639369968164814f01c40d88053015a1d9442f87e128421824a1e80a683c7078c7268eb98e1a11fc23d93509c9b4dec0f19405284a103ca13870d25ae01c40d88053015a1d8c43887ef01523ae478b8ed3268a06c403880a90ec621c43c1851f1c993c5e1f4805f00e206c402980ad0eca217c3cd876310e21e0c054836d001e00441f3947f02c93ae638692d70ec621c43f78783036202a40388eb928ba0cac0b08175268a019475d93d31e2d517638692d71da71d8c43887ef015201c4a2e94209d731d8c43887830ec221bc3fe874d036202a4038806500a60014007806b02ca057c11d832b02ea3b4ca108eb927a703a49e95345a89a4d12a2ec72b1e5a3bfc20d8ecf087239929bdc1e300a602a49bd847900e206c4a1280ad282a103ca2e9426a8ff180c1a28226a8bb11e470f872b0a3e3a62a0ac76310e21e8c3c181b100e24beca108e9d2829509e775872b1de150563b188710fde1e0c0d88479016e02f4054807125f6508420d832b086610d421c81611e3e399c0ba804b01394f4e1ad81ec9d73129438e870d0e32173475c81d11bb21a0c262537b836211e406480bd00e2126c24f8f211dca0a7405687610ec621bc43887550f061e8c3f78f190836001474e8e5f9df23b3c12d8e5f04c2023a78cc29d016e02f40388433086a10e478c8e5f1d9e012c77c9415013d3b5611d8ed483c7078ca02942507de11f40388053036202b43b2885f0fc21f9a72acedf1d9e395275dc4a50e321c742e680a90e1a3ce476594210b5a509a3f3c3cb07a20f5c1b6837528f24dec79741e388fa0f2c252807100a606c40f19425094602b43b2885f0fc21d8c43887830ec221bc3fe874d036202dc05e83ef08fa02a4038806500a61c341e883d706da0014007842f00d605940af8433065605d425f94210b52074430481ef1d75078e24d81b1019202f41f7847d00e2014ca3f80ad05320a740f18edf06ea3b3c12d83d11caa09843f3843927a65172a3fc0530ec61d94438885f0f061f841e8947d836202a4038800f06ea059419581e2a8f7039497f4ed789160f2c38680650b4e014c76b836d06ea51e49bd872707ad51e6386947780fa10c276bc48b0e1a01942d3805307b2182476b54478d123852a20c23d1dc94fde3b2885f0fc239461f780531ca14d7e76293e51d2939461ba83d086834d7c14a829f1dc102ae6608693197d02a605580650e1a1b343608341019a035c06c80cf01b63afc76d832b1ca201dc05483ff25fe115c9fb85c11d8a3b0c75d8529280a0c5c7428ecb28130be432a8c2aa7ef0ffc2c586cd0d823cac98892a91dd20c5c17c94051856195479a43ff8926127479140a981560d0406b80cf01b6394403b80d91d7e3b6c19580cd00ca1c3405485a725fe0ffc98785bf1d8d4bfe02e82a5019502a60558499015139463868e630b8239421ffc3cb0e1a1b2436094050c6e0ffc2e08ec51d963aec32a937c87ff3cac79a865507fd3afe3868ebf0b823c3276dc70d0c0e170475e8ecf1ca1181e7318ecf1df9104e7818ecf1ccd02a61a080db019e036405480ab00a6124c7718f2b1e1a398c1ba8ecf1dfa0cac32a825510e21f7c033946507a509563c187a30fde09521ffc3cb0d921b04a048ee8868302ac032870d08260cac303840d25ae12642d38edb06820ffca3a92bb28d24fdc34b92faa5771204a3492fa87ff1c34055849925ae3b941ff940525fd0ffe386849925ae10340a8871d0d921b0497d86370902115c791807f0b82511c0cf83ff164d0d0676d80ab0c0e1264209832b0532122c23e834128d23c76386849900ca169ca0285bb27410d0603e870d01561264218837d00ca169c216807102a21c7478f92bb06823cd41f685c109923b2c0cf94409db71c3405580650c0e12642d385a900fa10c41be836d085a10cc96b8413053206c40388053015a1d843b2886f10be1d543fe87e11db63c6401e8f1d28e251d4783947708ae099c047547787e212faa3ac07d0e1a10c41be8025085a1c6c15292fd019603940fa4f1d8c0e01f438680ab093210c41be92d700ca169c1b68413053201c40d88053015a1d9442f87e11db63c6e70f851b1d253b6e0298edb07a20fb42dd8f1a8c0f02ac3038e1b1e3a4ce2314c2ad0c513c7605584130c0e386c23c832b090e11ec20b8f1d28d2384a78ec4790d9a1b04a3a940526da3c74778852905f20c5c61554758a2e4fde38687191e463c1c2e08ec306d24ee61ab8ca09c370f2c241847d26da3cac9fb93ac8c0f104c14c81b1015601c402980ad0ec621c43c187a30fde181c70d82552673145c7904e1b8c0e02ac3268e1328d2386a98cc2a50d41386e055864d08260a64a388e1f1e3a386c953d2a70d354aa69888e96a54f08f4a154e1b854e386a78ecf290a523a6a70fc1b100e2387a70dc64d0d42384e28b8f288c9b12742508f288c0f104c14c80710362014c056876510be1f843b188710fde1e8c3c1832b0156162c032870d2672095470d86070b4e1c9c32683d08e4f0fbc2dd8f2a8c9b1e8c3c18071001e00441bb815d04ae09442b483390c9a4a9a303c413053201c40d88053015a1d8c43887830f461fbc99c82551c36181c02e876510be1f843b0886f0ffa0cac055858b0192124c79583ef2632095c12882610a963c2478e82650d4e0f4c26083772551)) (q (ReplayFast.packedGroup 6 0x29c71094250682091c0388053015a0f2c36086c90c6e02a47888f15047a3bac778849906564fdc9b74f1587961b0436486370e1a3b849fe8f130c123362788c0a728c13bde3958f128683029c06480bd1c4250e412f803100e2014c056876110de1ff477b8f1106824c5a788c3ef0e1a10bc21984c10d4e4cca710c0a7094238840d994529def50bc7704e218936032470ec0a700e2014c7938180868f0a640c0cef70159029e03280a727f60a940c08479068e3874350942d01524cb43cc4e1d868e11e415283cb090612243e392fd280a4db23e3c70d1e623caca3a85a6868f11e4386847d090211ec75c92fb0b4e18a4a3a8f20830306c40c08347014e0a949fd805d015201941ff86a1270a507c38687c687ff0ffc70e8e211d771cac3cc4e219c3a3cd42488f289c3b125424f8f2283030d1c05382a527f602a4038806500a61c340c086a1283602b43b1876510e2217c3f787e11c3a4c6420885a728ea4d143938375075a3c5270ec0a7054a0d1c0c086a100ba02a4032870d257a1f1e19589690e56032c0768f3483030d1c05393fb00e2014c0c087c7283602b43b188710fde0d1c3e380a727f602a4038937b0822124c24c8ee3075a3caa3e3c4a1092a3cc20c0c347014e4fec05480530f8e506c0388053015a1d8c43887ef0f461e0c05b8347014e0a9402e80a90e1a4af41958cdb282e05940b0872b0e523c7c007800d01fa03ec7108f352562094499d83390cd2195c0c0841a8f8f01c4386849b092a3cac70e8efd06ea0a6419580ad19b61d8c32986570e5221c43c187a30fde05947888160868f06c41a380a70f8e3aeca349385a7f602a4032870d0f32169c709947528de0cac66d93398caa4ce23ccc70d1e4a3bfc79c92d706561e6479647c7868e029c9fd807100a60fbc75d87c7283602b498cc76510be1f843b188710fde1e0c05393fb015201c403280530e1a10442d3947507a24d14007940a882302a40388f391dfe10441d68f2c9d774c641a380a7054a4fec02e80a902a201943868ebb01d2032c4b4872b281d3aee2c5872b1d754c661a387c7a632029a1d6c37528990d1e0d880a727f60d1ca0d807100a602b41d680a90e1a505439587c706563a467488cda8f8f3bfc24e8ef8875b06c405393fb068e506c0388053015a1d9c42587c70eca217c3f0876310e21e8c3c183ad016e0a9402e80a926f60cac0b2800f001a510c128860304c2515a9bdd3fb1dfe12649a2c76510be1f849fd93851df50eb61a3807100a602b43b188710f0612941e5858b09460fbc05b80bd014e0a9402e80a90e1a4af41959417195605840b2872b1e3e05d407880f506fa3a04217804d075a04aa95ec72b28410d1e05393fb015201c4029870d0942126c24f81b1068e386477c8f251e420cac14c8cdb015a194c32b87290ec621c43c187a30fde05840b28e9d1e23106c2ba800d01fa03ec7888250868f01c402992bd015a0a6405393fb068e3bd295ec49b26890d1e24d84a1016e029c15293fb00e2014c1a39345015a4af414c8ebca6c30d6c0f94347894a029c9fd80a900e2014c38e8719039217349a280ad068e16b414c8efe868f1c341a38cd4a68b029c1528ef78e7a3b4e3b2885f0fc21d8c438878328fa510a302c70d0c0906062ba92a2814f029c0c084791da6501477b932d8a2e3c66386847900ca169c2dd8f229def1c3423c80650b4e122c77b4ed38e1a3b4ca168f390916121c9e2840e9da711e4a0241818362029c038805303023b4ca029425015a1d9442f87e11e323b5ca388181014e3b4c0d8807100a60194a029425015a1d9442f87e11e323b5c38685a70b16387c2dd92a89e331c340328ef70b4d3b4e054870d0d921b04249849d09423b8c1ff8ee90c6e18120c0ced3280a509c0d8807100a6029c7699405284a02b4054870d03020f2c96b8f19265a0cac9e68cdaa65b017c03293018e563cc477f80ed1cbd3c660d8807100a602b43b188710fde1e8c3c180a90e1a3cd4a1092fb01da0cac0fe8e9d083625a40b08251086602240ba82610142399a0c0d425014e02a438686c90d8218dc20781810c0b18246f286831bcd06063b188710f461e0c0d880a900e21c3479c8e211e6a5084076832b03fa336c0b0816504a23364394930101ea03f407d8261067219a430292a31d0206049a08e669da7029c76994251e32103c2488f1b9e621cac79a4f198d921b041e58637284e06c40388053015a1d9442f879b019202f4054870d1e32182466c832b068a1cac77f9361044d3c660d8807100a602b43b188710fde1e8c3c180a90e1a3ce47108f352842123c99d832b1e2f07f474e8cdb02c205941288ed58836194c32b87290aea03f407d8f109da703240d880a700e2014c24d8495093e3cac7748f2306ea0a74056876510be1f8439e83d89ca31f7c0f1c8710fdd029e053847908fa120423d940525f5029e0f180a7280a509428b8e509cbf01ec15180ca9ca3501403881b100a602b43b2885f0fc2107c78d8ee48fcf01f4216441f80a60fbc3f340a78362078c0388053093a128424c9425015a1d9442f87e1014e3b947288ee6814f01c40d88053015a1d8c43887ef0f461d8443787550932127406480bd0152029c1f7864d1e423c6420f841b0caa001472f40a78942127424c8ed500e206c402980ad0eca217c3f0876310e2) (q (ReplayFast.packedGroup 6 0x126c23c80bd27c21f1c15380650e1a2a0c773840f1d5e0a7403986049507029c250824908f202f415380650e1a2a0c0b9802d04be31cc66cc299053a3b7a639d3e10f8e0a9c07e4a83814e1284124847927c21f1c1538ea1053a03f2209c079264a05cc01081010826032a3e3c0a700ca035c06780db1d8e398c99a8eb08f0b511473e4607814e0194029870d1d5a4c140b98e93005a03c40808e79028604cc17993e88c0b4c140b98e9501e209a2209c0e501d2068a208d32f0e990d0605380650e1a3ab41a08ef8881f029c032870d1d5e3bec1a0d35902e509260da81b91d324c1475940fd8e7a02a6029807526d650f2053c0fd014e036406d824901ae02a475f879c8153029c06780db0492035c2098edb01524fec70740a9814e033c72a80d701b63b6c124841300ca02a41a08411081e017c98044118e1a1b2436083cb0c1218dc4fc93008683019405480a701b2033c06d824906821b2436084910c6e181420743418e1a1b243608f0d1e6a181c195872b19b63cc432a86931e56336496b84990f8e18da124c249092a501405380d900ca036c07e83408493029c06d80cf01b23c3430380fd8656029c054870d00c62a4207dcf09090a3c3a053c0fd014e02a43868719049203eca1683ff08220cac66d86971e7217041b48ecb098b0d5c64c40fb81fa03ec156938e81f703ec3c284c50492029c054870d0d9a1b0438c832b150617041b4874119320c5c1ab85291d852a0e541944909892a0e07e84c5047a4e0a07dc785098a092407e8489090603ec05380a906562a0c78e8e1a9507091c386871b1e5a4c3c1438e650f33099c5d54785849203f423c80fb01521c3436686c128d20cac77487851e464b5c795848525524c4417c831718451e1607e847928d203ec24184891e563c7479844c581fa11e4a3480a701f63c3407e80a90e1a1b343608719098a3c1c0c084851e1e17042948369062e1d067668c72898b03f407d80a7090612247848f1d1e1d092607e80fb014e02a438686cd0d821c64124942d07fe104420f848b090e39a403d8a8308ae170478c83691da214a418b835718e5115e3869350883f3c0c03d8a83262d104607e942d01f61c3479a8f310916121c78c92d71e550ffe9aa8f12849303f41ff8249273e1214a338efe84931224a2a82491dfd0ffe23c876e86833c3477982ab0e8103f607e80fb015201c402981b106824fec14980ad0ec621c43c187a30fde107c20884c507fe0a4c0d880710e1a0cac66d8165001a03dc128826704c6115c76e93f90e5619543cc85291e411316208841f036201c402980fd052602b43b2885f0fc21d8c43887a30f0602a4386832b19b60594007800d04a2098c76e869307b1104620f834127f63bd42088f03015251bc75d441186824fec07d8efd083e3c0c0d8807100a603f40538293015a1d8c43887ef01521c3438c84c51d9a31cc1b485c1082113169fd807105e60c149cc8e8a88231cac208441f81f606c4038805301fa0d0414980ad0ec621c43d18783083e0ab407d80a900e20cac0b2800d04a2098c9d68ed8883f0ab49fd8efd092a1a9430c8f00868f4e1c778434181fa4e8c11e80fc858b10cc26840fd814e0b1407e80a7036201c402982c51e260a84056876510be1f843b188710fde03ec78680650e1a0d049fd8ef728d610421a0cf131e1a1e742498ed6858b029c07d8f0d092a51a407d80a71e1a12540d88e17015201c4029870d1e4e3b84056876310e21e0c3d187ef058a3c1c0c0876f0a2e3bcc9fe8f171e1d0b1605381b101f63c3405480710f0a3bcc9fe834702ca05841f680f101ea05d47828e73009a142c09540fb814e02a438686cd0d8203ec23c847d090211ec75c92fb257606041a092d70a523b9c1629466868311f4a2042c5862e3a5419582f918450606386935281f703ec0c080a90e1a0b1420f93fb06821a9c3958cdd0f320caca37434181f6107c9fd941b00e2014c16281b1015a1d8c43887a30f0605441a0441f858a060420f872b047a51c4775441f81f64c5c16243419e06503c74842c5814e03ec0c080fd9e0e3c4c28b82c481f70604054807100a61c341a0841f27f651a414984a10936127c0d88e191e423c9477c80ad06561d8c66d88710ca6195c39487830f461fbc74e81650836003407e80fb086e4fd4128441f836201c4029818106820a4c056876310e21e8c3c18f1103020d0420f86a1055650da20fc49f28810d060538f07093e18a49538ee0830306c41a0841f27f6506c0388053015a1d8c43887a30f061d8443787fd0152029c710818107de0194788870d1e061a9c262872b0b52169c77f441f868206040388053284a107c0d880ac883f1d9442f87e1083d1e761628f1286830604a3481b107de01c40298341053202b43b188710f061e8c788834780e2014c0538299015a1d9442f87e10ec621c43c1824701524ff47264341814e3c9c1a0818100e2014c05694371cfe0aac3ce8ed28683029c7798e7f055638720c0c1b10152029c1a093fb03023884a0d807100a602b43b1876510e2217c3c187a30fc20d1c788c32b1d2302a4038870d02ca337400682bb04a1388638693fd1d223c4a1a3c70d1de63c0c3538de90e561a4c77f943d09323bea0c0c1b1093603240388053068e126c1a093fb0192029c03880531de60a4c0c043418362) (ReplayFast.packedGroup 6 0x105c9d087410b820da22a1c2f5285503ee07e834101f63b9434d86171dd903ee17a82fb00f24c1403286050e1a05cc0788f27047a0bd478493371d1a03ec03a8742885b151c2a192a2868303f4a3480fd06824c143e382f50c0a1a84155842d1e6d1f1e05380650e1a06d40d582491d0a16fc2d3460580ca035c06c93571cb510b61ba848300ea3c9c386807900ca05cc08080f1260a014c05687630eca21c442f87390ee650e42168e89288a39ba216c70d00f201940b9810101e2014c0fe8013007208f4739434181fa51a463942fb814e4ed207ec2f5014e0194029870d017a030c0648479092a128424f87c704920bec9828173005a03c4080825f082603f47838f211d2639e403a8143015a1d9442f8773047a04cca258ee481fb0bd406480bd0e1a019417d8173005a097c2098101260a029c2508249092a030c07e82310c0618641a0441385320a4c77943419c423cca07ec2f5092a4e8479b847905ea3c9c05384a1049212543e380c901f90bee05384a1049212543e3849f08f203247538eaf1d623ab414980fc85eb1814032871d0e1a1c6c1a082f527f60a942098a830946129403e842d0862516497f42f58682029c032870d05ea0bec03e92d708623ab4017817285f70bd430294250682029c61f806505f6104c151882b1c264ce49828efb1d1606d43ee482b8546029c124869508ae1f76386807900ca05cc08080f1260a029c61f805300ea121c32a8edf1ce23a2c0a182f902661dd44258767015a035c0678ebd266a395a34ac0a704921c3403c806502e60404078930500a63c0c79c8e4d00e650b43ba884b0ece385c05642fb814e3ab475b8517278d0bd630294250682029c03280530e1a1a54206807d085a10c42198031005e0db41be92f71d563adc7509377007a0fb424583d90fba1f7c3f2886f10e2206c3eb87390f3e0e741cd93e3014e30fc33285d31c22014c9a18ea503fa4e74009823b05f60bd426e882a8d2b0d0438680651c3a169c30280a7187e1b343608c73260a104c18b82a30b7614cc2df87c7275e1a5472a83ef0e4e195477e4e5594fa0d14545469580ca4ebc98280a7187e014c74d8f031de23b2c17c86949c3b18141a080a700ca1c3470e807d086200bc97b93c89c3b18141e594250682029c61f806526da181c20982a31d0601cc9e6870d00f201940b980f1260a029c1248e9b1de20be43a18e1781ae033c70b44138e3a1c3420944a3814e51421a0c605014e0d04326824909464feca0d80c9018618149fd8a83260a1c3405e806502e600b4078932502ea11e436686c127d20bcc1888e1d25fa1f1c74b8efd1c9f01cc3a14e1d816e03240538c3f257e0b4c1a88e1d1c9e19549af4e4f9d364f947654e1d9d164f9475e4a83814e30fc0328eb11d6e4bf49d544a38682128c326c0c9017a029c61f80650e1a124c77184991d623cac0b98655005a097c77e44a38c0a0d04064806509464bf478d44a3814e09243029425019202f461f80650e1a31cc9828173005a03c4080825f081e035c0678e831c2e195476293351cc10d0623c80c9018602f430280a700ca014c38680db15060d04124864d27f6506c70e930502e600b407881010462128c20692d7273e3a4c73c8073028602b49f4876505e64d3a251d3fb014e129461f84a30c3e3a0c79d865508af1cac22b464d814e2a0c1a082490c0a50947274341819202f40538c3f0c9a145c24c83410caa3c82727c0db08f2032405e806500a61c3470e930502e600b4078810104be103c20692d7273e3b947498e7900e60be40a19346881f11e40538c3f00a6103c03980ad0eca217c3b98e4d0caa3b9c74a8e1b1cf539360298e9b1d02386c778440f88f2032405e8053081e3b7c745807505f202b49a493969c3b036c23c80c9017a029c61f80530e1a3ab475b92d727563abc767825b00ea3a7c7278261015a00ec21c9371011d2a0e06480c3017a18140538c3f00ca1c34541930502e600b4080825f28360d1c11886031c3a12647078e2187de036c23c80c9017a014c054840f1d2a39ec0398039028639d270ec6cd0d8218145419305068e030c38680bd00ca05cc01680c904624fa4188860304be506c1f780db08f2029c02982491d0601cc05687610eca21bc42f874d0fc20f4c00292bf275e01aa1a3c0c9017a1c340328173005a097c08080f1260a029c61f8e1909320d1c707c1b51d363a543d9c6551d150d1ea0d80db08f2029c61f80530f66383c03980ad0eca217c3b9834700a6182474d8e811c370be49ca47b381b611e406480bd00a602a47978ee7081e3a543d98e7a9c334c1472e4e179d964cd473347b380e607f417c81430f65383e78186091dbd2a0e0538c3f1d6e31cc9fd8a8298e7029c9df4a83a75612649e34607814e4f22302c2a70d424f8405386c10d96128424f86070c0a2a0c7584607814e1284124849f08f2030c05e93e10f8e0a9c03280530e1a0d04756807305324c140b980ad1d2603c408087651cf2217c0a187730266181c17c8ee48c0b029c250849f09361b0436586051d5e2a0e982852a8c0b18149fd80a70942092423c80c3017a4f843e382a700ca014c3868a83260a05cc01680f1020208c4301943d01521f8c14c884b1d1639c43ba9444950718149fd80a70942092423c93e10f8e0a9c752829901f9181605384a10492))))) (q (q (q (ReplayFast.packedGroup 6 0x606053871906ca107c00d81808c0b019471a8e3f0e1a392435385c10e4d06069fd818101c601dc0328e3500ba1c3438d82ad1c5e0a14131809b1756078496392b2883f18a4156805d0d821b2c117830527b106060328e351c7e1c74386871b050e388c30282670b822ecc5d58473030103f605393fb01f9103e0b080a701d20a94169806506b638da12ac2a50c321a720b0c0651c7e029c0b0871906d24fec0328e35083e51b4326416182c2029c20793fb00ca1c347248e33090e19541958cdb04aa21c43ef87731c7601949fd8e330656195467c94470c3e391a3b9c48706ea25dc67c868907b1103e20780a7054a4e9a251c0651c8d103e20780a727f64f842514629893e18a2251c0651c660cac251476780f64a823b0c31706411d66651834518811ca619f8cc288af0cfc22b472780ca38cc721832b0caa4f42353c06507fd1a560328e2c8c9b01947248e331c5a195419593b8814f029c303c54300ca4e44718460580ca1c3495987991c45150e0328e34898b1d9c056441f80ca1c347198e351c5a4acc19584c485f711ec9c04181882a2e9a053c34700ca38fc0c09425014e1c7436686c1083e0c5c2a181bf05f63b3c0cf807100ca1c347188e291c9238b47178e2300ae0be4243804102f203445879373082a2c2217dc6cd0d82107c18b818105f5150e0c0840e89471c6438e85cd00ca1c349598e451c8638b42d68cd488af1c346158c23082a307a218c0651c910bee0328e3306560bea20fc0a7018e50140e2840e814f029c1a3c0651c55029e0388181014e01ec151825f0046096c1308ecf0362107c2168065068e38fa216c0ed0922032a1a3c0651c92121c7188057068d107e053807b0546097c0118ecf04b609840c0807103624db49b180651c7e0d1c207841781da124c065440f80ca39241ffc72b1c8906060328e2b014e0ffc24f818087ff0a8c350418180e206049f080a700f60a8c12d82611d9e091c9b1946300ca38fc1a3c0651c62390c7178e23053a010421c80d50493500c04740a7814e06040d88250830306c47648248814f0604053825101fa1b34360831719b20cac1a38ee71d2a3cbc02b81fd01ee0be46158693044e1e7c40d877702710d1e19586cd0d820c5c17d434195fe0d0c58a42fb80ca38c471494091c910bd63948323065210b20c0c0fd014e0604128d44f1d510606032870d0d921b047188e3f1c920cac32a8cdb256614a431b937d1c75029ea0280651c5612840328161014e39120b0c0651c7d029e24f936308f203f466c9343014e21c43b187df102e02b42a4849f26c611e49f080651c8638ec1ba81810b31029e25084790fde1e8c3c1854900ca38c470681fd06563a7412b80a702ca3b540b0418189720f4209ac0651c5a037c72140fd80ca38ca07dc2a705a5029e128800d03fa059477385491dd5019617a80a701f603f49fd84130302019412484990a361f1a032c70d25ae01f420680a700ca04d497d8ead02e600bc218849908ad04d6386807d00ca014c17d813502e6181401780f1020210c42178479091e1264219879d06820d1c3ac80ac868f014c3b0876510de217c3fe8773068e1e1474b434787de1a9c260434180a63c0c74d8e811e6a01cc01c81431d1d04d6053805302690bee0538053260a04d675393431d6e036424580ad0eca217c3f0813528f20db41be945f1d55060624d946881fb0bd438680fb25ae103407e9441030103f617a80fb01fa1c3403e806505f605cc0178431068e123c24c8f1a826b126430340fd814e019424d9479005e4bdc9da40fb814e30fc07d834127f6128c9828e0f01f60d049fd84a30e1a01e40328173020203c417a8605260a029c61f941b01fa014c09a92fb1d2a39ec77d814300e60ffc34b80ac87ff014c98d413581f60d049fd84a30e1a01e40328173020203c417a8605260a029c61f81352836014c38c8075081e0ffc0568485090e105c23d8e811e723cd40a185c106d23b2c1ab8aa487ff029c61f93fb081e014c3b2885f0ee60ffc32a854287ff1d9442f877300a61c9a1a0c0fd05ea029c17d9305068206d412485171d250d0617a80fd06823b040c0434181f6509417a80fd05f60d04123864d07fe121c20f464d80ea1c3403c806502e604040788605260a014c056876510be1dcc326823d274519360298e8d1ce6386c77043418fba384c34a40fd81f60bd40538c3f01fa4fec25193050c0a383ca0d84a30e1a01e40328173020203c498283cb26da029c61f8053068201d4056876510be1dcc207864d0caa1c9ea228e808c9b014c2a1d4451ce1103e3d98e9a8683014c77d8e951cf601cc0a1931c826b3c2477986551e2503f607d82f5014e509407e9305026a09243e383470c9904d617a80fb284a03f4386807900ca05cc08080f1005a1b343609305062e18141e5936d026a0d042d385bf0a6616ec9d78e5507de1c9c79a8ee900ea39b21a0c0fb284a0bd470c80fc826b032412f840e81fb0f2c36086c90c6e4db40538eb71d5e3a8430480fd0692385207ec075014e3a9c06c8e6c81f703f4a3480fd05ea0bec98287c705ea03f417d8079260a0194302870d02e6040435082ab01e23c9c02980fb06823b7c7448e6f1dce01cc0a181350eea212c3b3882b01590d0607e869b068208f42a1482b8d9a1b0418b82f5014e30fc386871908f6) (ReplayFast.packedGroup 6 0x22e01f805501a2022c0b0933f0ea9022e0c1808a9c57160c0d14e29807a0fb41e98411882201aa713d05d088a461a711c5770b0205b400c809c9c43168c27385589c3f0704083816a9c3b19ec23a4e1b816e02d43504e19821a05aa70bc1c1027d38560da82f90265384e27385770b361562708c101037606440b54e0f859e03242684bab81d22eac9ae4e0d8b8e1c92313c0ed059d188631086270da92eae1ad80e92682065c0248281013a21cc2c28baa98e7161c3924385870e0e1436a4c3f86fe0f025d5c3610e492a0e1ae872492ef13642a6488385be0baa43fc0ed05a521f61fe83e690f703941694879854e0b3a43bc0c503d921d62c2872490e704ac08182ea90e30dbc1e8479583ba02349bc879490df0dfc1e248678ae21c5a08ec76d0239217e222808c90bb1c2432547b98f721e1242cc6030c91215601883c290971fb49ef411b82360772422d3892826057a41bc837027d20fe1b783d2907b19ac3cc483b8ffa12fa41bc10905d90dfe1c0837f0da920c63cd87ef0b6120be07b813890571c24324440f8092065c20748278dea0c3a18ad34b02710c3618686c7062920963d3941d069d09260378248903b03449b9461180be1842054c4830151206e03993f2875b01d41d64819853a387a40bc48526b505860d48160885b017c216481383525042404c70d259901ae029806a811f01bc047409180de02420afc07102bd0596038816487ab01641ea43d380b20f4a045c06f0115107603a841c87a301641e843d980b20f621ebc05907ad089e02b82268273015409c413780aa04da099c0550265106e03a841a811b01bc046480189664a0a27dc6db09f513fe36d84fe89fb1b6c27e44f98db613e212bc07304ad108603a842089ef1b6c27b416380e2058a3fdd289250d17c636c85f08bdb1b642f645ef8db217ba3fcc86710751ede43387b68efb219c3be47f790ce20ba3ccc8770f311fce43b87f68f5b21dc3d6478b90ee1e2a39dc85f0e751fb6437943a8e6f21bc39b47d590de1fb23e9c7d50fa51ef63ea87bc8f631f543d847918faa1e423c0c7d50f011fbe41388248fd7209c40947e9904e20223f0c8270ff51f7641387ea8f1f209c3c747d990aa21123e5c85510791f2642a87f88f8f21543f447c390aa20c23b9c8830ee51f06441883e8f7f220c41b47b38f9620723d1c7cb10011d9640d87648f3f212c40c474590e21d1239cc8710e711e7643887d88e2f21fc38b479b90fa1c5a3ccc8750e2d1e1643987168f0721ec38b477590f21c5a35fc85d0d7d1dce42c86be86771efc19d47658f860cea3a2c7c10675004e3a280128e7f1cfc009473b8e76004a39cc73900251cde39b801282bb069c0ae476380ba4fa23abc07b25c110a603e8428814701dc051409f80ee027a117c05d045d10ae03e842a885f01f4217423780ba08da119c05d046508c602e8230846b017411a425f80f6097a12cc07b04b1096e03d825a84bb01ec12e455b8e1a156a2aec70d0ab9157e386855e8ab31c342ac43e780be0f9a09fc05b027d027603b809c813701dc04d40a180ee02820b6c07902d905ae03c816a82e301e40b8474180f64f8a39ec06527151c9e0328e448d4f0194721465780ca38ea329c0651c7119360328e308c530194717460780ca38a2302c0651c4d17060328e2288af19dc392441f837a016c98a415d80e203d40bb815c8827118c268440f81c601dc04e809b03de0bd40f643ff8e664a521e3c05b037a04fa1abc67b05090bee17d817902ee40d217dd05d02fa42aa17ac733252d09562e282538b961c920b9c1bf0b7e07ba0b7c5a709ce157a07ec81b0f9102b63e587f2814f03f4053806502de38fc03a81bb264a06440ba9335260a01943868e351c524e4c7118e27052601540da803f02e6022c3ab88710ec60bec0568e43090a1704722417380ca098413393b71c6505be0328e3f01fa05bc9fd84130e320da40538075260a019471a937f1c5238b402a81b506ae05cc71380f30282094c0e18e45090a4c72129c065260a38a402a930b264905ce0328e331c6a3834386871b27620404711828725ee099c9e78bbf03862e8c329865705ea39120b7c0fd0c0d05860798141026503f607e805d014e4c1403c870d0d9a1b040b081bb02e600b49f4831106b64fc20b0c0a7260a054436686c102de0c440b0416f814e05440b78161929203f49fd80651c7e38cc0b086551c91094601783c682df03f4152805d014e019471f81611c9205bc1ff81f780f2070c20b416f80ca4fec7198655090e0a649828e2900aa38b40d58075026a02b43b188710f460c640b7826104a607ec717416184aa128a07ec0a700f21c3407e81bb02e600b49f180a701fa4c1436686c1062e06ec9928191266a05444a493050d9a0584176418180ca38da0b0c35b0e82019438e871b1c6238fc7148e3305f2105432a81611c924f8423940fd814e4c1436686c1062e03f20b0c457186503f60a88949260a01e40328e311c7e38b4714829d03560be407e8e490caa38cc151825f005a4bdc0e183fe81fb01d402b8065054e4f84721813508f602b43b2885f0f3603f411381f703fa097c71940fd854e1cf2053c0a727f603f412882ad0d3a186475a40fd81fa0cac2078161014e4fec032870d0e3638d43028181083e326415c82851755107e032946d2565)) (q (ReplayFast.packedGroup 6 0x8ec11c8fd09d8302ec014822f00f6466c4e9d1a7047a3ec246fcef1063e3c1c00f8f011e4a3ca4198826113a6246c46f8a0d02ae3c7478a89f7127615bc79048df866201ec46888df11d21b8c15d86f90df645d443485af1d8127f678f89fd11a13ca61258ef5138d3c9679489d31e2f3c9478b4f2981760984057807700f601e4826913d1e4f09c4167914a9e4b01dc03c826b04c6413a790c6e30df53c063998261017602bc1678368941b01ec7808a0d02f205f48524a0d9e0201dc03d902b02ee415a4fec07700f641840bc916093cf01f405349d384c23bb24e3c9fd11c9007e03b8079003e024e2c181e9033d007e05d8029045e0cc405e80b9003e01f403b807913a6271c2c4809303420d6c1af8113024e029c39286610cee279c737893f1e4228324f3c0bb005208bc49b89e71e4308547904e6f8ad639ba4e9c3310dae19d44e98e969cdf1b5c3cd87750fd239ba791d3032519274e03b80790ac215c42b681a1024e278a4e3c3310dae01dc03c8933139a4a3443289d30eea15842b581a1024e271a4e9c66913a53c8603d8f1706563c7e87a82f923353c5603e80790af23c52783cf0713193c76013801702553c6612584151e313c6e26c84f89e33442c17c91de9e2f01dc03d8079209244f4133913e9e2b13842af4f1180ee01ec03c828305120d6c787c723033d3c3617c8f770476437a784cf0905f2423486e8183207d183e30786d49e1301dc03c9135213a060c8254ea38f061d2435447b980f601e41968ea30f71214e42987829e0f0d144aa4f058f061f0c2f64f03842a238a780c07700f601e482691370306427a77fc5d30bdd3996732865a93fb055c4fe4efd8da20bba48dc91b148219bc48c491b8cc619a448d4efb8cd2252a77cc4d308e53bde2c7854e9deb01f403c8ef389ce157a778c027017204fa776c0bb015e0b3a775c7490f053ba626c8805900a1dd275cceb909ed1bee36b86fa9dcf0aa410382309dcb083410786d49dc720842d94ee180e60a3c3b4442189060dd41ec8e5108411cde02b81f90e6d21f61bd887c859703a41ad82ca9dbf121c1ba860907b13b7621594771db715ec29d4ed980ea12143f64ed7a29210fc8a24ed58b02116c3924ed381d206fc0654ed189221342767c66b11c53b2e94d86f8939f3b244d78395139d3b261cb839113713ade724865a9d5b1aac754c74910d1104620883d09d3308f48144e8f81d6038c81b4e8b87de0f5a742c75b01193a063f7879a9cf703cc07b90229caf043497a4e4780aa4c7251dc5e5146b1bcc36a4a2f8bfe19dc33c80a29447125c7644a11a12a145c848413783524d3409b488b8fd6222c40887d90d0619644fdc6b70e5927ae296853307810b5614080e5013d0b3616a80b505991a5e1b381990e4916562ca86970e5927462c48099034526f625092b8933b4a44396497596360cdc64b48e38ba217ba462c7ef11151e3e39887248a7b1b7c37e453b89ce156a1e4c10102d5062e29e88e31d320f2442389750f1e01bc29e88e300e2062c0c6853b1d0a284229dc53d11c63a3c51d853b118a27aa4bac53d11c63a3c51d85730ade27ac29d8a1092271b04392453d8a7a27ec4898a110b1e158c03a80711cf6203c41085b11d1e28ec29b8e8092273a3c29a8a3a8a7b3a3c51d89130a7a28442b5853113d514f6489857d0e1a3a3c51d853b13d63adc29e89bc922728d42be870d1d1e28ec48987250e62267419f897492271984756891314223a2c7238a2313a21b6472b49139d5a19847478a3b00ea01bc0398a2f1d221f6429d89eb0db6395c3c189d11d52113448983970cf2288a756c07500e63ab43fa4ec987060f9a756c7c11d593b1e2f68ec58fee210a757ceb909fd0f2603a80731d5d0efe1df801d07913b0e3c18ec18e921ac275fc0e7013d3af6025845d06fa0f0275dc6d10bfd3ae63f4879a9caf198433d8e5712261f6475487829d6f1c442b889d11d6e395c33b8a2f1086288c2e987f7072a17b275bce8f14763ad63978724918b045c4624eb38b1e158c2d94e4d8cca3932758c803105a17b435d84f69d5f28d4756ca2f1d23198c7484eab89c2143a754c33112e93a9e1db850e8cbb19a43c287c10cb93a9637a852a9d431bd41884e8b80ea01cc330867713a228d45178e471d163a4274fc7830fb2197a3d5c7c10f553a7643193d69d370edc2ff4e99866625d274bc7751d2b21949eb4e8f946a3a3c36f807500e628bc7488e459c8a210a749ce7909f13a46341865c9d1f28bc3318a349d1b1ccc0f483669d171f043fa4e89904216c2742c1d111893a0e26a86f89d0326f425b8a349cfb178c0194e7b8b1e154273cc7e910d61be2402c80509f139ce1ce879d0ffd39c643186f89cdf219427c86b90df139b62598e698cda112a733c5e30bc200ca732c7c10f09398e27c84f702260e340d18477039212942db4e6189c2156272ec07500e6198c32e4e3b8aca38ea72dc12705dd395e33b8a2f1c9a288a723c07500de391a726c07500e6390a13bc21504ed392643288429c8f12cc2254e4590ca1be2721c5d30cbd38fe39987249c7713642a940938b12024c0658077033d38e62bd855e8d7f18343e586be9c6f012c04e4e358fce51dc1be81f49c6706d40d881b921cd38c69bc87de9c5f0a4c1508fec9c5b06d40dc8f8a82c3015440b92d30271) (q (ReplayFast.packedGroup 6 0x249633586830ba63b1c32c491985c6048c177490f8ac6163c2a6490b8d02176432c49098cf602641434907874a0ed401942518032094247cc673066a085415c82788147012c05148f382260bc2470c95f00d91a7e036895f0d3e007c37688e091cb191420c48e1883214dc32248d58d26183234fc06d0d3e257c32148d1a3ba47bc32a91f68d3f02ec014822f003e1a7c4a788d1146d1a7e00f80bd017601f403d88d52436495434f8a310caa497246ac0bb003e02f434f80bb005208bc46888d524b923663fb885091ab1a044a548d1844647d2454c6eb08331cc4385406d80da10644c6801f124a1b8c37c88a90dae23e44e988630f32261447c80bb015e01dc03d82cf057641cc136920e915323444b5809311aa15a42b988a891a315ac2b188a992c63c544b4406d868a01b2447c63b0bf11ee62fd86d105d5194610a85f08c9f12c435444198e62007c05d80af059e0d920bdc17b208a10d4820417b887210fc8904085817a02bc2694081805208ba036c06d003e2554040808502f624ea16ec6d305d905ee398801f017202bc77a857d03de0d9a042c07700f202144688f0902f50b6e74085b282f7021446888f3126e24fc05e80af0056005c29b892f02f6162449984cf078212bc1c8924282f71b6c2b18efb066201dc03c81a102263ba2042c93f017202bc013801700f205d40ab8531126e22a40f7812b03a2045c84c408180da14d44aa406d803e3bc403e817b0c9e19441a288d1127e23640368e13127501b649b85731df60cc436b815709b21e1440687c11c76153c2428157126e15cc77d888f066201dc036807b00f2253c4a5824b0832413487087b9010202140db86bd05ba0b6c32d87390d0e500246ccf151276055c03d8079229a092c4a548cd859e0daa328cf17012601f403d86510b1215f44e689f71432092c20a921691631fa427b46518126278c49f86e300ee01e40d081131dea1bf44fb464f82f6193c32848a58b1211ca328c01f068a0cc436b8efb11a23c5c49b856b0f361fa43f7856b00ee01e445281c9033e066c2be8650914b15ac03e80770b6e16cc2c588b10b1215f4499893b09b2229427b48b18ad601f403b807903421574328c1131e3624ea327c17b0ade0cc436b864f1df63a5a327c3310dae4a3c431891b0f3105ee00f88f302f6242445888cd0dc60b6448483330ae61b5c03e807b0df2218c3cc88d9120e238442d89190c9e194490b48e180fa01e426b84d91c72242a458c6e30126243c45884d911ca15f448548b18ad601f403b80790df2218c43588030fde238427c84f70392044c2db81a10b12241c452c445086a41f20bdc01f1e2a242c0bd85870afe23340ab88a482f73c54485817b119a055c29688a5919a229405c80af00f2243c0f781d1227105ee03b80791e01007e778831f1e0e007c0bd88b1068a23ca472c07d00f2135c26c855f1215238603b8079033e066c2be81131e36242a46cc667123122c603b807b05f622c446c88e9128619ac78888d10666237c2b98569126e3c5449d48df8dbe1bea46cc2fb116202ec014822f06b60ac44af8f110dc625c4330867b11b20ccc46f8f1d1e2a1bec2ba856913912366371807700f2238446c88e50df2174c4318869105a1d242f686b10882111437d83251d8125c603b807b0511257e03b807b11d122c605d8029045e01dc03d894f116223a633c8288916301dc03d8a2b11620a2246fca0d0656271a458c35b00fa01dc03c86610e4619ec0cf89d7148223a42e983330aea22c43e185ed071a0e5c4f88f151402055c7608f0d1dad22c636b878285f701dc03d828282f7007c47c817b1de20c7c78389250dc602ec014822f0df221a43a48f1111aa01f403b807b05060a24158835b0cc228344e3898512fa0bec32a86aa82f73bc418f8f07124a007c47c8f1111aa1b8c4f380bb00fa01dc03d802900f23c7478a89690ad208bc458896b0e6615fc39286610cf619e44af897d12e2261420a85d305061be437d82b106b6218c434882d0e9217b4358838d1c4e11140bd8ec091633c4446a8f1d1e2a25a42b4807700f64a3c43587ef11620a240e8867b0b6e2614259895e803f0c7c78389e71de202ec014801f124a08bc46f809312d64a3c78b886313fa258a78bc07700f23c262c38f01824e0682049c07700f2024a4fec8030dc601f403b8079251e15ac43587ef13fa25a426c86fd09ee044c0cd81a1039216242db895f086a111482182f920d527f62be8ef491bf274c36b88d50672237c4b5856f1e45274e334897c91bf2354371807d13a63c744b188df1c2625a246fc73311be1c942c0895f011201f403b88b112fa045c20a903493a71ccc3718f150afe25a439288df8ad20ce433086fa859742840bc9026803f0c7c7838ef1003e237c78080bb005208bc130807b2336274c03c807b227a02ec014822f059627f2780c0bb005208bc13080af00f63c247808fc1047e0b3c8ed4f01817601dc03d823b1e023dfc7a482cb1f3e0be40bc88d09e13098405d80af00ee01ec03c8f272099237e05d8261015e0b3c46f4ec1a07e0be482549c780ee01e478448df91be1c84778831f1e0e007c1b4824b017202bc78b89c70aee07ba46fc8df06b63b0478b80bb005208bc03d80792286452c11e8f909d830d6c05d8029045e01ec1958ec11e023f0411f91da9e03) (ReplayFast.packedGroup 6 0x2fc058805f00b6284478881ef03e60d7c79681432256289c88e4f2d89b612e477d805b14223c4405f80b103e60d7c0f783f1096e0fa451b80cf00be207c86b8a278a7e289c2c38f2b8bee1c92508c147028a2842788c05f00b643b40a190a8944f28dc06780bf016207bc0f9858706be25563928661147a291451385d312aa4f5a753c4df0b0a3a9a729c6df0e59290617c829d026d239e2aa85a68973017c26d805d1f8e016c7c384a9097202fc05888e71f4e07bc0da82f9053a20647cb819303223d447b5806f01e61d0a473c3e9019e017c26d853f00b63e1c25b8f35028207447b5812711cd27be33d809908ed136e25484b9096e033c1f783eb148a4f5c431886110d6200c94887ef148227bc2b584ff09ee16cc35c84db1ca605044634e53913a017402d80511efa1cb40d5829d1ca5290652084b7095e27541f48f3509be033c52293d710d61fbc97888e70b0a501c1db864a9483033c25b8a4527ae21ac3f78863105a12bc4ea83eb07de0fa44ef90031cee3dcc52083b7144e3cd40a085b30e2217b42e98a3c94830fa45204f01835e4c7a771c0bf00424aac0b64a41819e14fa51bc0c3017e1c342d38726937701747e58fbd04723fa24a0c12f1ebe3cf40bc8f5c825f04bc7a1817d1f1d04be0c181771e81033e067812f12821c244dd80c10162017c02e8a3723da0b4c5204a37818202c402e83ef1f860b4c7884a339f3e3fc24ddca330a6e02fc09780b103e62504384805d00b63cac496916905f243a24a0c12f019e250429b8a33146e3cbc05f80b103e626ec06080b100ba3f347df823905a63faa51bc0bf016207cc4968f2d13763eb24efc05b1f1926ee02f805b07de44ac0a291928e9f00f4035839d0f3a1d3a328c6730ca104be0978941819e14dc79a88b6825f28cc097481f80be207c1f783f12199207e02f8f6b07d63da2256c05b146d04be2988f370e12033c01280151e02207c2568537078a04bc4db89df1dc6282a097c537019e1c2440f89410c0604bc49684b7129904be0128015078a017c02d805104363e0c7f78ff1025e11f41b783eb07ae22544d989b90fbe0e6439c4941804a00541e2805f116a25047e082231fde3fc41f589ba9f8324b4771c3951fdd12b60678f371e02207c3848025002a14dc1e28fc1136e26cc4dc892d112a036c02d8051043e086c030823b138212b43358ee3071e43e4098c131025e4caa771c56b222a3ac40a28ee29f83017c7cfc3ef07e248fa780cf370e12033c29b8f9f1f8201743268731004a00548f583c51e020f027e0c0db017e02c402f805d00b60fc401e910123da05140a1847d06de45a485e83d103de065c3ef817520d24de442f4f9f80ba3f0a718ce3101193e4601280150bee0f127bfc66b05b53dde1f7901c9e771bb43854f398cf21c9279bc6ed063e106279ac8bf1df712dc4634a338dde0c6c77d4a21857e0d6240fc6391442207c25b894d044628ca714c36f1c513c2602f805d1f8e3b268cf823f23c53a1602e8fc9234208fc8f24a218c7218fc78449419282088c51048b593d2088c49a481f927a088c50740cf903e14dc06788b4946f28dc7428f6700b605047c14e8580b63e8c51bca37028a051c8474a37a14e050c874416f844e4c4c09c40cf819e3cd43848a312032465c02d8145225d033e06180bf0b4e1c342a085310162017c02d8025002a07cc0f781750afa28c418f8a372192065c0c8816f1e6e0f147f9924d223241fc8aa9243006e033c07b81af07da057c4d987871d923a1279bc73101860094780842a946f016c7f98143223122d629b88b5146d3cd606180b109a63ba245ac537103e030c0588709116a3cd426990169e6b3cd40a291989e6b016c8984f3180b63e2c7988faa916b02fc05888b49e6305047b848b5863e07ca40fc8b50a6222fc45d86e50ad616c440f92910e5a1a244634a379462495a45ac8b5118618f431c8531146d3cbe1a1898e916b3cbc79888b51e671bb420c48b5916a229a798c05d00b60c32797cf2f0636229a797c31f116b0d0c45a4f2d927a07644934f2b936e22dc0ec898e9e5305140a390929e4f161c2c483c09e4b030405882d29e47017480c8f1fa41208ec8ea4f1d80be016c88b8ff1028a45fa788cfb504723f82786c23d047646ba784c92d044626ea783c6791d760baa780c021002a19dc392858902560bc277dc05d00b60b7c1894ee980b644647f98145230128de45b88c7117e230451b88ba9daf08ec80c4ec780be0174760c5df0c65389e02f8ff1047646f2520c05f1fe208f49124a378ad624ce4998e889463030c05884d294571d4c3f183ef07a200140354a198d9e1b4c108439b88f610d420d839b0fb71f6c3f84a0da5a20f9a500c49f07cd27f68b683ef22dd27c606380b703e51a9605b80b50d49279e979822e93c715240b2482f835e20ba1c4c4e907121b524ebc297044d274e0ca83c8938f06d409c49858af610947104845835e03dc0bb8141108925ae0cf8e2b02024bd24b4c7830fb21962408c7d91021258e02e82310052032a4aac863105a17b24a7c4df12971bd436a49378ce224da4a1c395127f174c2f6493b8b06173249bc3930bd9222e331858f11161aec35c884190821962445c58f0cc6222c48749338cd615ac497c3951d61223e0cf819d0092027a3e4c5df111d113e3c187c9089d)))) (q (q (ReplayFast.packedGroup 6 0xe3402d8f65100e27fc50289db0dbe1be4431886910061f2c27d84d70d7614ac37889f921731a2430549f380be016c36786c30a55201e1f48fdf00be195c01280150a160f044dd8707071a42f44f9856509fe42e440350bd871a1b7c37c886921731f1c03483f49ecb22ec7b288c8a16f1b7c73c50998e4a1c1c29f503f9cee1c1c4dd50138be638327fac5c914613fa60128015078226ec2e587050a7d3f7e1bc858b00be016c1758fdb8da61b1c295474b8e9613da7eac23d24653e2e75493d68be7030c05885f29eaf0ac411e8f089df7019439249cb84723f9a4c0c581078123f611c8fe491ef23dc19f88fc90b321644c0833f1345216615e8957133e092c3418fde8be71184268437990b20de41f489cb0be616ec2e485c30b8e3fd47d5901d0e4e1c2477d8fe91eba1c9277dc05b1f1606a406e80c30162134439389bb20021c94219805d1f960a4402f900b01820144011909f0cf6119c80982591eae120c7ed804304ce09224ddc50b216d17ce4e5885906f20fa40128015213217cc393901707d6400428583c1216a40fc3998f25137517ce1bc8859139642641f485bf0b7216f42f983eb004a005485c8fd503023bec7f750b980ba009400a864d1df63f1285bd0b5207d3f560618025002a3f5485b90b90a160f04853903ea173194c39250b78162005485a90030e12192c33b8679013e3edc0208f4e9fab016c85590b520063e147d281a901be1c24047c47d00a242dc7ea8073052e1fb43aa864b018602c401280150cee19e404f842b1f6e3d3c7fe826b0872023a85bc0c10046096433c864aa16b142c84850ab8e4a42a60618025214f51e405345f393960de442c8ff30be640624f2d011087e3d522f9c7090d4e16f42dc83e90e4a0ba428c85110be527164e789c50726279284cc9cb00be402c28889cb00be403442c900b06f20fa484c50a58aca3c6a84cc05f1fe21c242de85b90cae146439282e90be71b542f9864a939721644e5852d2131427e06180b108aa134284cc3ed07e201941f480c30162017c02d90990b7617242e185c7225246440a288bb0e4a0e5426886771181426602f805d2127480411d91cc9c4f389c8f649cb90b2272c2dd85bd0b7214b403283e900be0174392909121260fbc8fc823b2389424e02e91fb0476471a848c025002a0f1433b83c0a11f46141f791889df7142c1e28efb0781415e93385c923153bee33b903e9397017c02e89cb240608ec8e749cb87d20fbc4e585c30b8e14b403280c301623bec93592450e121c947b3c4d11e5b19dc3254efb80ca115e0128015078a115c1e049cb80ba481c11d91d290b33cb477d8f67019e0de41f480c3016221644e580cf1ee30fa432449cb819e0de41f48e771e5a0de47b38f711df6033c1f4905714623ffc50d84b1139641ae835864aa0af033c1f4837900be1bc47968f671ee23bec50e80c3016201741f584d314363f249eb88690e9242342ef86370cfe415c11c86ae9ee33bec06783e9018602c442cc85920060fac2699018933b1be44ce88609ecf3d9c7b88f2d019e41cc02f900d211b0fa4325507380be0fa480680c30162134c50d90090962272c835c6771f1d3dc61bc80cf10b30fa473b437990b20de402f8f6b1ecf3cb477d485986f2017c7b5885921a60fc402f8f6b00b6424486a85bf2152051486b90c70e12232429688bb0b363d9645e93d70aca218c40184fe9e8308ec85a485980be0de486a85bb20b50de61bc8f2d10b23bee03488be90b30de41f788589c4b030c05884d090b3017442c90c3047642e242cc05d0b763bea1bcc3790a6a033a1bccf711e5a18141f485110a320de429685b90b7616f47a043799ece0fa450e905b1ede3dcc23e8e251eca216444b8379141d3d9605f80b101be03847af93611ec9389602d81b51eb50de6100805d1ec6016c7ad8e250c0a014483082fd1eea0b5c307420180ba0a747b141ff840207fc3b942fda6d24d941ec800f06f20ddc3a182fd1f214186304829f26d24d941ec800f06f20ddc3a182fd05ee3e4637c877310c13d067b7881f1ee63e443924f2d8b5212e47968f4120b63dba82ec7e326ca186c9b480072711416e1f48a309e8316a425c8f2d1e82415e1f480c30162134c7dd50518ba619942f7504fa7ae23227a0cf2d07d2030c05884d31e8141362ef85faa07f008400a92ab02551f769eb83f70fba21aa7e0c6090d46406a7a0c4b907d2033c73b90191e823f9c7ae8f8f8c9619242ef85fe9ebb0304058864b0cf20b3a7a0c05d04723f22796c4b907d23cb47a08f5d07da3e3a7dec07110393e3e0678e77018602c402e84d3047647ea7aec0c30162017c02e84d3047648027a0c3e909723d041f680c30162017c26991cc9e833cb41f480cf1cee12e406180b109a6471a79ac5d10bd918d626990da8c6318d436186309e5b12e41f48a311e593cbe05f80b103e53cb602e8efba18208ec85b4a37a22a05148be4a11a49a136e1f6924289730fa4067805f09b612e47f88f9f142239dc8634a1189b6017c25c8ff100b6445c0a18efa92ab255489d817d20b525560c1817720a112e625c83f109b612bc25b83e9019e017c02d8efb1422255473b911d028a46124aaca37019e02fc05881ef03e606641af8a2712a93c4640c9156944f1c9433b89d494233bec25c83f109b612dc1f48a37019e) (q (ReplayFast.packedGroup 6 0x111423b8f2513aa26441458fe5057a24124e9c70900be195c0e4858b1376173438f8f8e9377171c4dd8724938b1c9406180c10162017c028802309a210cc33d845504b2401c7eb8485052e092413382cf1fc90b4629682d09377030c058846709a10b461bc858b0392004410088f705a20fa44dd8f730a6a20524ddc01104020de401080150256162c0e488f705a21c7c2e680bf1376119c22a819f1c264bd24ddc3e91c4923de01080150b8615fc2c1812b103d227e02d8f8507d63e22168c3790b1627cc008820111361c9429685ff0e0e227c168889c913f0fa47c79002913b0fa44e242d186f2162c4f980110402226c30287250b8e207c01080150a5a17fc09587330e0e030405889ef05a222744e58fba913b0fa41f5864b2005207e40f8f6e9137162c02f805b2751205638f8723102a173242cd3d71d521aa23c9c3e900b6181c7c283eb1f123e342e185c70e122162302c20100220fa402f805d1f8e3f0c7e283eb1f923f342e185c70e120174326885884030fa402f805d00ca080430283f10f2647b485f9201240a1c24518889b0b8e216640a87248f271e4c42c889d0b8e170c77d489da0b621663c9860507e2080400883e900be493442c92709137008400a85090256160c29f48598e123e3a40ec6f10a551e4e3c98605007a0fc4100801106f20fa406180c10162017c02d80510046284488b909f1fea06dc268924b22fe10cc33d8467090a035c12c907b242a0a5c1248267059e48923c9c2010f26017c11d91d08f2718141f8820107d21c247ae8793102b030c0588f668f27017c7ea460584020194008837907d2017c91f90cd0c0a498438488150f2646142e285cb0e4a017c02e91f91eba08f4915479380be497c23f805b223a05143c9481580be497c23f80db00b6447440a908f0b5a051445f481580be01748fc805b223a02fc05881ef03223c42302c3e9018602c430284d2900f177c2fc46058022080402f805b223a17248c28145094a48fc93083f30e121f1c464886927ad0806034820088c70a4440e420187de0fb41bc801107d2030c058805f0c0a080450884d309121e4a100c37907d200441f683ef0c0a122406180b10f26134c867801107da0fbc06180b107d20de424486050f26134c934858b00ca118c1004793836e16a429a852d119222ec9eb8863100613ec26e84d90c6b4e242cc87b30ef1118e4f9805f00ba016c378852b0c66140c3848463216e2322302c05d00b6440c11d90fa88c722ec17489f30de213ec26b86d484031c247b8401186f2162c02f805b07d2009400a80110782140429586c703f3142c177401186f2162c02f805b27520fa47ef81f90a16008400a8025078a42d41bc858b13e617ec3848e77025616244038489071a26ec7f490130e663c9423182010c0a1d847b2863500211d8602d81ad036e3de231ac63503f2142c7ef8021002a00941f483c5216a0de42c589f30bf61c2473b89bb04021ccc095858920263fa4174880700ba016c3b087930186030435188590c12205242cd01b01be3eba3c9c05d1f92037c7ce40118e661224028879326d24d949a5939b0022192240aca390a7a27a2008c05d00b6180c1ec8321001e00441798139044e3df23c9c73305d23c9406180c100ba016c71786a30ec31bc43b0463586f2201c24481f907d242d42858021002a3f7c0958025078a162c4f985fb0e1239dc2c4901313761ccc7928463040218142d4838d0186030402f805b00a227fc4ed8a0527ae218c434886b10061f1c3bf84fb07ee052c26b84bb036e14ac2cc86f10f3e1a8c71784c48c0b16a42c4858b0186030405f805b00a2008c2a0853b04be274c3508e2d050a38bc2cc88f70f3e21642628fe701aa3d2a231c07300ea227c44e93d710c64c1c748889a8403201c7ef81f90042142c00a802507d20f1485a83790b1627cc2fd87091cee04ac2d4817509120e3410080d700d206b47b281dd0a821e4c40a859884030de440381f90a16008400a8fdf02560fa401283c5216a162c4f985fb0e1239dc7f48589202626ec3998f2507de017c02e89fd047a45ea0fcc3e90c0a080431a858103f2404c86d41f986f2201c7ef82010c6a12241c68709144e3dbc4f683f708c617243e38f3d1ebe21a406893d7148a07e47b04a279fbe18d41f485810e12289c51e805d047a08fc8584a3d80ba42ec11d90b2944f18144cdcf5d1e8118d61008fdf07d2266c31a860507d228c43848a27218a3d7451e8f4195063c9251ec5072591289e02e823d218118d606180b10c69266e06180b109a63dba100c379100e12247ef83e907de3dcc4cd83b7040216a4964420193da3d841db820100b63d6c0db860508660fa40288a3d0e8e035406f8f3d1ebe11a496485cb144d1d1e3a384c2947b12ec0fc49ed80de01d479e845d1ed907e602e8f6303f2080402d8f5b036e01449b4939b13da0be411349ed8186030430186890d463dd24cdc80707de3f7c7b987092119201e403805f1ed601747a090be900f017c32b8fdf071a0de42c583e900b6009400a850b078226ec81f87210e0e1ccc4038e130a76155c29586dd0de21bd44cd93d713520cfc4c4499b90c621a440187cb133628f435d85d909f627b251ec60b21721a4c51e499b933625cc19e8944900f3f7c2858015004a0fa41bc858b0782017c32b89bb0e0e) (ReplayFast.packedGroup 6 0x16a40d480d7018202c42098e1526961e5c0ef823b06a20b4c8d8474b87de459402e823b22dd089601f83ef002203cc1f482250a0e22644098025002a0f04219803900ba1dc49bc817320da08ec83242258ac200fc1f783ed13da004405f802124d21c2411285890af616140b69159108a05dc47588db27ae13643a548dd900613da112c03f07da0fbc02e91fb0352035c2b08011007203cc0618051004a23742be842924c601d424183751026391c3b887790e72503411283d891bb27b401f83ed07de49a4384805d23f6035c00880b100a2005404e908300de060c46e88eb27ae21ac3f785b10912290251ec5491089289e11d91b694230ac411e8e84940b16f4392411d8ade04743b849cb9f764afc4e5419b822604bc0cd88a093ff037472347d18fde1f424fec677255527b647980108827030c05884129133009400a846913d912e622884d08953171c2e18724823706dc9c4403f895200fc008805b00be445c0a180f307d2046c7fa924d01b612e42df8898897312a401f801100b6017c88b814301e60fa408d8ff5249a036c25c8899a49e06dc23f805b00be445c02e91ed00a20c3414e82f911224d1a25cc4a900be0fa408d805b222e3fd4926805d23da162c25c82f9061a24f20f6c0bf016200540f681ef013a17142358e3e895300fc08d84a91131260615e833506b1255693083f124e112a606092be84ab0954797411b807e017c02e811b22da08ec8b1411b8236226401f411b80be017471384a90f2a00fc1f8898112aa00440a380d700720fa44fe80f30352046a3cac5a90f2927f602f865700b6009400a911d22561c24793899a89532554254803f0022017c02e805b2402449c0798f2506a20be49f2498192aa00fc008814711412556254803f00be0174849801102ea00fc1f8898112a927b628383c0937715ec2394981817e00840b5495582ee05d402f86570162017400a8955228e454c8ab809d08d211ac7a0823d22a123f63ca88dc89530fa406180b10952134a44ccf5700be3c2440fc23b236512a6254805f0cae0fa440ac5c3137512a601f8011028e044c71588a1017e05d4010805f002212a44aa816d0aee060c83d83e9103e421c2dd87091029207e02f86571c1912a60ba80b1002a02742c0805f0cae0fa44dd403f80be195c00883e900b63fc47c380f3007e3e9c0a081a927124d2c3cb84a9103e40242e188fd01a2226247ec5c30b52017c02d8f870352050432b81dd030622664dd8f50903f16a402f805b1f0e06a4079814127124d2c3cb87790f66195c05f80b10042005406f81dd02ea060c0bb8f511f2e027404d816d1c4619ec2a087250b7a402c23f85988953017c02d8f8700223fc401f8fa7035203cc0a0938926961e5c1f48a312012037c3ca81dd02ea060c2548f508f2b16b425c44a980be12a43ca8fd68953037c02f805b1f0e06a4079814127124d2c3cb805d1f8e02fc0108073052e391c25481dd02d605dc7cb47958162005404d805d00be3f1c13d819391fa3ee20b9c18301a2023201fc05f00b63e1c07983e9007e05cc518900882e73cbc02f805b1f0e06d402e8fc706b63f9414882f902e603843ca8743103201bc7cb81931ea11e5625484ab143500fe02f85c900b63e1c2df900b036e402423f85cb02e6160c02e8fc7018214b401f8f97257e3f940708818807f017c804817500ba3f1c32b83e9018201440c98f510e4a01bc01f80d521223fec42f92bf0eaa3f9414887ec82e7017402f8fc700b63e1c05f80b1004205cc0f681ef20160d6c2e48fe52012038423f881902d63e5a3b0c025002a15fc4c04747917212c4463402383061e52008c3e9018602c401184d30021181629f83798b0a080626f850e80230804008805f06f23fc47f783eb1fe50de600882011322207c01183790b160fa402f805d00b6014438486050a7e1d8428189e90a561bc44f68899201e3fec7e39009091a0a7c06f85ad112e283c839868914160e4c3a348998022080440f89910e120fa41bc858b00be016c011853f0a0614ac37889ed0c0a27a43b0805d0912227c44c83eb0b5a3f148028609141d226602e80511f92390480d8609141e230c51c889903ae41824f6c0c301821a8a4f4c05f13a73e947d483eb1f4d264602f900d11ef400c1f590188c0b0804008881f017e008c05881ef07d2049c964440f87d63f22168cf5507d63d3a047cfe307d63f9a011c20100220de406080bf00be016c02880230c0a0b444c8808f0cae3fec7d38f871ed617240db9009081e11fc7a8804301aa111495f8fe505220924130826704b23f5a047c8f707d202fc02d889b13a63da47c28fa5036e17241298fff081e14d48018f4f01aa023c0208fb693a7274c2e48fad0e12171c44d88f707d22756392858b1029274e1b783eb1136122406180c1017e014440f889f1f5206dc2078f55257e3f9c4e2940d07b2180c7e049c580de0a44069876a93230b44100801100be3fc47f78fa307d617247f942d18c0a0804008837907d2017c0d682d103023fc47f7848907d60dbc7f985c3132227144dd8f4c938b014403780d1053a1daa4c8c05f1fe2122406180c1281a0f6430186090d463fe2168c605040200441bc83e900be23dc168900d00be3fec4e98f510086034432b81ad0392162c4c885c71389264602f8f511ff61734804871f0e66))) (q (ReplayFast.packedGroup 6 0x27a42df81ed018600940ef842b011d07b680083eb202d023e008803f13da047c09781df028206144f485c50b96044c8548725011e034e36382ee811f00fc24481b7002204bc0a0811f13d2103c4f681850a5a030402892bf011e0a440f682d100de034c4e2940d03fe00fc08f840f036e0044079848913da04bc0a081850e860bdc4f485bf13e6066c02f805d00a223ac31b86091dbe28e471e82fc83ff030c06086a083db02c400a809f0cf2227411c8fb683bf05040c289e90b8a26440cd90a907d23cb412941dd9f562754261419b87d21c241e788f6830b044c1f480c3017e02c40cd853f09be143c2c3858503de133c4f4412f823e27b401f801107d20614097819b0a7d04be08980bf0162008400a84df0a1e161c2c2857903de22840b6809d025d066e1f48709146223da0c2c1850a6a23220c2c11f002203cc01f852d11764f5c4318803030a0fac23e85b50b5222f42cd9001036e18d20c2d3d710d21f1c43080110a5a22ec36b888d01e600fc02e805107ee0dbc022839109ea0e5445c88c10cee1b7c0c2864d09523f220c2c1ff056d047e4f68011071a07b40cd8709079a050446487dd13da066c3848011079a05040d480f307d200e40c2853f09e24e243b8876d023d06162d4852d079a035c008806513da066c3848141119206a41f4838d01e6009400a83c5117617d49c4934b0f2e077c0ee8351030a0c849eb86f505be218c36a880309ae13da1e6c9ed03361c240f6838d00220fa402f805d004a005422b8703079a23243a383c50bbe1bc431b88c727ae19fc43487c70e920fdc357823d047e457a3a3c9ed03361c2400881ed0e060f343a3470393da07b41f48ff50e06030495f8a11144e3a12381c3e913da3fd40f680c100ba272c7e4445793da42a40cd870907d21c0c22b853f121a141c39285f70c81115e29685cb07d21d8422b470393da066c38481ed071a00fc00883e9004a00541e688c911861b8437c886310d221ac40187c70fde0fdc01c811d0a5a27ac3a588bb08a2384c45e85b58aca136427b411d81e622fc29f85b509e216dc08e811a879b0fa406180b102863ea42f984d3215212a20cdc1ed07d200440cd83cd0286130e80c83cf9fea3eb21e6c3cd0a6227b41e68703033607b41c6805f00b622ec29a88bf019e15ac2c5852b09ae13dc40188210b6d0f36446819b03da0fa41c6801101e600fc012801511921b5c3aa83c5078214fc26186f910d221843e387951d8e230c1e683cf07ee00e40da85a900ba01449c487710ef21ecc39c889b1fea11442dd9171233246540ff85470b31226e02f805d00b648248cb81ff0b7e217626b852a8f2b0fa43aa853f21221d840cd81ed0d8212a439285cb232d1d560cd81ed0e8f017c02d85010a5a22fc827886b0fde16d42c5852b0dea1c1e4538255868a22b20cdc1ed071a004407983e9028206a412a85a9033614fc82784f110d24e243e387710eda0fdc01c811e833709542d48011028207241f489ed00be016c01280150e061c1c067858b113614c429583c12122139c771872508be2264112819a84ab00440a088bf0a6a00440a088bf07d206a41c680f3007e009400a88c90a5a0f1445d93890ef21ecc26182550df212242cc86dd90c6159426c88dc89871b743708ec7118509560088141119222340d481ed071a03cc01f86f910d221843e392910e5a122c1508e4701ae0fda0f6c01103da050412a8746856f1cfc30d8e1484ab10cc00881ed028222343ca80df035200fc23e83ef01e6044c05f93891c8e1de49a587a30f2e130c0ee81df02ea05dc1a882b71e4a3e4c70c82ee83db00fc1f783e913da1d540f682550d2a3eb47a187091132266c7d0805d10ba3e7212ac0bf0162009400a90a91e5e07bc486825507820f0c28387250bee19e404f8f5884ab0d6c854805d0b121c942358f471e9608e47a241ed8eaa00fc1f783e913da1d8448290a90b9638347138f5903da11ac0f482549c4f1c248558e258bee192a706c5cb07d21d8401f83ef004a00541e18e251c1a3d62712d0a9016200540f6809f03d219e412a4e0d87d2009400a83c321523caa482c3e90ec20fbc02e8f9d0d2a3eb43848e2690bb08e47cd4755807e27b43aa8e0d0a5a141c1f4890521523cbc486835b0e4a389442e83ef00ba388a712c3ef00ba17dc711cfcd1fd608e47df49058a0e0fbc1f48025002a1a547d687091c460f0c2fb89049c4712944408e2c9c1b00fc4f687550a0e030c01294791c1a388c71283b70e4a1c1c4868e2d87de42347d64e259c46383401280c328f200fc4f687550a0e0fbc2988725120a24361af8f2e920b0fa403f8fad13363e6c1458fa104e2243425789049c47030c012845b0855383601f89ed0a5a1d5603f83ef07d2030c02e8025002a0f04848875528f211647068e250e12388c7ce8e279f36266c11c8fa09c47009406194791c4538961f483ef21220094061807f0eaa51e400a83c108b238347d68e238b963b52706c3e921311d561f49091004a00541e084a5017e02c470692c50b1214fc0f787091f591cde3aa83750e6d38360128015078242442394a459d0216da4ffc1a913fd29069f787a91dc123ae80d83eb2009103e02e840f1f89236e85480c3018202c4384887f1eba134c2e18a82908b06a40798e1526961e5c0ee81df03060d4443f90748827) (q (ReplayFast.packedGroup 6 0x2f7a5afc4d709f12d4624d8636969b2d447128b4d0ada2d7a712c56f0aea36025a8c5710ad615cc5a84e1796d215d46c54e159a0e15d45974e0d81ce02723f4c7e909fd380e7588e9c9bef123c2154d7580fe0a2a6b9c383092e10aa69ec34318c52d3e26c89c4959f174c3328ac5a59e17ba4b4c5d30cca25a2529c48f09a528e63758636932302d405b89909457074c0e78ace944f1bc431b48a191422cd2508c1d314b5281674185b293df210c3fb893e938700444e1498f8022263a4dfc011137d27b6063813e93d7031406389908fa31f441ac49e9901e3a224f1c66b1d2d277e25b86a893af13a401947cf8f9e1be24eac6651c85272e2c4886310d6200c3f78e62938b17643708f90933b126c155899093374a9471d499184be00c4a3b47c98dc239143bc41c1875e1f220b6c1c1020e05b2075c0eb09a525d636f8e4492d7074c0c748078c72201a4aac4b71489250e983893b909e1aa2486c6e50d121cb2485cecf0d5608e430648fd91fa3742482cd410d1234f247ec6891b9523de34186931ae923ae34186931bed239e34186931b99238e26c890e91bb13ac36a48db89d604ec75248d78cca34b2464c1170df9231e73c84fe89ab13549eb48c38d060a42460c33f19e122fe1e78d78917b0ebc2ff48bb877617fa09bc055026d22e676285ee915b198c70148a785460b4a450c1d11551227e00888d6913739247484899802226ca42fc6d910bd06260e98188911b198c3328b809117198c3328df090bf19942e98e9e908b382c3358e00903f160c4b5481b81b628aa1cdc371073505860db81608153036c05443f7894a0fda162c3330589205e341888a902b06cc4f148098cca250a3eec0d510bd1ece0768ed08f2f0a6440d43ad89060eb23cac059102d1b7610486dc84a711ec129411f8386047a3c9c58913dd1de6331890a8ee3041c70b406580ca20223b6c70d02e200bc99180c728ee029a047c613011d1d863f3842b09c20df42874757896616c23aac1e912751d2e3d782748e8f242c983884f0d551cde10a867311c51c0e15282348dbb0c04119469d8cd617b234dc6d10c6518d67c586b08be71b4c18943d586de0f522e5c0e7014113d60fe89d6899f25d41978333165d115e2b284568987130c267866d0cd6368a267c4c31bfe19c46d544c38cc6199c3328da488c72fc43378dd088af15cc2b88b4e88272afc2b48a52881f2b7455e839715890fde1f78954879f1a243418d72879b236435542fd89c2156a17bc1c307910b4606a848104910b162b492ee856f179c01942918dbe2672129c371086a106a112c617140107b6103875683bb043c2ab92f482e73b2411e881e823f1264473411d8de218b208dc69b01921a72047c6c30d921b3c979803f854a08c201cc07101ee06bc99540238ce217b2008c05b011e27b401f805d0046004401c8f7d1ef23cbc1ad811f1f0100e602d860707d2030c0588025002a0fbc01c84cf023643bc89783c1078624342838f2a80730fa41f683ef007202fc058805b0b1204740f790ee823b016c7fa845f21d500e61f480c30162134c1f483ef00b6181c02e9105225e1c244cd90fd04724442008c02300b6023c30389ed007e00441f4805d03ba00e41f683ef023a08940b98a31220a44bc384899b03d905ce21983e900b6181c02e80510e461c842bd8ee302e6117c2299103224a4104871911f11b601bc2418463221905ce219805d00b6046c882904521ca1164037817301ea44b439b90fc844b04741f482251132119408d422587d2030c05884d307de016c303805d023644142358f4103db08f4888411d87d20fbc02d80c301620174267811d220907760e48023011e00fc008811307d2030c058805b004a00540ee8f3f030607b4267811b1f120f0447e8507034507b6008808f00b6077479f81830392008c08983e9018602c40ef88fd09a63e220efc58903450776047805b0046181c4f6803f07d2416c08d889913be1c244cd8f8100b601747be811f84723dea011c08f007e00441f4811f03ba0fb401c85c30b76171c2e485a900b6181c06180b10e4a20542f990eb2246410406b8147035a0b1401141dd823e016c047860713da00fc25483e90be61e4a08fc08f13da00fc1f4811b023e277c3848e25002200fc4f6808f0236047c02d89df0e120fa43b0860702261c94399819b864204be16f82ee823f0fa401f808f02361d8402d89ed07de44bc384808f007e016c1f7912f07d2181c4f6811f1336444208fc08f00b600fc1f7805d047a441208ec23b21f9046e02d889f07da0fbc890408f807e017c08f808f07da0fbc097811d0336423c2df9057036e046a0cdc11d13da00fc04783ed07de047c09792690e120fa402e91fb00ca06a411e811b245a499c7ae85b9140904764f6803f011e0fb41f7811f025e49a43848011028600e408983e90a7e413c26f886b0a1e1fbc112811c825f0fa47fa83e9018602c409784d2830b1614287412f8022023c0a1803f07da047c07989ed07d2030402e85a90b7604bc0d480d7023647f411e84131089046e2d48011011e050c01f83ed01e6122408d852d0ef214d445d87b31192166436e93d6825f01748b5918d11b608f48bb408f823e00444f6803f07d204bc0a090a90336061404784a50b92171c2dd85c303b9023e01f811f002227b40978141030a) (ReplayFast.packedGroup 6 0x38aa6abc33f14f1352e6ab856b0ae2352a8c2c6f30c6544361de910ca2f7178c2fd517589d20e2a7efc6f51fbd45be16f8a3aa2db092c139516b8b3614ea8b2c5650ace341a271c3ab09c6143a8b1c6750cd2330246ec6f111b945868b08dc30ada362a8b0c56b0ae2367a8a2c07d228945663869158a2bf0d0c19f8b8aa2b344544a55157977a15ac5e051558ad616da8a9c56b0ada341a8a8c0e903e505a60908169034143260b490c884b70a8c12d494b89ce252a8a5c72527d6067a122c2b90489452606293208fbb010c3ee5147a152067c0d180792276040402680a7228b0df40195143885e17841be85fea27b03cc9c4513b806200b438692f5018e429a89bd2f5033944c616f894aa2573f9c91683ed246543362be84ef02d243347cbcf970abd43362be90cd0ab610ac0b492d0a253059c2ad510b8de6445436a50dda1ba442a871c33f18393ed61bd91169e1b438c7da8f0d2339449e690833f19a53dde9398f7724f543ee87d9256a2471bd446e4b4f85b21b5c5a751218bf61b442f085e305de44760908032a22f0b841718032a21b0eac886511585ca4452181c3030da943d627390cca1c743d4871511585ce00ca888c2ad0461443609390fca21732941a28c42a207162c86650fd92320bbc1708032a1f71cac92d50f5847e08e47e150ef824e0bc2875c6f509d60b9c36a50e79fee489c11e91f48337066c17850e581322292871d1e11e1a3f8286ac04d21aa0f0286fcc97068a30d286ec343067e30ba86ac2df06fd040e08181050da9434e17c8f82a19f162470e50cd8afa1562863c4b1218d3c2e7858ec2a19313bc2ad413d8b4204f429550c78cda3b0a862c66d0df5430e2c18e3e88474b1471a8423259540fe1ca903ea1831bc431749378ba624da85fc0111205197e123840d0cbd42f68d491c30caa46fa85dc5d30cb142e62b285711b2142de36f8e7ca16b1b644f15091872e424249dc82d127542ce34190b1842a41b2855c67d0e49427e19082ea8f571eac13a5099863e0d9a849d0930aca159c6c550939b7215c46ca5091872a354a265c4cb098e032a846c52b210f0f7c29f49ed9fea27b2841c6f10daa0ade2f282b6a0f73d0c0195075874e143a73ec5d30cca39f277fc6651dfd41ce27485e51df509be341826ea09f06441b14acf89ce1b52520d3d5097d09be33986d904de1e643c28acf109e1f043558263208127be4f79040851f0a3c5204eff8df24a6c77f479f9006413c27c4599898a1e7c2cc506d8cca0afc1e68efea0c30d0c637505b82a2067282bc7f1083509be10a8eff11b209ba4fdc9fb0cb5413e08982ee91731a0c355426f8ba61aac132826f117241026c0c2bd066a36027abcf570cc619a43328c0ea08b15ac76a50418ba6196a81fd2cf127d405e2b585631b6d20a62b585631b651e063c08828926712dc499501384464822807c5d90dd21a04713c2230c19204671d88110cb138967128e26a01708545df5007855a279a802c2bf0c69400615f8bb89ff7103497c43db89d20f6c1c5490f8ac6243a7fac4990fcd3fa615d86aa90b31a0c42c4fdf89d21b527ebc48f0fcd3f562598fc7857618d27e2c6831ecd3f06206838d08d9214e15e88529f770c6c9764fb9824a0bba7dbc7ef10ad3eae15f86aa9f530ed42fe4d9d8ae236727d3c2b90d553e9638f836a9f3b1a0c373872c9f371e64a394f97893210aa7c9c8690f96183208ec5df02393e46156822e8f4b07ec39d87a527dd36362ef85fc823b0f7c08e46ad88721ab26c0c1d906b127a66c68d80921f27a44874f8789b24a4a7c2c6830d5136c600d8031078136066c0856d0ac635fa6c0cd810ace36c251ac5df1469355e6a3856d1aad3bde26c8ef69d6f3adc37c446388c6198c3348bf29f0342dc27d4ddd8ad615946ee4f7d8ad615946914ef980ee01f405780bd1df122de00888b69ef715ac27f4f798ac636e27bac5d90d02196a7b8c58709be501a4f6d2d70fce27b42954f6f833a068407181f284b30a8c12c4f6d8d06394a7adc415102d2f967ad86670cd2198c5f24f6b9ed637a43348bfe9ed7198c3378bfc982f305c334866318313da63348663173d3d9e75693d69ecb1a2435441c18cee07022a9c1510aa5305e705866f182d3d8e2b585631b693d6e7ad8dab0cea30527b0c56f0ada2d5a7aec37d085d3d6e336866f17c53d5e7ab866f0cd630327abcdff0ce630527aac13f0a5506262b781889ea315b42b18d8e9e8f31dc1a18d2a9e871bcc2f386d49e83012479fc0e501353cb6034814e9e4f1b3c3628f269e57365c2b38dd69e4f08ac31b497592ea38ba792cd350ade2cf2788c56d16ed3bee37886d49dc33b842b6856f16a53b8e7718d0b0aea2cca771c56d0ade2cb2770cd970aea2dd276fcdbb0e6e2faa76acbe90ac62faa768d2dd27ad3b3e3328ecb127d3b2671793091d113b1e339879891630e544048833916220ca762c5650ae2363a75cc397072a354274fc5650ad63762744c6930dca1cb2742c4d91c853a061cb8eb09cfb085494e4d8d8aca15c42b58d8c8fd31fa44194e798ae21e0a731c56b16151efe3df88609c8f1744370929c9c8b18042fd83bb1cf9390e36d8eb89c83202c3c0814e9c7b1b8437c4e258cca3892717c5d90d261962716c49b0195389e71386730ce22f8a713cc0d0cea368a712c6690cce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44a62be9128946f28dc7f750d9a266436421f9036a267111421a90348fff10d426086550ffe078c20e44c1886a1302871cee70511003e00783d09f7b47048fa823b1fed355e6ab8a7a8087010c7de50a18da20ba417082e30716013c019509b867e41561a18c24a0a7169c77a80ca9fa30d0c8714fb3866e0cbc58b4187830e23e23e8c1d90fa216ca7d8c3ef07d6400a7a5c58f0a56139c4da4f498ae615d46c24f4589be3bea4fbc4b30b6d272633b89c8939b136408b84f8939316141db919892d325a44e68563139125a62b3856d13ed1f8e38685770e491e5636c89688d3719ec95544218d8e1b4431642cb8596426a0bed053226605f4850424f82fa4152126cf49049a3d141318f4a849b099c1358fb281ef1b1c34d40878a160f12041c1af01ee0dd4241854902c21e5421087df0fc64cc40f1861b102a057c20d9389049a093c041808702613d267a48fb104e23f42722c6771c89492e34188968bf319dc2fc52458cce15d43cc510fa21e2c7c2b58b1aa21f15bc2b98cc89c7300bc2768e39221e156291fcd170ade2cba91bcb690ad62df2919d2330ad2159458d5233963a15cc663523188ee11cc1c6840d124948b62b68575163d486e144921781ca027290ac6630df5481e19c856f0f3148161cb893ea40319ac3554e318cd61bea3ebd32f0fad285606a8a15087238c28fec6f3062d47ee125832ca183430451383df0c95389e3748e26a3f347d417c911a9d6f17643408eb6a3df0ac434551ed89623b0a8f5c21520a10bde17b8558a2db0cc48b651e79d6239c242ac01b10a947963b191e385c20baa8f0c6792099468e33c85faa247448c0194ed389423b4a711ce23234608f411d91baa347468c11f91e69ca7163c72947db86e210743ed839ca3bf429c1be80a69d973b2c404465b8d06196a8edc6770c01474e2c3850ea097060c0bb904aa3a3109c1c54c3d993e0d1461e51cf8356037c3b550a38556097a84ec6db0ae61e620bcd029213a05e4851493d927a1ac2040c0810195473601d806a9e333c645a451c7846a08c418392f2a38700dc0208fbea2f73b9412f50d7a1b60fbc86b516b8c261b523b6c76d068d2f46337866b17a144f605980c709a1444e0b583c380320f0a887c1c302d50f0e01783c296ef2ddc52c81d9166d3dbe2ef86390bf5081e10382a9045d06f67b781bd033943c61539431257120ae204882aa15b123424085b0a12b015402b82fe84a71aa412990ba8e5b1a3c2c8872c9fdb15cc37d44c188f613027b2c5e507c618ca562c6d90df61adc5624f31824e4bb2797c7710a55390672084fe9d2f12c41c986a911b2008a72ecce1138b0d1463c48258f9622223a7c31925d9182e19987988a8f1b5c19985751d2d10de18c888284071a0c36f86d70bb24f5c1488f67112e218c43481b9057e0ad416093070f961d2472e87790cb6182c3068f65090a01641ba82230ed61d3c10180ad0646271474b8547086e106a101c329040620949f7468b8fb21a2a754c68306d20ac47b34e758e1a4b924a1c9430cb129160e88333148928760dd816a94374bcc1194a1589060dd41e84a0f836e04e217ec57905f9050e02d8f31028642b40a290948287050c0a390f0926315b43cc47578cf624c44a680f98ada1d5a079c0f901e613e20edc0d703b64e3403549b787da49a24cbc56b140924f675486f89217050c0a08fac8627017402d86d10d860c4a345d041048e0a12281c6d50a060bba0ffc1ff0d15221e15883648d171a2c50e80110a6e26da357c5d10cd622144438889105a1fe43a4890a8d171a2c50d86af141e1b8437c8861252221a43a487cb10c64c1c02e805b121a1a240dc8897132e0d1449e8a0b86320c324cbc051142a1d3e34486e10cc61de42ec865b1eca3d9c242860d03fa1d3a44bc2bb0cde3d9a357ca1b00be01743578a268e9f038414746af8dbe00444db805d00be18c431d8a0b0cd6173c94e8a150d063d9c11f82391f9d1a2e50d8997057e1a2c02e805f0c6200444db863b141619ac31e8a1d1ece1a0c50a468b9436265c15f80b101820b4c44b8a0f227a1abc3a78a1d0c86192437085eb0df221a443687490fa61a2a3a7c2bf227a1a2438492288d5f283c50d8997057e02c406082d300ba1a248f4468b80220afc89e805f00b6014411086af1fca443c91b840b1e5e1024345923322f248ac06d81a9028a00f473a46af802244f402d86090d561abc8898fed0e2619b420480db06b248c40a2836f0e9d44f602f805d247a48d430491e683130cdc0c44411828210420b4c57d02d1433e04c90cea177199485d50418cca41023aac7330ea922ee33d88ba927f199449f4e9b8cee3a6a3d9c4010f6543262bb916aa0bb15f48644e7f8cf245ea66cc0a719b239fca124f7fa5ae029a098c0550261206e36c8f7e902701549a3447180aa4172237c4710e4611ba208c1a92279000e0a2881b07de186c409800f000610428dfc0711e013b1e36c8ec6a37b1b643cc51b185920b1c06551a98ace1dd28d0c04d25b604aa3c6c04d07810b162b484d9022e13e43c682c49da70a9c769519fa33e382c3368daca33f198c3338daea3370a2c14482c704bd466603b807d08e9464603c807d0abd462e09d8312a247445489151898d8a1b1c08851878bc20eac2fc5165a2ca34242b88d149d0b15947424e2b83d2) (ReplayFast.packedGroup 6 0x40f4083902100e20004819928d0042009c00582a70f4e059406580e901da3cf48129037028a11f47804165826640f40839021035e01c4000903300aa4a3423c849b092a1dac81a9037281a0dd495083d08217042c0b0d263205104ce08590291d1604cc0009033021640a4304810720420a8c417902a82670004819810b20521824083902102660be40884133820e4084085902905f200041959032822300048198107204203c401080270016033406d80cb206e124c247903902c240d2085c02d0266042c06c803f2059042e0a88133022200b40858164822300048198107005a122c81e82ad046e0b9c27581108267041c0a89189005a04cc06d80d9206e40b43b182a510fe0b9c1888f3d06b6035c81241338c0640ec30c8133000240cc81e832b89160596083902100e206bc078928d0e8504ce0009033207a122c0839021035e01c402a928d01e200bc01682f30a5240b406c822f040e50043b580c920564cc4a06832b02ca1504a3b903506ea0f62000c107204200040998e290859183e0839021004e002c07692ff026510b6017842d0a020f9a216c00105e6041c810802d019208dc099c2f9205100060839021251a03c40008479093a125c2489039206a40dc0db807501b61d0a000cf3d000240b4017850107ce08f473d4001826640dc017850107ce0084013800b000203b421691cd252504ce09983158a2e40e2099c0db005e14041f3860309d6041c810928d01e2392c0db847f0e8601c40039023205204343154001820e408402a928d01e200bc00082a5054640a481581b500e60c549b480db206e4a0c1f38603138e01ae98984f48003041c810928d01e200bc01080270016392c06580cd01d23cf48128145035204cc409861b00e200043a9902300d6043408783e90c2240ea294c2a5005a4a6a0fec74302170bcc1194109855a40a41538e8a820f041c084902d054a003a084d263205200b4084810b1c9640ec8178305046618748b54107820e408c078802d03fa14a43c3860f0942126c81c9035102a0cac12b460f83fa042c0848e4b250e183c81d52878d4607f2294c1fd0f4e041c81181b1254640a402b807102160424946802f098a4a1c81c92a708fa14a481952a7805e042408581fd020e408c0d88071251a4a8c81480570f4e1314013802100164a1c81c9037082e3a2a943ce4b08fe12248198621250e28023d3c021004e002c06680db0196125481b41fd8042009c005903d03fa033406d80cb206e124c92a425784be40aa0fed03d020e408c0d892a32052015c038928d01e200bc016825f205607f419587a704ae195481a92a7098a1e1c0b2854125964952953c109020e1234245903925b240ca3d3c071251a03c43d393750f0e50040b2848b090e150481992d720694a8e93392a28c57189431586d4a54700b4117528da51a0a8481e52a187de3cf2946d2a1051a00b49468230a54340a414b902b051a00b412f52999c960824105915e9e4f0b947938f428e9b06d40a29299011e1d3499f9422811f036c725806b07de40cc81d808f22bd4a6601d9026a5131204150936883e706e40d59039204a03a40da90210362408c08381ab204a002c1ad81f324d7166c97a51cd854e4e92745d2632059003e0df8f3c801b06e41f780db0916016414d8073098a1dac30d940d239a3a2c30490290e060bcc0069021001e283a745c0730536122c02c80db0ed6503474551cd80b2036c3b5940d07de180c1eb431d8c06473481482a50e060b4c16790e30cf2190c18e902ea39b180c30489bd207939ee8148e298c3e40ea438d30d09e9148e14e800881b7036c79e4501880640ea238c3eb10e107160018f3c80173cf400581bfa05206ee11d902681b3036479e41378c3e08c2005c00b1e7a04dc0e2903c801706940628f3d037e08c47738235204e071481582f3047e49ac81e8073053640b4810847110fe002c81b90252512036c0dd8e7b102506fe81d8619207a06fc79e80b3018a409c11f902d05a611c679e902f047e40b41ad800b20490716a1a903a826f04dc0a281bfa042071492a4137a04a06fc92a400ba0763cf406b81a5018e02cc06280531c96002c179822f040e08d48179027003600c410582092056180c30f861d0c3208fc36a9033207a40b424592731c521d4481891cd07d20fbc81b850110fe0f041ae82cf2532134a005d03b1e7a035c0628e4b286a40f4150800b2066187c1188ee72056148c0399039091a04da005c1a50542122c238813700e6002c81583d90c063b9a94dc2f3045d05be81b80ed047e40b2006c2a5046a49ac8134009836a015417c800726d21d0c9cd800d044d001e003800902dd20be14682a5205207f417c8227262620ba949d03d016a1204245848d090e40dc8199039206a0f7c96b859b25814a3630c903aa513392c23e847f2066148c81c5287a06e4a0e200903aa4f705ac811527380e60a649b4526b847649a681783052051499e182902ea4c708f479e52619e7a497e11f9026834f069c81283c7020e06c481141a7834e1dc481152558e5640e230ac5bf0a55183e30a860ea49f18ec8fac6791f1d0ff61fe8224984f309c61d83451939309e1a1833f184d30f661e8343067e30a28afc51d0a261b52293d15f171a0d145d145238a46149c97951c198720d1464d445988b22a0a899d1151d41)) (q (ReplayFast.packedGroup 6 0xc7673385fc862b12cc3544311a41a476411d901e86073f2c2d68fc886030c048b391d70b5a4752180c2ab060208ec8b885ad24150c067d685ad20390aae76b9208853b445c17742979dfa17f2138c397004506161dc818484d3177c31d8fa884af1ae42b98804846f0f7c76041fd80d23fda0fbc37d28ed07d619b832f1639078e2b981e283e715cc5a141e3822e20120e2c563121e16c435c8e82837f306460584b317cd06ee03e805d055a38b2003c00720ee419c1319070836f1c7c1b241af899207d20d3c67b09a105be33585d10d5223642f6416189c21b7c287838d1d9d057e1d583bd0a1a43f209bc2e302420bba088c6631ee9042e33c85fe82130e3420690ce81f704a417740dda46e15cc2b78dc281b700cc27283a723a502a66ee8f791b850296390871f08da11d4073809a811f19ec872406b88fe06e43f6400f88ba3d72006c0dd026d002e6ab8343068a2a22002c47f01aa10e42a4815f0f121e1c056875b083600140464007800e484413591ba800f09c413391ac800300040068f3d204e05bc003903308fe0c52003c47d0916122481b903d000e40e2000cf3d037e4984816800b1e7a409c01d800d000240840749025028a03b481b81b5019a014c3b18207041240ac9398751011d002e0068f3d037640a4813816f1e7a002c92f902c8017003479e80e90211000600680011e7a392c0dd902902161bc428a92f30ec606ec9344001a05a0584000800b24ce04fa006d261205a00340dd811120510036006903b1c9640cc0d7800f014a40f406d840b09a2005c054806b0866122c79e82a3205603ec22a8461206a40c432a83ed083a39441e940a986ea0dbc81a80a9206103c6268801709a619ec71f40db837606da054c4070971003e0d79033001a002c81b800f206a036c815807b1cbe4bfc814805b20423cf40da829d0151036e819800d1e7a40dc0079035287a1f9498680f120520a5c27a80db01520bcc0d3902081e340cc0068f3d206e003c81a943d0fbe078c0d7903b001603c497f903d00f20a6c32a83ad204602a40ac897c836f39ac814400f835e002c03e92ff001d036e23e8f3d01b6014c81781f305f249cc9cd84f4835f03240d782d3036e003a0ddc1bb1e7906de2a2872321c606dc1038288836f1c8c115919a8213042481241af81920b3c23c80c91e7a014c000800b04c206bc13e902b204e01cc0fd902f257e40940d180d703560a643b487a90f2e49ea0d7c0c91c9606ba07dce4b01f506be16980fb950640ba006c00d2052180c81d81af01f640f430490330a02288c0db90370f660fe424882cd002e38720dbc1af114e40ec0d780fb207a003481486092066180c2808a23206a3cf481581b7206221f406482d2836f19542528487007a0fc486c87db0bd619120d7c00d2052180c81d81af10f20b3c81e80c905461824815903310fa40c4280864507ce288c1b69035036e40dc3d980170cee11d20dbc4871e7a036c1f883cf0ffd06be81d81af036e100c81941b7801a40a430181b6835f003481482c70c0606bc81981b78c12046c81e41af8c06002c0d7849d24aa127c81e41af80be032c01583e6801b180c81d82a51dce003481b82cf051219e42058644801b180c81d8ee72056046c81e811120663cf4006831d2071059621b870282230a940884139a5e608c209bc29526d104ce23e83eb107d044681d9299026d042e38180e9204a03b481b8109a05e0bcc18283010e9a4082083c13f0a2a148418140a5820e3cf4052902d2076125474c80b52865041e052902d20761254005816101e30ab430c896281b30dec1fe40a5a076125472580ed054e102c268801700d740bc076887f150619ec167401789a216042694009835a3b62003cf3d000e01740df40078012002c00382a7082d00260008029002e00ac03e90352076120c819861708022832003d261205900060058027004200bc00090330216408c003847909161224241847d207a40e481a90370aaa10a408f81090995001e0859023020e408494680f10042009c005800720720294004903d02661284065806b206e3a3c0fb9025205a3cf40a289fe80d7002481e81112052001c81c8021004e01ac8128ed31d1501ae0528007207201ac0009033020e07148104009814a001c81c810720420444814806b251a00040049032814b044481480012066041c810928d014a059481e80098c120022052c0c9022240a40009033020e408407880a501b6036481b902d0c1e0a9c1518139207a40ac3bb860910e105960889029020e408494680f1055640ac0da82f91c9d0446088810b2046043c0868e4b0de20592088c111055240ac039928d054a40b406c8107204206d4078802d03f904460859023021e00bc00c8021004e00b4725822f0462044488541658daa0446309903a80d70084013800b019a036c0658493206d001e0039029005a01ac0b280d9205a0a940888603046105960788107204201ac507934b000e40a40db8055251a1d0c939902b055204ca035c00720520bcc08380010b16042c811810f005a20741194007820e408417c9263205a00048198165207a18240358107204206dc94680f10222001c3a1406b820e408407882a320560be40358a0e82cb498c8168107204206dc94680f1054e1e9c1348133805a01cc12b410b8266042c81641338266) (q (ReplayFast.packedGroup 6 0x3acc96f90ad03ae000c85288b48007017c02e805b00051a6614886df00be017402d89db13f215ac4cb82230d324b7c0eb8003a20e480c0018fca91df163c3abc34512cd17ce02f805b09ce14ac378834512e6088c3ed897889ef14cc0ff8a370e0e162c0b9847192a20f461a2898882e70fa402886df27ae0a441e8886310d6224449a892110061fbc2b5899706924b7c0eb928926ca0ddc0b986610eae1bec19888ee82e70c348548a8302e50f46947886b0fde218c40186e302ea0fa4028834505220d2c1a68961112615ac4cb92df215a075c8e787ed281a17cc1bbc47107a20ddc27b45f38dc60c341a890a9018202c40b98a830cc21bec167826106750c4e095874e832717cc189913082e7017c02e817303263c22803c12b05dd3a961f6918e861b0c3480387091d4940b615f92009d5715e4755500da2ce3eb411d9170a00f0304058805d05a6388a7c9c05b0282051c7c64ea5864228de16f805d00b61bd418b448b8d0238e21e8c47d07a1072e0e5848a939f1b84331868110e1249e04c867b05151536338854c861b249c02e805b061a0cfc1a189209367017c02e805b0be63a9216ec12705ba474a4d4c05b146d22764e7889d1365268e252893c933f17447c9499580ba016c8fc498f8cc61a0435449578ad2182a493c05f00b626a40ff898f0b16163c4ca84e71d4a249c1a28956931f268c4c78537133d26a6299898e933f26a436f86f910c24a447b6899e921f017c02e890f144d3ec62b786fa936f0cc41998afc87ef0fdc80c89b724e1108636886c70d9a1b4c319900708410fde1fb8fb1201940ae8158ca7096632ca815c4af096e330a814cb8b06722bfa813c68509561aa2812c6810887110c354464f8cda193a165d3fb050505f60be82caa04746348ad817721a105f60be818302ee4122727c7b11c9d121e240848d090e49da1e0c3c5078219dc82647d786de04cc3eb839c801316b400443fd87fa465260cc2b9057e3062810c6d90db637227ffc3451945122e1b7848a9ffb3f7c891448b80b2122c9b34fd58e1a1b54265c4ef09da00ca0bdc17b0996410c222912c9f9319ec0d74fc788d238da75bc6e11d6d3ed64758df888f707b4187400988f6037c004883a9b43353c6c283951b413ea605980c709a5099e8d5906504ce46da221c443086a19627d3d26d243a19549324f7980aa015c8844f758aea15c45a04e179c2e15cc2b88b5a9ecb0ce45d44f4381da134a79ec571072e1fa413841c38386126497b802f28f13c6e36386d10c5d3c060e882c482db1b64335860a821f05c4991816d021e00bc06383e70a553bf625986b09df718ec8264ef79ba2199c6c44ed98bb2389a76bc2311dce0a941414ed38cd619b465e4549817644ca1a0ced3068112160388549090a1662769c33f068a2c02760c43908f6092275dccbb0ade2c62757c2d305053ab634483149d3342bc48590f282d73864161816a9d1f48fc2b9856b16653a2e6c386631b113a166dd86651b7d2b0656086651585235e46b8d309d0707640e78b1e9d0332143328c8c968b34e43328d4095a72b4c56e866515c12b4e335866315b51e6e3cd8d3116f2073c5694a4f949e2cac0ec8b449cf70d146354e6da192166c50e85cc9cd7146c730ce1f0a75394636386cd0da645ea086c10d02e138e63378fa6907f19c441f49cd8aca27323edc6e50fb50f5e24483d6884f109c71c465b8cc6196a727c66922d938260168e0888e311f42384e4b8cf639d2716c58520e938a603b947a9c3b1bc47b24e0d8af23982071c19701c500e602a80389c1300648664ddd8cde3f1a6abc66f1fa9252e386894a827b1bd409e4a338ada39b2508c5a9208927be33289ee941f159477b46c585ca3d0a2f9c6c50be52836519924c93ff160433b84c9075e11b23cdc79b03a2076459c479b94222ab22a6c56d072e479a26ac4d525e110b63cd8e850fd610b42a649f78ada27da4ebc2b1094a1ac222fc45f150525f608b8e409277045c0a748a98c7a22a2499d1970e124602487c67f05210c56336831491b3177c760946d0c592356115821090fb15ac499487785ae216a402c6db100921c675686f88a9f136478d854f0226416a41fc5711d01078e36d81e29063045c749482f8d1220762e88e26902b0ce433787749027198c7e247ff8ffe38243498e0a8fff1a0c3448e068fcb125426947db8bb223522d2c5a522511ebe19c80890aea1ebc13c47b38db21b6c6ac47a98cd61a0c49d893e810f013404347a78bbe3bea3cbd169220205147e147898636220a3bbc2bf244d1d6e2e882708ea71aac7db85b28ea34bcc888474d85b2216a30ec8510ff2389a0a6c05500a6053230cc23b23fd18468ce82f921f1183e332903e8c131cc484c4555875e476a2a2c54515d20cbc5734545866a0cc458a452986720ccc5db41f7893207da290c05f1f69140636d8eae89eb05ac0b881c30ab113967ff84391ff9132e0bd911e8973006c016812a894302d443b449d805a00c46d88e450789124e0928121056d120e026886e88eb11dc2bd947708dd10f63419040885b10d421e88308853067c024819c8837092c0884417820a275a203c2df22de41ea17bc2f71de51006733810a87fb417c21f918c87f3012470640e381c60f3e024809c82bf1c8c0af83ad9d760bba1bad117214e1b52195c3330df5) (ReplayFast.packedGroup 6 0x136485285b511be02fc089838d032a095211ec7b318a2313411e89e2913f227c453cc53068a32d244fd3d710c6227c4538345101e200c38a8713195232cc6558eb1107e1364852838d194e044c0ca8ba504de32c20cac5890329229e40788030e2a1c4c6238c1d18922274758833109b242942c4838d171e044c0ca489f995e22661a28c4c8327064c44c8b408eaf31443ab90b4847b311c2b28c48817f219443187b3017e1e6411e8d552352351a44ecc4718a2086c622425584aa2f446b748998ae615a46aa48959fa230c47e883451925224e772825c91231b64782485d89be1a6241ac5690aea3522419c567167d1ee6581856f18951e5e58b856f19591d5e581856918910c0e58b8569195508867d982211925087e18186631ad902fe05f821f1a991d0e0d1804b05a910fe21f84398e8610e421a90788e874904222907c802300444f28435088a3d4a21fd07f24a610fc92147078ace1bea35bc9d70f251a8e142887b051106f63b881bc83b712e41774037806e076a050c0e50141000e0018fd48997000c265469d80063ff22a4c0030a910c76001831c853b000c14e44018006100224ec0030939105e0018416856f000c15b46998006420a249c0030925057e001815e86eb000c1ba44078006101a06dc00301b5186e001910a8be7000c73345ad8006414a2bfc0032141020600180808aa7000c8d8454f800644822a6c003228913de001915889cb000c88b44ad80064432238c00321f91046001911487af000c72243d58006241a1e8c0031cbd032e00180ca8067000c0194377a60e20e2079c93f071a03ca189c2bf061b0cdc0e78358860719943358d7884ab19cc3358bd4847b15942b88d4884430cbc1998b2a843f19c43328d50843b15cc2b88b3e84371c541cb81a10d6e1ae4419869c83ff390c35c86fa83e719ec3c740238ae20e5c2a686b70d7220cc01141a1907e39c20cac099219e06842068552832715940f9417385ae0baa067c0cf20a105be3fb86bb0bdd056e5c7869b1605030e02280c282b319ec04c828882971d2433591ef0d55050e2b289e281e71e4c867892701da294a067ce4f1069030e0ac815b2655030641f8e9c817f19b43388d6e816312cc1cb816e80c7357c8488d7080bf3edc18a405d8006049488e405b81d2229a008c4e51e9d000e00185350022000c067858b03fe017402f805b0dda3d2a02ec5370005014633c87b8804b19ac84e40218cee0ffa00ac671235100362c5885c8007000c4e18003061a42a40108011146e24b4371800d11324a3c4318865100600540ff87331382009444f85830e4a02fc33d8679137e227476789b8804b0c3439986d7215227342b989b51c2615dc40a8725004a240a00ac003001a16a429f400d8006004406081ff001a42fc05f80c3016200544e084d300c6355c4d78585076e11dc04d81270c0900360108011000628dc49680c103fe4a3c43587ef112a030c058805d1382134c00689af076e1e4c44f92f10b1627cc74d400da51e21ac3f788690e92004402f805101f20c5433684b313ee162c2468635039a03cc006823d04464d941eb900880bb000c00880c1028607fc06180b11382134c325830d215201747de8e231e460d742598875135d050e0ff8011000628c433d8679135e192c4e084b31e4503060088003146e24b4371830d2152030c058805d0e6615fc39280bf1e7219ec01281a71372192c4df89af1d9e388c7918281086a111484440bf8cc200440018a37125a1b8c85f89c1057621c434189be80c7030405882cf0006017401cc64b1c45008645b8003807228dc00185610a6607fc010870727ae218c43588030fde16cc97880bf0afa018a05fc1c9018602fc2d381430a12044c0a590a5126a0d144b0414b8eae24e2010c53303fe28dc001858b004200540a5852f02e615f480341738b1e23bc49c40d38cda18d2001c52f0006008400a80d302560bbc0a5c05f00b63f6a069c003061a008400a83130b16000c29981ff00c611c426a870680c7233c1a288d2804b030c012867b0855000e186805d00b6000c4b08345141624d2001c53303fe00e400181c900be016c06986df132e162c2c7814b00c624e20a5c58b061a0c644d940d38a6607fc01c800303921b8c4cb853303fe000c2c5805f00b6163c1a2896700c7139c29d852b1c22034a01cc30d131200e418c834512a100e6854805d00b60f440c98950800728dc001803912a20c341b182b1129a204c4a34039800609544ca805b00ba1e5c10d8223043e3c740ba853303fe0fa40288409081626a4774836f07aa11f43ef936526f21f7401c81d7039a4da41a28892807312b402d90e91f4641640318061032a00e489c40f380ba03cc0a2830281e7017402d91070b5a4412001c53303fe28dc38384f708e2017c02d93d710c621a4401880f0f96000c44889350a9e24e4273852b02e61bc44a280f30fb6251a079c5930b2215ac9eb886b0fde1dfc431880307d2017c02d805104420874395814b0b6e1044031936926ca0ddc87680f30e85104606180c10d463eba0a5c56b00b601440eb85ad098a500430d85f3029610447c9840b1f11052e27c814b09ba271a2f9c56b00c2051c7bd84f906e6137439c454f8ad6163c2a74003a7ae21ac3f788690f96218c40186df13e617cc47781430522243c08986990ac6)))) (q (q (ReplayFast.packedGroup 6 0x14aa583cb070ae615945844b0798c615a45834c799c5a0612633cc670ad631e26accc030ad62fb2632ce9f1ab106161708757030a1392518c343146129fe6328a7f186a36045c94d6f935235bc74f824b106535be6ac824b1acb331c2b18cc89ac320a46dd4d599ec636fa6aac683109e221c3554211848e08426a6cd4d16de159c5ab4d4d8ad215d46c84a0b9ec2282c2ba8d9a9a9307a42c18e2b0202067a463c715118d351e0cb8282832b0e340ca4cd599aa2c8419c8bae99ab0cc41998af4993f327c5908337193905768528eb302ba283a655d3ff274e3d525afcb5f0da932a66548b2706622bea654c33306722ed2653cd0d066e2d4a651cb75066e34b264fc32f06662cd2649c5e507ba0e8427691d082cf02cc0b34c59846e3e4408e4c4d868a334251fc59b161528a651f8e4d145131260a4858b09ae04b4623c6f127b92d8e21083dd09c923be5b18f4911dd2f565ea8b650ae22d5a5eac5730aea361a4dcc9b917a930c608e8237055a4eb2586cc5b0aea2c325fbcbf716ce15bc6e04bf78ad615cc5bd4bd59b1215d45b34bd18642014245bc8b7066a0cbc5d8424f87f614aa0bcc1792096093c89a49b39d8a360c2b38db291a726cc4694a379a5a15ac68c48a7946e229a447c9b51d1e0cf488743038606223c6cb48a7914e2d825b1cf4916c52bde5e88af706662ec25e8c33906622c8a5aac02f003a401a1d9c12705ba0bb41d1c3b3074613925a3c57118652cae5958c590ae231925a0cc7d0ad631a2595c56d0ad63152585c5a509ce41747aa4b0585d60bc409284e495a301741774a8b95160cd41978b8a9517306c1988b8c942328442b7857518b1294e70a85730ae22cb2527cb010ae630d24dac9b518ca15bc5834a378ae615c45a9459d83ca1672518c345192d076e17081da94232c142b68b0a94173d845bc49f993f231542ba8b0693f315cc2b88b04846f1bc411b49f39a1a15d459a49e58aea3c424f1c67b10e91c1e68887071a51276e4ed8b590ace2dc24edc5750ad2364a4ebc3ab05c21d5a4e3c9c7065e0cd45da49c797920cc465149c38cee39d24e0cb9f066230b24dfcd3318fe0cf467349b98ae615c45ac49b58ae6398a4d9c32f066a2eba4d7c6790c0126a65088ed50aca2fda2fcc3a90bf12656144828501ca0f3a4a2cee712892626081812a92f33a2c3368ef692c300cc2f98fde9273258449c49739a2219d45e449678cf238fa4b0c6630cde3042467c8cf1b3215c46de495192a237042b68d8892a315ac6ce494d8cf20a2a483c5e1120d251e05a8e36928b08c415282848c4f0a9431349399c0a19a46094935892a24c611686a0925b1d5c238459d8b3a1732490cb77039e074c568490f949e2cac9f38aea920f178c3ab41e783ce040a481c5710df523be2b88b5491a72f0c1988c9c919f15ac2b68d84916f2f141988c9e916b079c87548358ce224c22a2c545106a0ccc19c8ba2914f15d46c1489f89be14aa24cc2fd09320bda447c5711b75059e0f0857d02ce223a2d2c4e70b492276755911305f90bde270857905ed226638684e10da91d5e0948756906b0cdc2a248338aca15ac66a47b98d9e189429547af86323cc23cbc6750f5d1d5e0918032877315cc2b28b6c860715b42b58d8284c7132c2034255866e427211ec4e90d31087e2208650843b20d44198b42843708747ba8d4683271a0c18a41438e1a15dc71f40db86623b1a05fc0990b12067a012c8a7032602fc0a180db004a313444a8c510cd61b7c581875727ae1bec386857910c615d43dc8e3f260e311433d8b8f189e092c21e40bf817e064e1a2814282b71cd495540bf804a050c05f88988287036c0a18b17183a1b8c6578cb30cd6227c9eb85610aea0c0c3cb8863194e1c3498388950e664b0c5d28cb11dfe3f14131843c828730743718025024e161c0ad8cae81b7050c1a280db004a2a2c9eb886b0fde218c9838b17195e14b465692f10b1e162c3958cab1c1a103485d8cb082b708041c68ecf1961052e39993ba81b7050c1a280250286052c09385870e2a036c65581611961036e78b812727ae21ac3f784df0a5a474c656858f05de16c417182e120560ee406d414b868a32ba0a1c025189a050c05fc6df0b0e049c100838d1d9e313a012c8a7029602fc0c993d710c6086c0ad93d710c60d14012421b9ab235bc5a3821f2139009662880251605064e6578ca919662c5c335857311bd052e0a580bf112a22640c9834518a1064e0ad866b11be15ac1a28c4b03d21ccc7548c4e829702fc6578ca919663074373866b0df615ac6568193112902fe05f814b196a0ccc5a5414b817e050c1a28caf195232cc58b821b06724f5c6538ba510d219ec65880f38d06052a05fc8a7017e08f4079889882b70d1462340f3a7ae218c4168331065e0d140ba870d186222745c7815b0e6603cc627423d995e32a460e86e319661c549eb81a110c6329c4168895047a32c413780f3174908f6389819383d21ccc7548cb0817f229c12a80bf032608f43718345113f32bc7188cb284ab02fc0a18345017e050c37186f910c6200c6548b17195627345454143983a0ccc58140bf8f66227c05f8d5f1ae235f46298cb51aca1b9c33582d909b215943c287730ba635ea05fc89f0f6608f437186f9017e0d146548cb3028632aa05fc863101e200c6ac8d610aca) (q (ReplayFast.packedGroup 6 0xf7637b85451e22066c2c0839f934621ca1cec36f0cca04c468f8b3b0ae64a2c46f4379857e365a1b9c34519dd0dbe296806082630d0c09841338dc61be44308e9f189904c661386e30df2218c416893f071a41442e9866500c24c1c43086f706421b5c87782eb05ae1b1c10a81310f323a7c5de865f1e0a4592098c6e30df2218c41690510dee0c8487782eb05ae21a43e582150262403c10982e10da21b4c0cd893f071a174c33293070266197c3a688b115fd04ce37186f910c61b5c2e9885b10c21ed484a8113105a414449f8047071a4c1c49b87b906e6264c64b8d1b00ba0f741c5840d06462752098c6f910c620b449f838d0ba61994983902f0cbe2f22030c6e30d6e018456981311e3a3c8419e8a4b0ade2a4a098ca4d1e3a3e42030c6f706421adc0f887d7026222848c1864b0c86102c201840907d2180c7d1918122fe45f4030813306de1f7c3ce839d073e10cc2788ca282631bdc37186f910da1f4c435877f10d21d244319307105a1994828893f1c9a084c10b837913960afc802830d0d561a1c3428131111e3c82098c32f099e066c7418b1f071e044c25e81310291272e9458bf71e410de637186f90cca21b43e989cb057e0de419e8e8306b10de61bc852f0f71272e9458f21067a3aac59347d78dee0c8435b81f10dc61be443587ef10d21f2c4e58d391a5a228459a900f230627dc2b7864b080610242db83e91f4645fc8be80610fad272e37b83210d6e1b8c33289cb1d1e1bec2a28f110336076c33d887300923d4a4e5c6f7064214bc0fe46b786861bdc37186f910d21d24431882d0642272c5548aaf15a624fc73e838d14ca43bc35b8aa303422a824e5c6f70642272c0fec7b90c9607f24e5c6f706421b8c1d989cb1eae1d3451b8f928e9b0ecc37186f910d21f2c431882d0dae174c8288e7d18f62f244808bbd17462c14807874d178a1364649900a93971bdc19083b30dc61be48188d391a5a34644e590331a19272e69686f7013219ec4e584d91c8a3492819c6e30df221a43a48192a0631bdc19083b30dc61be443087b510c64c1c41686d70ba641441098f65042e427c0cd82d70226425442d902f06e640c468b43738df2218c416893f06e64c1c72688690e92200c85284dd002602b43418252a06321a43a481931a0d40be68f81a11a21408611187daa0132f045dc81d1200f01a47d14ffd87561392728c21515d131fe728828498f708545de81a1177529fe2b788de8d6f1adc493448ba7ae21a443687490fa629fc2b58b9718fe122c63d4a7f94fe31aa7f6c65f18653f6e570811717093f566c3856d1b7d2d5e5ab8b7e83cf079c0954fd199da06846604fcb8cd2198c5e44e458e6a392a4dfc6e3137e39147a88669067a2ed27dbcbc9137e19a47a84fb3977a347c68d841b192d3ebe33186671a213e4e46986fa9eeb0cbc19a8ba6994f2eec1988c9499474a3c43587ef10c6130c7ba8255194e27dc6514f919f622a9a7c4c68106293dd677084c31e413d963328e9a8a9f257c33c854e918f0bc47838113071a231a2a7c5fb0da2153a74dc5d31d9e0e3432f454f9f72153a515c669240d272674d89c91455295e8b18bb29237246c5f28e9b1457241c75340fb9232100408586d101f524b64af8679230e39fc30083bd1259228652b8a2b114234b20c2c6d3030916762bb859c8f731bdc012449d8d861ee2014c02909393ade3318eb68407198c10143d78bf20f5a256c4ad1ee1047631d811c87673c5c1d942378c7608da79ac66b1e69109e2bd84269c1300bc7044f638e3a451a2fcc5e10bf13d8636b90209eab1c6c7a9c28b148b1d0414442538cd6094a4e5c56b139515fe369857e8d6715bc52242578d66095a7a8c56b0df5020e03a80829287198c4a1449d80361272002c1b300093a5e3388e969e9f257c0af440192be1002740ce810cd6198c641465f82b2197c86748d78f36199452b8a2b1142235a52bcb3514ae07645ba4f4b809a21ca458c6f70bd622c40124f499e920ccc7b24f4996360cc45774ecb9d960ce41988b249e570ccc5724ecb97660ccc57c48b18e2a3b2c35c88b095ff2bfc5de8331192d2bfe19a832f17510de678e8715066e0cbc7418b1f15fe4f5c371886b1d9e1dfc3f7838d072616dc78483f106f2044c0a74f1d9e3a0cdc1978a4a9e47306c1998b009e3b29341998a88895b3c5c2564bc79e3a2f1c1988ca09e3b0cd41978bb29e233c240d084ce9e133c2464a833316593ac67888ca106662ce249bc6f910c620b438a87131d9e24bc49b8eb1065e341a788c337065e2c92784c337065e2c625abcb5703422d924d1c67b012e013414584770562268a716c6f10da238b42724c798da60ba463c4f059c2635cc51f44999ea23caa17bc2f70856031c1e484989def27a446f4ee9a14618c276ac095009d3b1e9eb80f310d13b1636a837f0a0a1e3262ac39518a93ac61ca8393196d365e1ac8d9700153aae2b789be9d3f1b5c2e98ecf09e61dca745cc4d18d539c659383451621399e620833f1859398e63f834519cd397e63f856b18d52b36566856315a9393e68f8fed1675095669c8dc704aa2e02722cd1f18d60cf46684e379a5231d419e8cdc9c633c5c1d1cf710746396a716c3e30c6d38563868ef509ce1a626cecdbf0ade2d926cbc1cf0681360e29086989b03029c6bdd2d703ee) (ReplayFast.packedGroup 6 0x74425b85b710461df44798f2c82df14d4398831f02de21f43e18cb1068a313a43ecf07102b3d2c17847c38db61adc765836703921f0c330866f17ca39d46038af914e62ecc7808bfc8f87255463e834519c905be29a87310d6e1f0c55a8d69169235b4335816f17a632c408b83331e0214046b18e4b1d7105be33586db0672085440a816f03c51f0e29a8731063e223c3e18def15b62dfc3c0c4b703a201a408b91550f02053a3e1c6b70cd60e544638e4b10fa1f0a463c4cd077e490c25b84b11b3521f6463833316f221f45b748c799ca336c43ec58f10f9223e36d86b71eae3b2c1b381c90f8625546f747c38db61e0c3e183950bda1aec72148778fd23cd242dc31f11051ace3598d428c3b187418a46b38a6e14d46808d411a6212dc42d86b31a6e2ce4698856f0f362ab42db88230efa3cb408981171d4e3472359cd011a8234c425b866b0db22ce46988aad0d66328242dcd011a8234c425b84cd0f3607c449948299b6e15a45b347fb8f7e1be22b3c56d0ace15d45b547df8fbe15d42b38af08fbf2bb42b48bda8faf1f5c2ba856716391f5e65c85691631122e2458d090ad22cb23d2ccbd0aea2c823cfcb2f0ad234521dcc82d260e24fc7e090ba86fb0ee46d9856916c105ce270817306fa157a3ceca3b056e186a3bbc7111c5e3a24206910284af095c37d474d8d061a4c64447398d060afc7b34707972615ac5cb46b79b3a15ac2b98b788d633f542b8856b1b350a5641688030bda1aec27e41ad896619b418a89f701f21ac48568295035a4ca20cad0a50b6a044c0ca46878cf60bbc34386d1287d1a1e4af82ef053a1b4445d43ada14a16d4089838d07590e762b9839c8d0b1b5c37c88630ba621dc3cf464f8cd2237a271c63b18b1122e2ba8567166111c636882e305c217fc1d483bb006511066b088290aca375a14dce4d2176275414d87a487bb199c5d3420189c608041de847087b33c544b443d5816a097a1d9c57117b90e7e2b68cb6873b1594598436f92be3c1c17583a5076a13921b6c6830c9d0c4e7a7895f01f60bbc27183bd09c90bf61d484e483fb19dc7c791da83ab0f5408541cb830a0bb20b9c4e11f2e0bf2099c38d1ee104661d880fa80c301849e1834300c20d14650406180c2046453d8209150904660308173023207549eb886d0fa604cc15c830d03f904ce5728313173d04660b980610dee0c840ea8f69059a072c098836d066a0ae446f9227023214cc099889482331bdc08c848a86db2e7c15f8777139e2e6c31d8133171d072e87781cb216e309a0e5c2cd27ae21b43e988690e92218c41686f711e22e7c5cc8b93057e1ddc49f88092402273c325840315161a1c0e5922483ab05cc0308b8d249631020b9c1d502e601849eb886d0fa607f418682bf1ccd07f61048b1083ab05cc03086f706421b5c4958b0118824f5c331886305d63c8c60d88df248a255c6198c37084e0614527417380c21bdc190817327ae218c40181d50262257c0cd8f07160a044c1c683a903fa1c4427f897883fb082436f8c6b18be231c48141d582e6018437b83211d0207540fe8209190907f69eb8863260e20b42e9893f071a197c0fe8c5f04130afc40941fd8dae20fc6358c21200a0cbc220879883ab1bdc1d981fc82e7018437b832112564f5c0b988631876200c098819b1e0e2c1461a8113071a0ea45a384fe82e7174c33286f706424f5c431882d260e066c877893f022630d41c68f3d1fd9018603081d5068605cc55740618686018208cc63b0a7d018610486630232018437186f910c607541b6854506de4274518436d8dee0c84296836c86df492c574436d859a198c37186f910da1f4c43487cb10c61b5c0f8900f06da0dbc925900886df243c5748b33096e37721b6c36d06de18ec913918305760de60e88bc086df34bc9038bc486db2ba459b82bb0c76489a104c34304110b762ef8f44841304640ea87fb0dc62cec7e58a7f1a6614b472741d58232018437b832104121bdc0ea420983363d2c78341d592be066c78389d705d505ce9258a6482330464005413380d23f8208cc34302e604cc37186f910d21d243e588630dee0c840ea8fcb1ffe403c299820924961bc437b83210dae23ec5de88ff12022ee4582902700d200bc00e836d07c628fc0c08ff1177e08f41ec84d90dfa0b5c3ef8119022a216c2ee873884130b343248bc50576489a0eac0610dc61be443487490dee0c840ea895f1e0e2c141d483a50d060d1444a864f1929075637b806102e604cc37183211a3e269c7838b0505d6231c1d486c71f5e3c1438341738266018437186f910da1f4c43487490f961bdc190820902e60b3416e8663057e403c3bb86ab0cfe1a1c29f8403023a0fa4204836f244a062c91181cb83aa072c1ac42dd938e26fa104c13300c21b8c37c88690f961bdc0b982dd201e082461e436f916e082629f863b046e3164104909e85bb347c4e38fb682e71bdc190895f1e0e2c141d2853e80b7249c02d81588267018437b832102630b7478b83ab16090186098806106de0d0c3718b351a3234e42b98663193e1bea030c36f0dc61be4332813100c221b43e986f706420e7409983dd06f104ce332928b1e4205cc099439d86de1b8c37c8863105a4144332813100c21bdc190839d042a0f7490a856114a60e7c728857317790e7e37b839f0335))) (q (ReplayFast.packedGroup 6 0x1b0436486cd0bfe0bbc1dd812b01fe3602008c1bb014a16a418c8011019614b4177829703b61b4c36686c70da20b8c234825d01460abc0e483c7143a18548648d730b7e172402a8007137e2e3c0ff8069096229d2065c1bb0022029418c852d03b646846c68b00802306ec052801f063e0c6429681db0c921bc42ef801105de1b4c36682e308d209740f181eb03ca0f1c30a86170c3e0f9406541e3845e0292008c1bb063e029432485df0de214b40ed831902260ba48d085ff249e198438d86d51312457c26b84e709d20124217825d045e07242e4801104362ae41008267169614a40f18d5e84cf237c3718e931e91004613387df137e00440348a6114ee1b8c5184267849a099c1f883ef12d248aa133c24d225608fc133422f8e660da2100ca7d15662adc3718e9283ff2f3c5e68ba514ce0b1457541bb814a1ccc2d4831f0632192c251828d0b020ffc94b86610a5a076c0dd82ef0da61b1c171802504ba0abc2df83c70b92287430a8e6d25ae0154100822f08d6001c0348a6b14e629dc5248a710ae622c40ff40559c663fac7cc901520323e3480e80e105260152100c3f104010c765b085cc83770294296831f0c96128c399828d252e0c641748a69063a16fc0f581e5083e17249a0846f1c462d7c0dd86f1093a457c316431d814a14b40ed831f0c961ccc18c8ad4855f1ccc56a428d863e192c25180a50e6616a418c852d03b60efc15782ef0da61b1c171802515aa16fc1e385c90b8a287430a8e331cda4adc71189e7045e0a345c783f11fd63e6480a8f8d203a038402ac05509090abe052852d03b60c7c32584a30e660c6456a80e30b8a38fc33e82cb1c4508be80191c9047e48ba065c2af0195029618f822f014a272429f40a5845e007c18f80a5046b0bbc63c853e814b0c7c29f831f1cee0c7438c891902520ba400f885d09be0c7c325822f0632388c1038235143608cc1ab80c50192146401880a507923b7218ec31f0a7e0ba400f831f063224640948369139a4b545b5422f86320c7c18e801f0a7e057c01282ef05c21b4c5c6871f0e42143c266864b1c461b74103822f08420a1406282ad0a2e028c44e92d7000e38943ef8b8f154606fc03489790fcd2e3e80c8201a3aa08fc91d415f82be08025c6c31d05de0c641708b2f063e00e25bcd0191e52465a18ec01f063e0c64174831d06d2273496a853f1cee24640948b79126e19247c7871b10b92de648c8b6b807208bc11a8031214e21725b0c51707ed0dd63788e1d056e0dd218ec2e9003e0c7c18c871f0e32133429f8e7709be24640948f8f0d320c747118b5f8466082c8af8a8a96ab4634801814522492d262fe82970bc6178402e4b479afa354c2598d6a966b161c2c483be965f2a144e6822e9643242c7c64b1f8c322b8c008897918b905f67ae80a682f305f411d817896231cac1884b018466388a49bc29702520c7230cc9370c3247223cbc2150f2d2be689783f122492b8e7c682f91f992b565428e229573314c6288b8f2496313a551caa315aa12c455c4ae18966312a47bc46f11ed2ab68f2836482f705ec5ad8cc517ce3654125815721c123de21f8c60917f23dc45f4aa3895e12dc55e4a518d660092069ca5d14be294425880d294731cc451c876306c92a8662a8c5a95170fdc0124a858ec60da253dc04d131129a6174804d16aa0f12527c04d078903460689326949b4674834826b23b928fe1118d4e84af2e1470582571ba105260a487e79d96237a12bc57304ad11de23b87e6947700bc00e812a88d3042c33c84691c7d28c6524832b14c5283638884ff08c5273e08982e916bd11a68cd804b08d23f1c90b8c3f016a31fa4e6c0b5018a07ba042c4cd010a0f5a481c9791f4e0fb448149cb81d2516c0f749bf974e2f6c5768bd9058a29a24d3cfe307d63f924d1c04d05e1264e84583f12109195680d90110caa3f624bcd0151fba195480f4969847e471200fc319003d25560768e0e926f0fc478f49338cfa3cfc237492ba4fe488432a9278921f0fbc93e4903a4ea49bc32a921e92031a9c32983eb0cad1ace92c8ff707e2491a26dc8ff1ff20fc492443a7941a1acc26d8ff28397142c1d381ca91ff496c9298655243123ee33b8874919b032405b92d5119923ce25b90fa90b73fdc92c83ef24a10e2e368838a85db1b442f285e70eae0bb23f4c573022e1fa2404c0691f051fa61ca87e91011206e2b9856516e51dee2578dae8d673e7c1f58fee8c1f31441a28cb289c71b64307400d8d6600340b7414990b6323a096c23f23d1003629b800d19f60c641a28c8e801b220c29b8ae3170e14bc6e98117191e00343ff811b219612e447f823311f647da006c52f0a661adc29b8dfb07be00340ed84e2801b1bc47058e01108a2b8c5c381d11ba6045c006812d0ee2146c0a4877b100620fc4e68dad1db637aa006cae3170e07446e9811719f60ccc479800d103523fe321925c91f7086411182371c0d23ce2b98333100923c621f8d5082df1acc0b7888e918f0134043802f0255223e42d8437191d216e1a28cfa82df0c7c398816f1e7614c442d8dd11fb62e1429a8df90ade2b840e88d79111e37fc1ca80691c81223e6468d7915c20c7c0ed86390466381403482231f851f0e96a80ea82df14c40b7477d9e0e142c189416f8a6a0c7c35b885b02de2b0c5b28dbf1aba) (q (ReplayFast.packedGroup 6 0xd6c0008095166a0efc54181270e850256008835b000200e42c190c3012a38ac0ce828101ca0b544aa82cf0eaa031400c926a812b0c7c00080110072192c1ad90c30632049416a8095059200940508b610ea902862c184d1091e44f4710881e812b19f4861403980023dc401c40118002052c008800100ab0c7c256853e80970bbc3638f051cad00e618f853e8023000400f831f06320044025864b077e049c17780390dba0b2c21080950a41012e18c831f0c9600040088b35077e0f0c09384df003e19f41778c7306be00e40d186dd0096360c210401180020c7c7b8814b0a7d000618f831900220d6c1ae80010d961b04386871d014e0014006805503ee11441db85cd0a7d0156364871b0bfd003632584a2800b27b4017842e8003004418f800500aa034406c8001110208ba000c00500220d7418f80a10022001402a80d1001a0d741ad801f063e0c64078858107fe14b42e6846b14d200a428d85170a2214642d082ef150a096407b816b0002046c146831114b21a4c52d40f19cee08d206cc45b08b1034e08d831081a3118422f4055800a00441ae831f00aa008447d853e80ab0014008835d063e0154050d2970cf621d429f405580aa0014006801106ba0d6c18f831901421814012858106390286008835d001a0154002835b003e0c7c18c8f41151611bc28e85130a3e145c511849703c6041c84685810b990156002800d002212940768035009e189c2a582cf1e86031415182a70a5a16ec709932306320c7c0128f5700220d6c15880550796034431a80a10226034c28f800081a70a3452e40d1863e223c588892a81433d5c31a86df0df2218c43488030f8e3a2c85283f3072a378202ac0110562007c18f83510afe240c177816f1d96044c31a8256809f119c2328a82806b11542298a82800b00340028035009e0154045c2ef0da2468a02ac0350146013c002800d00220d741ad82b1003e0c7c18c895502be0bbc0ed92db0a7e1b4412c8a850bf61c8c2e68e6d0a3605c400083751ca9013e28591a0806b001400689af001a0014008835d06b6007c18f8319052e17f46c6860101b2178c2f0854b0e061c8c3ab83e70a7e0fdc2e688bf137a0c42002c011006a0efc2968507099a0d74392831906b62154542850b001a0ac418f802500aa0a0413e804f00021dc428d851f1cd63ddc7ae800521ae051c10d4055806a0efc008850706ba42aa027c0d31546422c8cb818321b500167b990191eb23e644a0901501ea0012000c00104023efc045826b1fb900d6008800d01e20d6c158831f0632028416382c9004a0fdc28e85130a3e145c4f381ff006a288c0279217079e007417781e507ce280406980c708f20c4470c82a100aa408c03383f1237e4572027c0f1001a0c6418f801106b6028401283f7006a288c28f81ff058e144c28e89e704c20ac402782ef03ca022c17182e101a605e427a87232335013e1fb8a230a3e3de40ff851d04c20ba41c28a01062206d415086191f7e3eb480c8f592006405402380df1d8100d618c801101420b1c078800d063e0b2401283f70a2614744f383e5006a0f3c17786a11e3500d61fb851f0a2e0d6c00f83e50aa6071c0d283e3063e0c6416385130a3a279c7bc81ff04c20d741a881070a7e16a42ce92b7009e180c1fb82e90202188434c803506220a84243810d132601a4033806f049203441fe410d9f9a3eb480c80df0a450286008800d01e20ac418f8319021a0fdc28e85130a3e078c05082671446043c0ed854b257208f2087c0f1001a0c6418f801105620d7408683f704ce288c050851d0a26078c28f81ff0a2e0d6c70682c503ca043c1bac28d01a50b1628490aa84cf004405080f1001a0c6418f82b1021a0fdc00f83e304ce013e177804f09c9099e078800d06320c7c00882b106ba04341fb801f0a3a144c0f183e50142041c29f835b0a2e17342bb92b703b6147c1748621047b096458f41e3854a279a086c7b91ae22d2c6a98bd70db21e5a083c91906ea04a402740f1802203b4252800d05620c7c18c835101b203c4266848f0922125429684a90cc209f4012890317aa05bc46f86df0c6a2d5c1998cf881b32554008400d803e0c7c0f1823d02be08bc00f81e3047a057c177801106ba0d6c18f853f04ce17dc541800d01ca3f1a006c31f063200441ad81e3047a007c0af82ef05c20d74542853f04ce17dc2548a830b7215dc1a8919b0c920e3417082e30da21b1c36982b104b2003443c80d90166041c295400d821a1b4451383cb0a3e35cc0068179058a0f1a006c941001a0f1e1578ab8801b0fd43e388691ce24f5c0068b5b09621952133c2e30da217fc08582670e460b544aa85cd1cda145c7fa857e858b01a406942af96862cfc58b8f1915d50a360bc894084cf042c050804e847b078c18f82e9047a08bc18f801106ba078c174823d06b6468429f86491f1e1bc492785df0e46255436a85110b9908f616e8648845f008429f421ba32e0fbc8c9420184023a62045cf8d1ee63d647d68ae3011508060a38145212d015680e8f7300aa3eb20ffcaf91f190006000890b208d07ae51f8c4483cb2de45aa890b07e23dca0f1c31f0c9506ee46e823d0065032e1f883ef2455029632384cd07ee1ee46298b47202635da02acf99202a28f47c64011814a1ccc0dd8011004219dc4e489c30d96) (ReplayFast.packedGroup 6 0x5ae0b58345068632520b5cc1f067e30ca0afc3bb05f905267d0917907da45da0a3c331066a329209acbb7065e2f2a098cdd30d26373a033c10f0ad63ed44758066821f239c47e410d919e1ac43bb89e8820f1b4c1c540f79eea329a072d21b0509038e07180e51b9103d640d8db90ad22da2078c39d0f3d03a686f833f06863082072c391072a369a071c393072a362a06cd281168d03460e881cf1a69029656b81d315610256552858f154d02064908aaa80cf1a246fa4051882615cc2b28a5480973fdc8c181452235005e67e83451921004636386d3000b100c2954001886e00440008e8d000206040088001000a005c098867905e214fc3c781990c11005e000801700220014398869b099a14c41df804b1de2019c34f8603015e02e405e80bb010201dc01580511e65019e03e8077087e26c2028c3bf099a0e9c112851700cd012e00880170a620014398869b077e00047998b05006200bc00e8645056e0f8c51c9175093618240f0855306c9005e008800121de14fa002c001012a1cc41b2800105e2012c04a854b00da00440008b050062096439889fd099a3ccc31c92af0dda286c2f08131257202940e481e1000a2eac0c886970bee005c28b8d7300a222fc47888d1217a08ec7fc4051899a034402888d1217a23fc11d92e320550146479805081a3034447584da81a310fc6cd401797ca0ac426691750a5610342c583a71a9622fc00b8d691d92359a052c0010e620d9a028ce05191a014460a40958096004400081310a7d012e000809500963ccc29f404b80960004325873106c902861b98c84812b004400090ee80a3088c526404b8002004417586c70da60bc4092806d21de14fc20c81e30c8a014471640178ea6183a008c0010302000444180170e6600041788011252e012c1b580e3036e0a2a025c01100020bc400b873300963ce443e850d01f5012e00b80010a6a192c02540118002005c399836500020bc47a082eb05c2096436386d303c6152c36880170e6614d41b3841f01d2185416782a70a5a262400e83e7218200844aa800105d6005c178873306ce384486486c70da6107c30a92d700da004429681c90a6a025405088f702f60be446840a197ca028410e8ab911a242f411d88df055e3e540bf8f4c8143234447f90bd087226fc050921307e23f4a050c26b04763d3204ac46f17ca005c29a8bd50291005e0008181002d009638e870d0e36029c8ef8476802f00044418001004a1cc400b853110fa025200bc001004a005c01ac6ed11c9005e00082eb006a009400080a10cf60b8400b80972335005e3768731155a028433d84190c7214c4052802b078a005a052c2e30da61bb439884e51c5a0f8c65582c706c902863988095812a0d9200bc077002e3be2012c4370049005e03e80af017a005c2374055936e14a45944039a4ea243c80f40258a7e00d40008585004a015401c8a230b0a015417882eb139204a4008818507c202843e18f4306c50286236846f0e3e19ec49993b280730f8c01c405580aa01b201cc2ed030a3d12012c001006a00e4324800105e20bac4e489190d3e009409486c705c200cc0e5842707ee3ea409f92b5113d015633d8ef880730bac4e4864b084100d621b803900aa1cc400085170a3e1bb420c853105e221cc00e8225006a0f9c30186390c3e0d9400082f10a6221cc0248815169a0ac403387b3014a1844050823b21a502868fb872b23e5019e2668067154601a44048fc305f20282033d25b24ae44647f991f1091a019c29140a598a231145818c1d014a19b41998ec2814b31445708c4481433fbc7a68ff3088a2a8204ac9cb06cd015600080390e6214c40ed8b2f00aa3c3400087310a62205437684190c8a3c1c46682f103b6097459784cd00a214c4439801d085601241d388f111fe234421c81ea80ab0bac36887310a62076c51c836505d60b8c36986ed054e32aa028c731014100e601c853e80970bac7de82e10ec500e600082f100aa192401c80010246012c0288eed05d6275c49b404b80aa1924000803923ca133402582e10d3e00943ab809506f61aca02ac00100aa0bc2050c87901d20d9a02ac0390002479402a864b1f79015617582e100aa0f8c470875680ab0bac36886f123ca18dc3be82a70a961a8201cc53f00020bc40008055007201b202ac04b05c2048c26680010eae01543248233012a0dec49b8a50812b1924091850b126e029202ac3e30842142c0db8f8e80970004175403980f602bc05c828503de3e9201ad2d50c1100464d18520800b107c41b400186320004008871b0e1a001401a81e90296029c206873d00721d5435381350a3616842cf8423038611f43038e29068e206432640398e1a4b5c38e86c10d9616ec987852b0ee2067a01ac039000b004438686c10d960c6400280a68023000418f83190022012c0f487330a5a0ffc01092970c96009402a80350eaa145c28c83f708d6077c027c2e9090500d60f480ed006a013c1678e131a923c3c06292f480ab00040a5804b802200e600f831f01e200e2008c001003e00441ad835d012a012c25692db00aa160c79c89550eaa144428c85a10b36034489b40558002015404a404b863e007c0008011012a0d6c18c80a112aa00e43aa85830a2214642d080d100960672068c121024a0ba42f986d4814347d42a740958022))))) (q (q (q (ReplayFast.packedGroup 6 0xff41d283b509ca0bbc36f86f910c62f9405a8803071a044c27f8f7b0a6603c61938b2a816b1b7c0878e8b051a0e845c940a3816a177c1bd86f301460b7c07883ff1df503c61bd84370dee028c2a280f103fa05ca078c37b014602d40c8838d086e151437986d727ae218c401842102260f6c506870d01e2237a0c8c4370a8a05ce5f288df14a62f5439c89b8816b02d40ec80a306f610dc37b81730cee0f142aa86cf0d921b0c9eb88631006064423183ad1ed615ec10d87250b361cd210dce61000906469eb88690e92218c983854511be15840c882350ae62cec10d8b3683b302d41bd84370a8a028c1d781d8816b1bdc05a81fd06f610dc05181738a8a076205ac37b086e1514051837b086e0b7c37b864902e600a42518231017602d406486f506fe0f9c0ec867707760f5c04d88db0a7e166c2dd842283b30fc45f288de81470dec16f80a303b2177c2ff871b05b907661bd84371392076448d854511be14e414bc3f3067e3b8a0ecc37b05be028c1778129024610dc37b841f07aa05ce16686491c45028e1bd83b1139210dc16f86f701461bcc2ef831d1eba029c20c40a386f610dc2a283b11392028c1d586df0dee0b3448d864911be128c711856103b23b9c27082f702e6001c9768e1f238e032425082970ec205c47098a6e88430dec21b86f7033507660ec87d6883f19242fe44199d8a066a209c6830d122b7c6fa92f117050dee1fe86f707ba2724030800103820f142e786c90da20084177811308260dec4da88df1ed22e743378c8c88271b7c37c88690f960e841938413068a100a209caf7127239ba201d02128ca389a193ce63068a0c9a1d0c34507410ff6036806087bb0f7403080010806104c1fe93d710c620b41d38f49083220fc5d34419867219441cb8b1888271b7c71286fb08260d144fc852d1421104e29983f288071b7c66a84031c4a1bea201c7a5068a2c321eec061074e0f745f283fd11be0d144fc43fd868a0dea1eec6df0df221a43e5886300c20e9c20186d707ba0ff43cc837b1d96408457b440380021bc42ef8efb06ca0ffe134871b13120bba1fec0010a662d321eeca5722c60f721fac5770ab50fce9168eba87e323bc4dc820317a90fbe43f8557011d0f86604856b17e502e605c80af017602f44b18e2287ab082c2f980bb0461079e33c84b903ce1d044ca41e7897225340f383cf87aa0f3a1edc6770bbe29ec2ff43cb816a0f3a0f3c285050619e402481e6879301ec03b80af01763aba1e2c677078a17ea1e3c88d16fd0dd660c8d4518320dd21e2c8bd0c910f0e337828c85c30b8484f43778ada15ac5ec42cf86ee0c9c1e182cf07890f0e5d98d5719810c9e1938ce2835b203c9838799035a3e1a083c3df05c20b8c17481071daa00ca1c5cb8b23d630aa1aecbef216e372a193c2cf19c90bfe6de81a11b3107360118a9519d632f44b6896f19c23b4c37d8d57062a27dc3a290ad0d1a075c0e69400858f2ed46778f0319e9071629c8000835b0c9c94f41418dc2050419889c1182a2fcc5a78bfe82832f944f486fa818727a436b8be5058e05040c583c318222fbc5f0891117362fec60284150dc60b6494784d90966071443188611d261dcc49e858d0fe6203c2ed85dd056a0b0422480c31f0d05065f289e906ba0f1c0a08b97173a2e441c58b9482831b8416c928f04460b3c431886910c221ac5fe8c07122e24545f188030e921ed43f790a505fe27dc0a081ac878f2fc41678b9286bb1b841ae42c7858e338c1e2cbb11aae32fa163cbe5058e0b3c1e282bb17650b1e6118c1f058e30aa1e2c6e1059e24f49de8ce487430e84666438b8bb20e2a1e1c33111bd0ef65d48cb719a2355c66443a78a5e00021d0cccf19a20b3c610439d99ce2c9c26a8a9a8047339c6618cef004633421c5c681082a12cc4a1437ba0520cc479543779856309460f8f8918510dd615d8bca86e718ec8f0436b99ce0ccc5bd436584d218ec5b1435d86621bea18ecf150bbe05bc44c42fd990631a463e802318b90be67e88cce85db1de41bb900e859f4a3c3df900e85970c8443e42c9a3c608ca163c4150f910b163388d88855f2a5441f8a8c852f29fc37d856d15d905168b390ff028a3efa146c2bb10e1017e02f89f685030afc3e7427d82522172135c6f1210e2c2a12bc257167a0ccc65241838cde060a065d12b0196269a133c8450cca22b2071c2b11ae9018e071806284b3257c2f94257866e0cbc594424987420f6a10ec3ab0ead076619f848a836b07640da4191849221a43a4822f0ae60cfc0c8421b9672263c7fd87c88323086c10e8b230d1238e2078c54501e207940c881fe849308f42b9833f164d08f619f8cd0846b3ecc68e422f821e38e4112c33f1751087664b85731629086e57385731751080635484a5077107fe41485730aca2dc20f2c1e50ae615a45f441f783ee19ac3398bb483ef2ebc3378cee83d7330c2b88cd083cb2bbc2b28af083c715ac67041e199ce15ac66841df993615ac64b41cb8ae233220e3d0171bb615946e041b5839e2bca0d2d0ad0b220a420d1d09b2381034606881a303b22df20d1cab101a22cf20ccc9d3211e0fc475241918cde1e6419f9232830b0cfc1a18c2c83070cd4429417fa7f63ba20bdc50b118d05e607683d0814b029452f417184022c847b94135828e04d20b7c3bd1ff9) (ReplayFast.packedGroup 6 0x33746688b2711922a6a0aecb590c16330a08fc6830885045621b81150146316c1a28cbc822b0e9c11493d710d61fbc430929110d21d24009826106a2028c181811502ea130c46f815d138a058c0c9811e82c70d14642415d8dbe33844b7896d19de1d9477e872d13ee0ad416081ab0ed1047e641834519d904569eb88690e92028c261811502ba151c08f8b7482bb33840c98cec823f064c5bf41159702151c677406d8146130a009c437000214bc036800104520734167817d0026045436f8673042a4a742e780a30dee0a7a08ad3d710c620b40be86510ce608543d681150e2a111c13c82bb12a104569eb886302fa1b7c3398215253a173c43487490146036c08a82cb0045045605186f704ea3702009c6df042a4f5c431882d0ca239f41cb839907ba1ac40ba86df0ce64a742eb85d50d764f5c43587ef10c6203c40183e90c06028c37b80db09f232ec4ad895d055e069408a873f0e76004c3c387f1281a05740b1841d07a632e41ef826b2282047c8e5417d84b61b7c0d0817c859f08a416780a306060b4471288df066232f2168c229014619d446f833119c2355c67742cf81462e641a28bae85970aec77e429f9b1209d615d889727da19fc11ac219218107360e6800100da0e8c1ee41cd8dbe08a49eb88690e92218c41680a3039a08d413a82ff1b9a36146ab8bee84eb3b7c39b8bf31d5a2f6212ec73704b72e4c1a28ba8846b4f5c431883f105a08d44678be101b632fa11ac73702f9073611480a300da0f740ba8351039908a62998000839b1b7c37c886b0fde21a43a48e250606237c0e68331068a2e6205cc0b91289086e337866d1775083633a8d928157012405541eb8d261e6a0f3c9510d62080c467410b821610248d141d985ca23520ddc1bb00661b4c1f1852a833b1bcc0f6825d0ece224c1068f270a4a47f20c8d143014d05ce7c5819282cf254437d414b8762050631d8d8c81e316ac35440c3853e0b42059c5750899028e008895f0146153c05a810b0166102400040b99dce08a435140b38022018416f80a31f72257c05a810b0dee04dc2a784ad016602e431d86f31b6230fc2a680a68173004405180611106257c05a810b1056153a059c2df1f72257c05a810b026e162404c8927078a056402d8f63033e0a8c43f82d3080e023c05981dc81570f3c07240a38dee004405180fb0cf2180408586cf0d86177c7c786d105de178c36480ab2336012420081e7004210dc36f86f910d61fbc07f80050522104c1ce83450e9a3232002c58b000902ae33c894505de0b2c18b80ff02560124522894c8147004405180010232076c33c83b5075e03948cd894704bd028e37b80110336013433c80a30da21b0c2ef82590bc603fc0308945062d028e37b80110336257c8d180a30c7602ac4e4816f0756141417b80611eba029c51a40ab83360b2c0ed91a10de60f6c7aa8ebd014d028e00891a30dee10243244011814612b400885df01720b7c21b88830de60bbc05585ff0cc21c6c33b93d710c6200c06189cf0ae2052c0788141174d03c69258d0f067e3302055c38d014602e416f82ef0242044c0088437059a3ee425680ab1f02135c51a80a70a8615349c8822b0c9902ae055823d1a3d030e57f88df015603c468f40ab8156030c19f8bbc81870cfc9258d1c8173004405c8d8d00c218ec00040b987fa004405184ad00c2000477d83650cc21c6c39182ef022604841fe836504d202e2055c0ab175102e60e0863b071a385408e86990a661d9c9ff84d71dee4bd47c083bd064a0c8c8a740aba496333a008c6f70172028c256801105be10dc17781130156162433b83c5233202d2055c21b018615c4055814b9a2203c619f81ea81574f5c4348749015603c40a0c33f177503c636f83c3067e492c48240ab992a2e9c0558e3881872f949eb88690e92218c983880309fe13e446f86bb178e03dc45b9025138d004605186f707fa02d41e28010816b1b442f085e315a1004605c8be501460184000835107fa2d2436f84ad02ea17fc38f872301e20b8c05a85330df21bec43488610f961d2494880c302ce04fc008858b028227041a2814a82830b3c1988f6d2781030e06189c102960504086c331182502d636993d710c621843d687bb260e4a44086871505ae2f9403081e906ce0ba405a8e2b033a15c403f815102fa05cc0f591fb1b5505f65c88345174d05ce36f83c3057609d4055824b068a31720a5ccf5204233e2078c0b90bfe1c8c38f8be50146018400086df095a0bbc08986f910c621a440187cb016a05cc0a5853302fa03c427c88df03221aec15881d9138208be1a2840319e9076636f86f910d21d24167887106623aa499e40f18ad603c20c8c36900c105f670885190a75052e05180b900c212b42ff82eb1f720bbc36f86f910c6200c5f280b502e61c6c1fe80030daa273c2b580f10296096c3818a1882e7044c852806100020d440ba8533018633740a08de6817306441d780b90e1a05f205cc38d014605cc16f82ef022610dc44193d710c6200c256821b09f6135c0c88fb902420b3405c86d5060e076210dd3d710d21d244319307046a08bc11e40b98bea02e42f941d98812388a0c8c173086e0b3405182df05de048437b8649032202e41eb4191814612b437b864902e60b7c17784a30f1a0e047ef417380c2028c2568001075e)) (q (ReplayFast.packedGroup 6 0x96e0ac8927071a0a8c43f879284a734cc2b58d1e846b03cc444422f85ce462a100cac71b8607445b441e79a4215ac69a41c38d123a8a0ddc4a5246106be1bb83b317d5059e2f58da1072e059a06cc0d91bfa1dec6be41a99dca03920d2c6f5056e08ac0dd404b9efa012a0d0cd1d0ad634c20bec70d04c505369fd830e821b15c468b40ad806e0182025cd150ac6345a01bc0090046012c0008037015a0d7c1b08909040e068487340ad8d36068425140378132162400083e906a205d40cf8771015a1c640d281a1006d02b633d85890d36392c4898f7f0159036e04c867b00021ccc94b81e91ec606ba056c69b255a029c0e1852a8097000429980010a5e17ac7ab93d710c620b402586df1d16398c2b58f51138202b48f580db19f102b61a28bb4809702b42f58f570dee4f5c43487a10dbe04340258215051a0aec11a404b80020fa421993d70046218c43088690e9221ac3bf9291260e16240be93cb1c060e641c786df0d0a3f1402586831dfe39347b684dd05820ad40e481b90d52084c23f814d265505f62b58565053e301a086c25b249631a41a28cce815b17ac7ab93d710d21f2c431882d0dbe02b40be8e631ea227040d4810d058d06a62e8822e82fb4f5c431882d015a1b7c2f58f5710d21d243e5843300020fa40f390b5035221c40be82bb07162e745cd83231d6d05f61a2881d02fa42dc5d841e78ad6019c2b2829110e21aa414f847f03720a4c0708a13142e16620d4c6890d0605f667983311821012e341804a808f4f5c023868310c621a438f87490401012e0be93d6806f460c7fb804b223642040d4803683b31a943f2414d829a228a0d2c67b0b122a0c49341a18812102c3c9417d90c620b449f838d10d21d2498390bb0d521aac20684a5056211b438f8368815b09741ae4047910e204a011c061000214bc03680ad00464f5c434867b01e609840f393d710c620b482886df1d9e011c9838e4d0cca21ac3f784330db205f45fb87990c160dac4bf8cd10342084c1c78541034a0764342417d828607fc305817c83cf01b4056802327ae21a433d80f31ce1076626e873b20ae0a6a011c06d015a09ac13a81e7000214bc00093d710c61adc14a802303b2094a011c34527ae21ac3bf88690f961b7c67c8a99105e13540e88023022e3124679429599ca05b46fc41e78bd609d40f38333185509d6000867b27ae218c36f8733252e050c4a4853904ea055c54c88c9199d09d66f48cdb1b6a15cc0b6426b961e0d1459242538db21adc41e8dd083cf31f47408a7e815b4f5c430929110c601b421986d90bd63d5c135800107d209d414a829703ce1a0c05689571ca62eb2056c8c327ae21a43a486830d5211fc36f81b91f8a0a4c0708863260e393476786d9053e094c2b780ad0c1623d43b541e7a7ae218c0f3860b17690a5e9eb8863105a0a5482885d304ea000413585eb1eae218494888690e924c1c36f86d9052e255c2ca8bb50d06230c7e2865b0d52165c07088f503f60a3a13ec12304f90a5e03685a927ae218c1f485eb1eae10cc14f8539052d0a7e36f8ecf27ae21a43a48863260e1a0c4618fc50d52094c070847f0faa20ea14bcca9213a3a2a14ad3cb04eb1b7c73e826b27ae218c2f58f570672427436c9207000209d4114834518f909d6667853919c908d694e82410cfe173c11a426b8dbe09ac13a90b7068a2c3a13ac34515c909ae5928e7d15cd088611085630ad22dea110cddb0ade2dc20f3cc090ade2bea0bbd0a5141e05dc75941d98666333a036c009014601b40ec8d0d16a60cdc9eb886d0fa62aec0e78a211b4907660f38221014601b400481d90a5a3b82110c06d0146229c0f3800903b1079e004806105be079c03680a30e26198438886671c4a2dfc9eb82ef10c621b456d81130f161f4c0e7830d01c6063a0f3c06d0012028c4f98d370cce076664f88de80db076403680091e110766036800903b23ac436f8ecf072614bc11040ab81563d4a0ecc06d0012030426741cd872e13f2036c009039a01b414b88de839b14b40e6806d03ce076458c41e78012237c5298573067e32da0ecc009067e2cb20e6c1e703b20b7c338826b039a0f642b386df27ae1c342708863260e282c00f8ecf024604a421d879d1c5e2792135c52d03cf00240e685750ae2294c19f8b1a83b3002403041cd8ce2237a0b3c3931ab50586089829482bb179c0ec41158cc63aa2083c63b1861008e2b98830803f15e40b0401386a22482004c001086e045400980a3001238c4114815d039a000471880a309864f5c431930710d210dc00f8023087a03cc7e282470e3e0ac46a3836880474f5c431882d00460d14635920518bd007e9eb8863105a24fc1c680011c62028c26193070dbe0bbc178801f020e103485d89d50d06059c1918022839b4f5c431882d127e174c26188690e921f2c98381e711be073421e811f0646307c2018cbe839b008c73d920518be40846d4415d801208a421b80011c62028c17e86df068a0be2004c0a3022a00041f482290a5e130c9eb886b0efe21a43a48863260e20b40ae8b4d11be07342e9893f20a23f14461843d0d06047c11f8293064642ec3548cb716322a344ad8009127507365a686df05f20cac5ab415da7ae218c41686d7137205740e6854719f2481466841cd970a48145b341a199ba163c1ce417d8dbe) (q (ReplayFast.packedGroup 6 0x422008c0350022037201ac035017e0cfc01a801104b500d6008803504c20b3403380350022012c15c81c704c231946b78813024a02a2033c067006a098400882cd00f2077c0f080cf0572204c3418287216202d431c811b063648a203cc01100f2094c04080c280f300d41308011059a0aec19f80f10496204c09281e680cf00d41308011059a01f406780350022019c0ef82b903c2158477a88130d060a1c85880b500f2046c91e407d821a01f4040c0350572020403382610e1a0044166824b024a1cd44fe81a104d642dc06241a1806a011c4098288824b1bbc16f831b08f6483a086c5611dea019c00880350102094c15d80f11026011c0f38a3706360f42078c011034101f600880cf00fa15ac05ec33f1a3901f600880cf067e34c2033c10d002300444a880f1006a0aec40986b080230044033856100fa3bd4040831905be4bb4249894a80cf03c401b80bd00220704000401180ce004401a80f10e22031410a8e47216e3812008c0f1006a0984008406780ce03c444b803481e30f748b0826b000203c401a812507c60704144804704c5049601a8689079e213c983841b04c503c61ee8286819f333c2b58ce4818737442b58df8817f30842b58c2480fb00d41308561086e01f405f80a9006e004422040bf863e06043c7407d93d200d433b8c65038e11040618047857608540674035806a10dc0924035806a0494023803707160d141434047824a02040d7804700fa02f66338345016b078c6654047816a011c1a28706808f049418c8035039606bc09285610e220f8400080bd008e080c6ac81c1017d0196388868301e23db201ac1b3037602fc0d781250e6202044d4870d13fa35641f08541016a02f413d803507d2085c0328706842f1a042e987110e1e0b6417686e90446403c35f88390ff220b442890510bda1aa410b84f3073506ee09281bb04f70c7c09241b3824a06cc0f9c31f037722a400041b3835e049417280810ac207cc03e8441013219ec053840d18ca174c2b081c700ce06ec4a141af824a06bc13d8b2b0ac227a4386808103661cc479c830312a21ac43888ef50dce1a0c18f8001160a355445484ed260e233c357877684f71e240d9d161086e00dc0518302824b0494086c10d067e06ca092c12504f60a8c14f804a8547049413d833f01860a7e386867b02b6020214dc67b02b50a266e4856b1be50a1e669856b19d109ee05a833f22ad097e179806083972fd42b58c0a824b04948ab87890e0e0cf405a412581ba02040928789004a397c63381cb04b730d42b58c3883971e2415f8b410102049438885d3039620b442788b88397096c2f6410da2a6043468541258f1204920d9c1b3039632ea0d9c56b073d049659580dd868a0d0c0ef40c78c5e18cc24f876e818b371c2b58df0818720cc6b240bf980a15ac5f740bd980e15ac5f840b5975215ac5d640af85620d5a040c081136a0d148874081886e3a3c3c480dd17ee1c4415f8fc50d6d01e633b86ef0e1a201c2ef829b159d0196377831b050d010618890f11c45004e0098080801f003c9fd80250e1a1b3436486c10d9610cc13083db07521db4314864d00ae01e42e080a7008211444ce80650d4e10c40d980c280f34fec326827b0472150a007c6c911761c340128679051228bc00780a6804b026403e80af017e01e434d829f22760314063802504be0c1a03cc159015e274405f810100fa249c05e8927054602bc05f80790e3201f41f7917a80f302bc4e880bf020201e41eb86ff016902f6a0c92f4815f016c03ec54f00fa02d4049c63f000101f603e80af017a024c04790cf075e134a05ac0990cf21a1c09b894d02b202d42ff812505460ebc1d48001006621fc16982e1114a13dc4c840e383a60cdc3e9879106b2038c4b543f199ee0f8c19f8d3e85c7074417143e3886e322c1a28cf6829b0b7c18c86f50299042e05a810a87bb14dc00043db8bfe1c6c36a43d98dc2267c71e43d583a215bc2db42e993d22fd460081bf05d2302a1e9c00100c10f462fc8b04879f19bc7f443c580021cd21dec3bd067e32ca1dec0011a050c76375831c877719cc7f4430f861e34e415d8bc2876b0ae45ff43b39a0a0cfc65a43b189ee04fa1d6c34515390e8e000832086e310d426083711ce5004e5bb801303a234ba1d0c71f059a50641e88288873b01dc03e8472871731b42b58c8087130dcc0004381872e1ea21bdc6db1cf10dde36c8675105a1eb43cc8651088e09e21b5c67711790d7e1af82bf05762ef21afcbf30572347a076c2cd10fe03b41af4367819250c21b2c3891bed0d868a880c527b50d7e06481a681d727c4075435d8cee4a52161c2e705850cae4d6833f13190c9e3238006850f14dc322870a832f065c143431d8c721c2a187c2b925d50c1e43f890885ff046c21842fd8bb2250a17bc2f70cf23d4a17cc0971ea50bde33c85e30bfd0ba62c792e921490b96386857b03e50b8e75992e7214908be37a822e85bb091c088421b843625ca16bc6ef0e5e1c2a168c5d91cc907f61db81fc859f12dc0e142c78cde1a2416342cb8cde0b1e7758fe8856f16c4462890c855f1a24426429f8b1219dc8a5429b87520eec20842978c860dd4166829582361ffc91e428d8aea47b213ac6d9106909ae6fe856b1ba9098e6e9856b1bf509762e986831d2d04263d481091285) (ReplayFast.packedGroup 6 0x3c629a801e8187150c00782cc812b15c4863401f803e2a3406188690e9202540e38a9b06da2a6204aca9b018621a43a4801f151a025454a80f101160c5433f8689023a2a5a078c01f151a19b40618863153a1b5c2978a8f0ae21e640998a9d0186218494888690e92218c983801f151a22ac7098a91153210540784133953a030c430929110d21d244319307003e2a34455840d153203c633686831eda196474886a90d5606e42ee8265096a129c14740c3a7ae2a7200fc095152a2a7454c801f01162a6c33180c3038227fc54b840d12e9030e54c8095152a2a7400f808b1536198c2c080f1151e19dc36b88af1156071c9eb80c31186204c43184a5097612ac0dc8293100616642b285b50f320e341f5835308da2a24206873d004103c654e852d0116007c54c4095953a03c404a93d710c64c1c36f813314c63d9454c4133953a4f5c431882d23d62a62078c095151a2a749eb8863105a1b7c54c92051d9e04cc54740e38ce215c41cb816105dd025654e8023012a10dc78e409594962a749eb886301c62a3c04a909c81c72a7452586df012a3ec4296808a812b19ac54d4045857e069200fc0a315a63a7400f9307105a1b7c37b85a927ae01144368a7515ba174c05685ed05be10dc0cd8735155e044c04a8e4b0cf63a6c56680e314b902560368e5b081d0116051868304062b4c9eb8209052221a42c5858f0e92064c4ef81c7008a10dc0568ad915762b2437883df1db6139c7974045955222cc078401f8dae19a404a83310f3228ac9eb886910c21d24948806514ba4f5c43487490dae19a404a83310f32218494880650ada16a400882610dee011400f8add157a049c0df401f824e007a04ad24b1535011633480950dbe1b5c4168803101e072c54885630f320cd4544800107d247ac2978a8f1da214f44618a050b6a069c06f804506e1072e33486d706621e644618acc812b1b7c2c78a6d152219a41988f51157e0d14540833f0f5e02520e3cab500022a7c0e38789068629f20e3cab700022a7c10483bc837f0edc2978604837719dc23841b3822e0b8a0d7c5710399069e2b28976823f198c08f41a58cda3bf20cac195067e32ba0cac00119fd05e63ca8ea3086a2242075c5c901d5059608d87ff052a476411c920c80c70efc03187ff24d9022e0bc8c9b02ca33a40458ce1024b10dc01b408b99ce0594674808b175a065436f812505760f0c086867f023a338a045c1250cf2028c674863f0a9e39fc0458555015505e60b28ce902f2028c67041a191be14bc00841958cde339a0bccce702ca33a49eb88690e9240b43418ce482cb14dc092414f8c724782092c00119360494674878920a90496051812482973f843848fea824b00040a7814b0249053e6568a9300d2000464d8ce119d24f5c431886b02ca1dfc0bc838d072632ec3028113024e3a0c0a7417999d21b7c7678ce482cb338403c8011125e02a4673414b8002326c656831b02963cc454981f11d06401a0a5c31b195a338403c8395152601a47f7814186361bbc16f8181134621ba092d055193504363448f6682130cfc6a2404b81aa012a083d193231a0fb47d640f18dbe1be443092910e5a21a43a48863260e20b482880c3087a3db4409806504de485425e81fb0646164c14740e78002066a06ed06f04763d62069c5e10bfd033e5db833f1795031674488250fb500d634185890cf600d2033c19f0852039c03340c38cc62162054cf570cc619b43358da30cc619ac6e280a90e224f5c4318803101e030c331866b1bbe218c4018711018a044c27f838d0f26433c24785a5124e05e40ac40c593a2072443687d30cc619ac3898ced14420d1469b874f1d01030e26c8194815302a40618ad30cd6198c36f8b7f1192377a061c66b0cc63712054c66b0cc62b4c6e2871101864f5c431880309f21ae405440c38cd6030a054c6f910c6200c335871101520e3406184fe815319ac05480c3822e0f1a054c6f90af61c34331866b0cc21c4c5bf8985015238fc69b81cf050102a6331866b16fe21ac3f788630f161c4433087131bde0f540e884a5031e109c03f8474813f1b843fd860c8107160475a407981060f7403c8d168127024c79b4083810636ec6e1803b0159020e0518dc28077332401d8d171b86004419780a31d0a237a01dcdc3007636fc389835105e627744f08dc127ae204c341886310d20a44983874903720a4c354847f01c21314a0e834f064610f4041403b9b82370c01d866b0107028c6dd4079867e332201dc01111bd001e29b80a3000e01e4378811d028209a477d85df046e0ab41d2871b0186139c03c81410aaa3d7429b80a3000e1bc413485df046e047415683a51df61c6c06184eb0da602a40f6814b07be180c1f4810711b21a849ff8e1b0a66152c04f8515034a005c97a90dd0e3e0da40f782ef02ea044c01d82bb05d100ee04180c5007641dc91c923b142a48d2062cfe7049a06fa041d1b921ee44fc83191a72366020c8da40c38c36279a05fce230ea202d203cc0bf0a6e01e205fc0bf023602d205fc0a9059a152c95c8165062102d691e901f047e4762054c5370cf239fc8d185df128a01ee05187ff01a5001e03d807711d201dc03d8eed000e247a040c6db059501f66f4858f1bf101e605187fe80cf119c0d38ebe8097111452087dc806b174c04c9231094a)))) (q (q (ReplayFast.packedGroup 6 0xac32284a305be0c24026c37f010d00ae001802b009a220c182807a809b007418d82d710b6021407f8fba80571e24324400382720c6c05d8649017604e418d82df00021bcc015819b23fa08ac309804d05be000432583c9000604cc0818960805704bc00e81390176030c09082df1cb60134379831b000200ac1bf848301460cac02e8f270ece0572015c2df0d9600ac8fe40c3809a1bcc18d80010246231c8d0812b0146177c08183750185048e02686f305be048c282831700571bcc16f822b0c2615340154165804e061c05288a081770b7c05d86f309460dfc177804d0a160f0209dc67b12e102ee16f81f90272007416f80290dea128c18b823101760bbc18d86f50a7e0b7c02684170a5616f4241835d21a904e616f8ea08057029c36a401d827200c416f802b003a0e0c05383870d3904e637a82df0a3e144c18b813907ca429c09d413994460f9c05380c9027104ee16f851f22be18948fe41338cf2003c0c840f1863a1c7c7b740ef876a34a2068c2bb057e2efa038c66f03a6481c03840b7a346075432440b197121a0c5c340718f9a2602037c0f100e201ba03ac6db10cd01c621b83ad150d01be19f8ab080af1d2c1bd865d0e921ab2029c05700a6090a01bc07500de0344038803680eb01bc03a80a3144901d607780b1006d01ce3318798806f01bc01b86f90dbe01ba01bc863260e00dc09d8a28806f02dc0998863260e01d40398e9100de00dc512813b814601ba099c437016d03be037807500e6226c9eb40b7934a01d403980ef10c64c1c05b40efa7ae01ba068d3d71c923932038c33f12f501be038806f13560cfc4c5407180de1e240688789067e01c2068c959068a24a205bce91134102ce19f808a81630cfc4c140ab9fae37dc27683f480e325641a1892280df02ac29a807500e6290c0378a47016227d403888471d2102c60e280aa80df1c8c38d8661148602c447680ab00ea01bc03980b3145a259c48e8a4706723a4415d87aa816700043308a43016223b4055807500de393442488470f621f8405b891d0cf6276405983970a7227d205bc06f00e60ce413b407181561ccc03880750fd638ec3f18a06816302ac746831912a60d144c540ab87ba287c05880ab11da01d403983a713ea004452386db148606fc74887d90f0602dc5168025123a0cc44c540b784de00d448e40ab943e15bc055891d148602dc516807500e6217c199898a816f291c000807506de0dcc18c818b12a60bb452140b180ea01bc03989d9148e28cc3fa87c11d22290a055c0ab0cde291a055c3390ade01c403783a713ea1b6c38b8791031a045c46540a5814a0e9c05540a581561bdc05281270335029636f80a5016239f459c40b18dbe029419f8e7d164902ae0568437015642dc1308bc68157004433988de814b08540ba8023067219cc562856f086e4f5c431886d105a1f4c8288d3102664f9a04dc689016100e62978001003614c4016c06121b9006e29782df05de026c29882df0dea137c00d871b0cf6253c052802d25e600e432085e9003a0dfc29684cd0cf63b5c88883f705aa22fc05a40398002006c16f871b079209f2016c0a5003619ec04d8531007214b426680ab0c62386c7de8e23054e0b4c9d392bf00120c0401640ab813614c432540398136006c298867b014a19040938001023601b40b287ff01da00e41d940a585be006c38d894f01361bd426f851f062e0e14979862b0bd1006e28580a509463dc429685310dea137c00d83c513c5006e00d80aa814b14c47c7409b85be0bbc16f809b129e19e44b889068137029c007870d0cf2450a00dc01b035100b66fd8d9f1bfa35ac12e8df28033006417382ee804f03440524019803214bc37a84eb0276093c2998537086e1024003825100220fec2c5811305ce00b41c68317004e08c40bf809b016e03bc3898661038e0ac40c79148838f0d5c7ab409b803214bc29984eb005a04ec37a82e7049e102418b8007004e08c41fd817f0a6e10dc2c58113071a026c2d380b701de19847ab83670509063e7a9807f038e13fc40588030fa61e444108359031e16cc59941c78e26004403c8ac10b661f444118e951a4103be7b0801101de140416d807881df095c0778c9e816f004445088d7016e095c077ce03099d02de00888df0a02080204dc0190a5e14cc275802d02761bd4173824f0812101418b8101000e0944013843703e2168c2bd8ef30b5a117422d80ef1ea60b32013c02f019208b485382c2803300bc00c8123149d006600c84eb02760b9c01786f5004e152411781810f4e04e2013c027005e00b43ab92db086e0c6c08084eb02761bd473b90c91af6029c2c0867709d60b9c01780190dea1e9c1ae84a90b7a11cc46d83e7019202dc1b3917b013506fe133919f004a305a0dac3110e0602d20d7c2070e060a1204ec2710d7606ba04dc09b06ae02720d2c3bd057640020c3c187149229940e98a6e830f06d41bc8ae882c32e6401b8ba082670cd433987ad030e46f2078c0f11512007c3c4834314f103c607881f3003d03c654b8a9b01e2022c00f86890a6e14c40e38a8f00221b6c0998a8d0cda017c16781c906aa1824544413381e2022c00f81330a6e071c25b858f1522139c2c586890af6156454c840d05f904ce078808b003e04cc29b81c682671b9425b82af0e220ada08ec6d91079) (q (ReplayFast.packedGroup 6 0x8c03883730aaa18fc07a8db907e21ffc6f586db00e6198c168884f048e02bc3554071800e257c01181bb05d60034038814f074501c6003802300d6000400680bf00e20004006864917a101c6003800f0cf2020c0388b311a461e045524071868641845848781150101ae000806a804701c404480bf001a000401180e90126001c04a8c570686342204ac6db09620e4404a844f056201fc4a6408980e2001c00f809306e6008c29b8b73140636e46ca83f1213a1b6c37286890386213c7cd83150d5611fc07081b9056a0122011c6630cda3642003c01f0126008c0448c011bda14bc07a8db90db60b1c00383f0811314dc011407188ae35fc2ba8b5c80470004011808900e2122a044c001001a38dc0118001059a02fc04980d100e22efc10d8b311a120224258828d1e16172c72c4071801a00ae1a1942880470004166801f004634a469580d1000202fc55280690295008e000800d003e008c7a3800d0a6234f2011c6770002003400f86db1e8e3b341a18c7516122e54038808318dd007e00f809300463dac46f40238056007c01180d5016a070406582210a7207fa06ac37d009b14bc05a40238e22007c36f802327ae003443180db1cfa14bc083402b803e00ac3ef804d13b500ae015809311bd00ae00f80930e221b7c01590c50cde2f6a015c20d17fd007e06a801f005619ac66e833f01cd007e03680d50126237c01593d710c6007c33d810303fe3b1c083c09316de42746da41038a720032015c0a319ae00ac06ac0a301a903b61a28c70803f028c00f80d5804631c41a28cd6803f028c00f8cd700570cfc21b8d24803f006c07693d710c61bdc049801111be047433880d5067e022c00f8cc7022e00aa06ac33f163900ae9eb886d0fa621ac3f788630f1600341f486df067e074c0c4896b12ca331c1ac899722aa06c406a82b3005503b600680930342039e33584371a51036e29781e481973dac06582bb249604346f2409383ea039c1998c9901260f7466f409381ce0ccc0498cd703ea036c64c40e783ea024c5988b6d07ba2dcc06dc4370045024e0fa80a301b60ccc598809316e5036e64c809319bd034e198864e81972ff41018bfa819314bc00640c799fa1a0c67d408f81b6026433d84c9011e38d41b389268187003486e402b8b2200aa05fc001001a225205dc5d302f102d6000800d00c102ae12382d0813f163c045407b80f6021669080a300c734640318d0700f634849eb88690e92218c9838d1f0dbe021468e408780c601ec0368d20810b3b3c2e9811e80c701ec69093d710d2018c68f867b014634640798d1c80f71e24074406b801a03a2031c06b177a018c68d80e91a3e0b3415d831b001a18f4913406b977a3474690924b1a3d018e074806300d50076070847f0039018e0318d1f01d2019c035c7891a41019e34485d10cd6027c08682391c8d018e0518d1880bb0eac06940598dae1e62026d24b1a9900de01b806a809300dc2cc4043806e473a01fc037265500ae01b884a805300dc3f6401d806e1da2003c63b000d0036441831b001a192c441831b0006000405183b2801b007416f800d05de000c0008029005600fc05c8ed7046219ec1e5402b80520b7c00682ef003612e2014c003003a00343c4800105be396c2a78195005600a401f8219017219ec45f811b00c649b41ec8166807f22fc020402b80020074251800300561b3c36188bf008200fc05f402b801a0b7c7dc80010792128c34e401d89460b7c00682ef00020f2400e8fb909261a74379822b018e057200ec00d0f12007400d853e803b0004001800d0f120ecc03684a30de614b433d82df05de076c7a98049025603fc082801d06ae388c154917a803b3d4c1b394191c520c5a006c7890006000416681a50766028c8dd8195042a2ee419f8ba480070074001888306360034015804300b212a42e3804d00ba44f4324800101da170c2e485bb05be046c03d808500da4f5c7b8812110c6200c37a836521ea4bd440f806704fe03244818e23016a08c4087820b2172273a042c11b0c921ffc05a407b8cfa028c1ba829480bb0004076846708aa0d7494b906b00ba07b4711405d823600041938903279d0136000802b1106003402c84a901da16ec18d8003003a0174263906b00f602140268630810b188c711407b8de64614498862c80bb1bcc01588830086003402c84a90cc2000407685c902260c6c001801d05be01ec36a850309ae41cc4a580850c96028c33c819d00de0dd41959093026a05740a4805d100a2da40e78d20810b016401580430de60074441831b001a12a403d9185126a18b203dc00101da179c2f285df0cfa192c17d817f00ba0fe4141405991060c6c001801d07ee00043258f8f014619e41ba82cd01950136182849c8087220c18d80e6805700344418003003a240432985bb0b921a5432b87270912016436086cb027a236c29592f7014e0c141a3930f015617042198cd900850036441831b00060074000853f1ee2006c0f8800d020e066483584cc801b009c05181648007000c00e82df000200ac379800d0bbe220c18d8305009a28d41bf80a3025e3b142828a7b004a0cac02e819d02b9013636491df16a2029a006c02b05be0134379800d06fe021c097404d8a620502015c2df05de00ac32284a300060b7c03d830b009901ee16f88270006) (ReplayFast.packedGroup 6 0x330466182091929008e00493d710c64c1c43280190bd61b5c2618437002a008c0158775065e3444191843c80574f5c43186df10c24c1c00c8e9f067e3444194843c80470cfc6874015a7ae218c401882d0dee008c04e4009803200f400a8d89196e361c19f806d001201ea00ac01527ae21a43a48863086e01ec1978cd100c2333a00ac2df006200f47dc801900561bdc9eb8863260e20b443286d7002a09d43cc8007007608a403d8e09008224fc21d89d521760f24123810f02ba05f2020c33f199d00c60368019815a006405a803d006214bc16f867b05de28ec04c8f52803302b402c80b50a5e0b7c01e93d710c64c1c416867b0bd6006433285d3127e0e3432f82ef03b63d4c04b803301fe014c02d93fb0081016e16f82ef01fe19ec7a9843706ae21ec1528041814e0102029c2df05de03fc33d86650ba6197c29781db1ea610dc2f5840d13aa091c1ab887b06ce0a948538041a3fa22d200cc6f7007a02b49eb8863105a02d402c80410a5e19ec36b80530032050c758805d0e22019c84e805a80cf2c9419f8b3880bb3ac443288630bd61dd408e8b45067e33e200cc0b500a613242c0803d0a5e1bdc05693d710c620b402c804103b6017404b80330cf6006423692d72596236a029c6f7007a02d405693d710c620b402c8041007a02d429786f700a6392c21b873480a700449eb886b0fde014c431405d807a02d429786f7015a4f5c431882d00b201040ed867b1ea5014e0298eb10f3604746fc807d0b65014e003801127ae218c029874e80b702f4667404187d20b7c33d843304c217ac0ba858901322c147dc831900ba16a426492c51f920e34047870d1c9605a421280330516056402d83a128324fec107819f019a07741d886c50c8601042f8814515a5010615580dd238602443af87a3097e1204020405d863202640ac892705361c3406180a713d6454202cc13b0079014e0898803214a333c5b2816d1ba1006600c812b0539012e2ac8006807b049401e80a5008714cc05a403d80ce17ac36b80b5007a16a49eb88630a5e004406d403d816a00f42998bc0807b0cfc05a83e900ce17ac5da81f711ea2e8c15f86df27ae24f443888df10da1a3c34887d3144216bc06f804301161e8c7438059015a03449eb886d0fa621a43a487a110c61eb4416803d02ea019c05a82df07d2014c03d80e31776344415d83bb0d1e0854328804b1bb9014e029872901c608f2029c0b507d2017404682bd1c724a144c0848101be12fc15081ab0ffa014c014408d867e2e9a02ec82d00ce1b5c0718799044a087c94240598bd63d5a01ec0d5016a14e49eb8863105a016401e8ae923d62ce201ec05904be019c01e833f15cd00f69eb886d0fa621a43d088630f5a20b433982150ca21cdc9f382b900ba23e42f7837704e6090401e80d7011a175c14c875d044d036e7ab879881ab02940598bc080b3019c9eb88630bd63d5c02c882d0ae6035453591eb1585035603393d710c617ac7ab80590ae601ec43687d3039e0d7c1ac406781aa22dc03389c681ab013457f8545015a4f5c43182df01c603dc2c486df10061c541778fb90226048437e84f9000e135c3869191080d034629c80b481970cc49258cee81871c7438d8f532276067a060c8c11a76030421b8c8681830d1467840af89b215ac2164095812a05cc65e4095868a05cc62d40938dae198c9eb886310d221843a49291011232f44098065067e0ac4039860b064a0c8c6868b5306321d3c0a6904f229902269eb88630dae16a4044809300e603240084093886e234a044c5a90036004436b93d710c601cc0438437193d021e49382b11025020e00d8dc680e30004006832080070fa40014061a60e20b42e9811f127d01162bd8006805719ac1624007800e00ac02287c4800f000429b8006808b1e24003402b800e1e2401540238226066a003c0710146020c03880071a4a37841048dde800f008c0228071010601849eb8863000e02d471880890412021a022c023010601c403093d710d21d244318d271bd2364405a82df01c636d402285391bb1008e03886df0106008c9eb8863260e001c7b280948047024c03880830046204c04acd27067e336a049c0831a520cfc66e4089800e364c16f800d1c62038c6db404b809609e2043c08300e201ec0608d08801300d400440838106049403840838106028c038408380e2001c041873303d2377c08a8de08107335c6f080831bae01c436f80070df221a43a48ddf0326204c6c782b101da0534484408380e22fe46f0924b1bbd01c666f833f1a5610dc1a28c7680a312c405f401f872a02fa003c0070a6e0142003c01f00a2001c038852f01e9001e00f80071bc619ac6f64071803e01c40418c01057637b2041c093003e001c6f186d91bda1e0c0418d951bd61a0c05d40838cf603cc6f54071803e001c6f180931bda047442786ab0d0637aa028c01f00020144061405d842a0912028c001001a001c0288c7106863492028c531017e024c02e8051157e138c565405d8a62000405f805d1662021c3f48d2680bb02fc2988069001a0d0c5848b0718c6073c1ca897c804703440774007800e19e44af8023125a046418980fb13920174006812902de087428282eb085e03941d180a70e023b92011c071000200340118e3680e314dc011801f1bd9008e003801f0126))) (q (ReplayFast.packedGroup 6 0x1a0c125929f1cca19744fd86bd081a162c05a832c808f010c2b88058806f02fc01a80150d060cfc02180590db615c40c1403580c202fc016800f001a005402380db015a046c01280bd059a03647898037081a1d1a012c025006a000a023c015001a07040018035002a011c0674061817e00b4007800d013a0afc00a80c70d56213c98380610382000c859803500a5018600a80db1c5e10340538037000600d406c40378cee27fc0ad40198d060052007c0190146022405f808901be00040e080db014a003c17a843703b60dbc030811b015a08cc01b806e8113198c00a408789ea021a01cc101010d00de21b8089006e07441119173234a3f3c1ad812c804f00e4013852f0a620324000864b017a0b341d19226804f14c429780c907460bc4297853103fa14c41d381270a5e032429684cd01aa0c840f88027230102560d3855102ae0072026c5890032019c2c485830b0e013404a80b3067e01ec04780af013102ce04a804d0b06019c2c3858900b2022c02180af8db602ba04ac58300ce163c0598098809b160c072858900ce025402c80e7009902562c180e50b12019c197808f012a039e7ad801481cb0264197808a80b7016c04540dd8116238c02140d38aca266a05fc0dd009902d60a880b480d301a405f40d1896e02fa003c55b000d02d62ae8006810f157c003408589da001a038c4ef000d019e2be800680c7139c00340578ae2015a018c38901b5006e069852d01a6006c00180b500e20704068870d006215cc010800d010a0d0c036403181a6006c00180b500e20704068870d0042003401883430045006e00a80e5042a006c043857300cd006e00d85eb016a034c068870d05ea018c33d80150ac21c4434180e71f5613241dc884e80c700c42b9806281cf005400d8683016a034c068870d05ea174c38880bf01ce103432c8925260e0e544278fab0109039e0698e1301a1039600d85eb01a21c3405a80d30d064144836882d109e0f3c072857300620bd404340e580ce0bd4031401b803615cc044407181a614cc32480ad023601c492e40d3802214bc000800d01a60d0c02e856f0045038e03683450085030625780be81070c34037405b836601ba00ac05b002a0cfc041400380060302063c003018d02c600180b080df000c03740df800606fa06ec0030211009e0018026819f000c06740db80060fc206cc003052d035e001825681ab000c06c40d380063c92068c00301e903360018130802f000c00b40cb800604d2061c003028d01560018054817b000c1ba40b58006385a056c0030ffd02a60019126814b000c60b40a38006099a050c003135902760018ca48133000c69a409580063512049c0031b1502460018c60811f000c689408d80062df2044c0031711021e0018afc8107000c6a1407d8006310a036c00318d9019e0018bf480cb000c5e54061800637f202ec0031901016e0018cfa80b3000c662405380062eda026c00319f901260018c2e8087000c66940418006263201ec003130d00ee0018ba0806f000c648403180062cf2015c0031651008e0018b12803b000c5b4401b8006375200cc003233d0056001888e8013088c77740038146013400480190006335400e80030036237c00c8003001215cc00a401b8012006a00ec0031ead006e5f68dc52496371a00acb7f15ea492c5c040038032002436b93d710c6000c5bf8dff002a37142b980a90c1633b200ac01b0a5e0f4a001c04327ae21a43a480190012000c00e80310032000c00e93d710c6002437b8b81004613c400a8007086e1cd412a8e4b0985008e00180190012020c00ed3d710c24a44004801d000e394c2c786831702135456e401d8012028400483d327ae218494888690e92218c98386df0dae1cb47b688130cc63e14032803d0b16164c16084a500e614bc341866304c200742068e910cb20c8c102896d051d007633d857b073a26ec2ac809703b6132a001c019001237c44458b751cba4f5c43092911eda204c15a8009141206e443487491f0a007407e82c1006e1ff423f820905e60d3c2a38003097d006600c8009004633bc21b800902c5008e004802b19da00640118229005600ec40982b1124e022c01ec009012900ee9eb88690e9200240458ced0063064c049402b8032008c015843700120d14641402ba7ae21a43a482290012204c1588345124e00ac72e819318b500ae3a7814d06320d8c0db81968047002437b93d710d21d240118043005600c415d8c03181a064c1a28bdf01120582018c0091bfe303c1a2803080570d14004802b1bfe303c018cc8501a61ebc008402b8012204c21b8c82804701340048baf27ae21947ab80090dae008c0088ced01961dd2011c00919de1ccc0f48009022a33b200cc00900460c3c004802b1026006469b402b801200c2011c009004600ac018c0191a7100ae004802b00330cfc00c402b810e34da011c4c327ae218494888690e920024011854100320cfc69b89991a72343440981931f0a3db415a82c108fe0d24024402389864f5c43280090dae001c01584990eea00e4011402b800e02d426193d710ca002436b853913661dd4011c4c327ae218c00486d700320cbc69b8d391a1a018c34181ac803300246768cef0412327200ad3d710d61fbc431880f100605da004c009007200f2004c0ad003200240118437002a) (q (ReplayFast.packedGroup 6 0x34400081130026010c0b84007800e1624006801f099a0072003c02d057e001c0118fea800f003c00380090002000c08b8038800f0004089803f000d003e0028040800f00240b88137027d000e013801a80030094004800d0062000c000802700d2005c2518007001e400a001c027001a00140088009005a009400c803d006a00540688037003a07640014025805a0024014800d004a0aec019402d801200ae0c2802a804b01a4023401f803e00bc0288024805701140154003800a39fc2a782330005001e0278006803f0344060802c801f006400f80368007003c0014001829e0002023c14b000101160078ffe8087003c0754041801e0d8201fc00f283100f600781a28077003c0de4039801e0d0201bc00f184d00d60078c3c8017003c0054033801e149a018c6ed000100be0078d0a805b003c688402b801e3102014c00f059900960078d32803b003c004800b003a008e0068068804300043848006803b000400387092031006e000853700d5006600780e8802f01a47b94015803e21da009c0692031001e00083dd000d003e1ee8000800f001c004c7890001001e000800b0012001c034836f0c7e0b3487380f10591001e00480071e0e0dbc175895f02be003a003c2cd0a4e001c7f0400f800a068c2668ff3018205aa004c00d001e0004613800d004e03a400f800503023fdc7f78705077e004c34d80088027002c0d1834102f607c40e881171ebd003e034800a801b14dc0004009859a309c2938215235e001e15d82b90eb1001629a8000800707c480681b503d6004a000c027001a10dc00b80150d06000400b8007000a0d1401d806d06620202000c001005a022a000c017002a1a0c02186db000e00140078009109e1e6402a8017002a1a0c2d4800910ae1fbc00380430db6003c4278799260e1fcc00280530002016401a8f5b01f2019c031858b00961034734826d1d2100060028053002e001c00a826f00061a0c00488510ff2003400081c101b63b640154009800a014c00b82bb001e1aaa003c00d04520042002c00d086e001400680070712000c0048091002a01b400b800d070212cc114805c801300b4071800500120d1402c4009800e005c00480050032213c00b800f0d520d1401a4009801a0e2441f8002800f001400680db04521b9400480030036005c34480068037005c02e806d01360242004c017001a08a400880db0dca0014007806f0012001c02e80910966017c0e880370045002606d8689002d001e0378011000e00141308017001a0d44007834500b2022c1a5834d068a0c54259861d00be21440e1884d0d7a07440eb87b70b224254014833a800f001400b800d0db61ad47b08093071208a421b80db00f201b4344861c800b003433d80050db63d841c4843701b603340d7811b001201b2002c007081a00940ed8005008a006c00e8077004200bc0428086804300cc14e807100710076006802503b619ec8cd401b8cf60be2002c007081a003400280a705e9001600a8007081a003401281db0cf600044b88f53012e0014368824909c900160068437002e009433d82ef00de04ac08280ff003600140018235068a027c7ce4005801a00041c4836b0aaa036c36180050446031200dc02300920174780806c800f005c012801b001a003c01080150d06001c19987830f2a1f6400187790061001e00b8015001a007402280250002018c01e858b000e387c62380db05da00aa01ec0170d0600340078ec901b60e2400185d310821b9c015c43700910086012802b001a0d1421b8022803b009400d800d001e00f400e802b007e008400180150162174c3ca8325102100fe00b808d102e005201ec017004a006c006800f0082008400180150ba61a0c3ca90bb0666210c4239307008600f43fb87eb109e249482889430d5620440d3838f0732084c23f80e1056a054c0aa803e8083006c007804100f2010c2c78333254a0252020c0410666016a020c00f0f0a034c406815701b9009600b8025002900de34486e5109a0c542c5858f109e019c03187f300961034225880100fe0e3417b4035811612cc02c402d84520032010c0010042070405682fe802f003421b8016801b02fc00a8037005a00d404780a90db6003c341801b01ae02740398783068a213c03e800d0d561f6415880bd0cf61a2c001837301b60b741ab40378152005436d8683005a006c06b8073109e003c7d5403581520054016801b0db600d401b80d7005601cc3e682bf010500de04e8035802a003c01686db0036035c039884f068a0cfc03e800d006a092c03080ce806b0dec3ec86830db610f4088800301b60dcc03280bd00ad00b601a80bf005a003c026803701960cbc16f8fb90086016402082bf008e036c34486ab109e20b4983875b000604dc33c8259002a02dc05c82110221011e00683730006005406383cd240900de0268035006e0cfc0234037806e013401a80bf005a003c0548075067e016203ac37b0e921b6c03a4037806e033a026c07b006a023c007804d06f61d242b8803700ca1b6c05f802d00eb003400a80618d0602ec355800305620dcc33c82850156036a026c037013a00d4047806500f6028405f802d002a0034026810b000501363418397064627ba01bc03700f600d404785710db602fc026800f0186027403a837b0f321ef43ec8885002a) (ReplayFast.packedGroup 1 0x420004004800a8003000400181170012044c0158039000a00f4003803b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39109 : (runProg 6 (evenMask 217) (s39109,get4 s39109 0) p39109).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h52 h63 h64 h68 h76 h82 h84 h90 h93 h94 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39109 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,(R Z6860 u68 68),(R u1 Z4 1)⟩,⟨(R u1 Z827 1),(R Z4640 u120 120),Z7613,(R u1 Z827 1)⟩,⟨Z1850,Z5290,Z1850,Z1850⟩,⟨(R (R Z2612 u82 82) u122 122),(R Z5858 u117 117),(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩⟩,⟨⟨Z261,Z3880,(R (R Z6999 u28 28) u52 52),Z261⟩,⟨Z1118,(R Z4805 u76 76),Z1118,Z1118⟩,⟨(R u7 Z1987 7),Z5492,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2826,Z6168,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z418 65),Z4204,(R Z7217 u28 28),(R u65 Z418 65)⟩,⟨Z1369,Z4953,Z1369,Z1369⟩,⟨(R u108 Z2164 108),(R Z5594 u117 117),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3106,(R Z6488 u52 52),Z3106,Z3106⟩⟩,⟨⟨Z661,(R (R Z4410 u93 93) u120 120),(R Z7448 u28 28),Z661⟩,⟨(R u65 Z1695 65),(R Z5044 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2388 126),Z5710,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3439,(R Z6753 u68 68),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3759,Z6884,(R u65 Z25 65)⟩,⟨(R u20 Z924 20),Z4674,(R Z7685 u52 52),(R u20 Z924 20)⟩,⟨Z1897,(R Z5421 u93 93),Z1897,Z1897⟩,⟨Z2651,Z5950,Z2651,Z2651⟩⟩,⟨⟨Z297,(R Z3974 u76 76),(R Z7068 u82 82),Z297⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z4827 u76 76),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u71 Z2023 71),(R (R Z5517 u93 93) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6244,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4314 u93 93),Z7267,(R u90 Z472 90)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z4973 u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5615,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u126 Z3202 126),Z6632,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4455 u117 117),(R Z7496 u82 82),(R Z703 u94 94)⟩,⟨Z1739,Z5220,Z1739,Z1739⟩,⟨(R u107 Z2434 107),Z5738,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3512,(R Z6782 u68 68),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3803,Z6909,(R u1 Z41 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z4712 u117 117) u120 120),(R Z7742 u28 28),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1935,(R Z5440 u120 120),Z1935,Z1935⟩,⟨(R Z2713 u120 120),(R Z6009 u68 68),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4026 u76 76),Z7102,(R u71 Z328 71)⟩,⟨(R u20 Z1201 20),(R Z4862 u76 76),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2053,(R (R Z5538 u93 93) u117 117),Z2053,Z2053⟩,⟨(R u121 Z2954 121),Z6320,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z547,Z4346,(R Z7313 u82 82),Z547⟩,⟨(R u31 Z1558 31),Z4992,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨Z2295,(R (R Z5647 u117 117) u120 120),Z2295,Z2295⟩,⟨Z3325,(R Z6715 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z742 71),(R Z4502 u120 120),(R (R (R Z7529 u28 28) u52 52) u82 82),(R u71 Z742 71)⟩,⟨Z1760,Z5240,Z1760,Z1760⟩,⟨Z2489,(R Z5771 u120 120),Z2489,Z2489⟩,⟨Z3599,(R Z6806 u68 68),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3858,(R Z6947 u82 82),(R u20 Z155 20)⟩,⟨Z1076,(R Z4769 u76 76),(R Z7801 u52 52),Z1076⟩,⟨Z1962,Z5462,Z1962,Z1962⟩,⟨Z2772,Z6080,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z344 7),Z4100,Z7176,(R u7 Z344 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2115 121),(R Z5566 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3020 57),Z6408,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z623,(R Z4382 u93 93),(R Z7399 u82 82),Z623⟩,⟨Z1652,Z5015,Z1652,Z1652⟩,⟨Z2348,Z5681,Z2348,Z2348⟩,⟨Z3382,(R (R Z6734 u68 68) u82 82),Z3382,Z3382⟩⟩,⟨⟨Z787,Z4563,(R Z7578 u28 28),Z787⟩,⟨(R u107 Z1802 107),Z5263,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u121 Z2541 121),(R Z5825 u120 120),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3645,(R (R Z6829 u28 28) u68 68),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3713,(R Z6864 u68 68),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z4649,(R Z7625 u52 52),(R u65 Z851 65)⟩,⟨(R u108 Z1858 108),(R Z5295 u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2632,(R Z5866 u120 120),Z2632,Z2632⟩⟩,⟨⟨Z267,Z3884,(R Z7025 u52 52),Z267⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z4813 u76 76) u93 93),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u7 Z1995 7),(R Z5500 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 Z2830 63),Z6184,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u65 Z427 65),Z4216,(R Z7225 u52 52),(R u65 Z427 65)⟩,⟨Z1377,Z4958,Z1377,Z1377⟩,⟨(R u108 Z2175 108),Z5600,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u108 Z3117 108),Z6512,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z675,(R Z4414 u93 93),Z7463,Z675⟩,⟨(R u65 Z1704 65),(R Z5054 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2394 126),(R Z5714 u120 120),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3449,(R Z6759 u68 68),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3764,Z6888,(R u65 Z29 65)⟩,⟨Z954,(R Z4683 u120 120),(R Z7696 u28 28),Z954⟩,⟨Z1919,(R Z5426 u93 93),Z1919,Z1919⟩,⟨Z2658,(R Z5964 u68 68),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z306 7),(R Z3992 u76 76),Z7075,(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),(R Z4832 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2035,(R Z5522 u93 93),Z2035,Z2035⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z6256 u28 28),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z486 90),Z4319,Z7275,(R u90 Z486 90)⟩,⟨(R u31 Z1458 31),(R Z4977 u93 93),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R u107 Z2233 107),(R Z5629 u120 120),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u63 (R u31 Z3230 31) 63),Z6652,(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨(R u7 Z710 7),Z4462,(R (R Z7502 u28 28) u82 82),(R u7 Z710 7)⟩,⟨Z1744,(R Z5225 u93 93),Z1744,Z1744⟩,⟨Z2454,(R Z5744 u120 120),Z2454,Z2454⟩,⟨Z3524,(R Z6788 u68 68),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3809,(R Z6918 u82 82),(R u65 Z66 65)⟩,⟨Z1027,(R Z4734 u76 76),(R Z7747 u28 28),Z1027⟩,⟨Z1945,Z5446,Z1945,Z1945⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6028 u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4042 u76 76),(R Z7132 u28 28),(R u71 Z332 71)⟩,⟨Z1222,(R Z4877 u76 76),Z1222,Z1222⟩,⟨Z2067,(R Z5544 u93 93),Z2067,Z2067⟩,⟨(R u121 Z2958 121),Z6340,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4355 u117 117),Z7326,(R (R Z569 u28 28) u44 44)⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z4998 u117 117),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨Z2310,Z5655,Z2310,Z2310⟩,⟨Z3335,(R Z6719 u68 68),Z3335,Z3335⟩⟩,⟨⟨Z758,Z4524,(R (R Z7544 u52 52) u82 82),Z758⟩,⟨Z1764,(R Z5244 u120 120),Z1764,Z1764⟩,⟨(R u108 Z2498 108),Z5777,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3611,(R Z6813 u68 68),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3862,(R Z6961 u28 28),(R u20 Z161 20)⟩,⟨Z1080,(R Z4773 u76 76),(R Z7810 u52 52),Z1080⟩,⟨Z1968,(R Z5469 u117 117),Z1968,Z1968⟩,⟨(R u62 Z2781 62),Z6104,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4112 u120 120),(R Z7192 u28 28),(R u71 Z368 71)⟩,⟨(R u90 Z1317 90),Z4924,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5570 u93 93),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3033 57),Z6432,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z632,(R Z4392 u93 93),(R Z7413 u28 28),Z632⟩,⟨(R (R Z1656 u94 94) u95 95),Z5019,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R u62 Z2358 62),(R Z5689 u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3388,(R Z6740 u68 68),Z3388,Z3388⟩⟩,⟨⟨Z800,Z4570,Z7587,Z800⟩,⟨Z1818,Z5269,Z1818,Z1818⟩,⟨(R Z2556 u117 117),(R (R Z5832 u117 117) u120 120),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3656,(R Z6836 u68 68),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3738,(R Z6869 u68 68),(R u1 Z17 1)⟩,⟨(R Z859 u82 82),Z4655,(R Z7641 u52 52),(R Z859 u82 82)⟩,⟨Z1874,(R Z5303 u117 117),Z1874,Z1874⟩,⟨Z2642,Z5890,Z2642,Z2642⟩⟩,⟨⟨Z272,Z3915,Z7046,Z272⟩,⟨(R u7 Z1135 7),(R (R Z4818 u76 76) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),(R Z5506 u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u63 Z2834 63),Z6204,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z436,Z4233,Z7243,Z436⟩,⟨(R Z1390 u95 95),(R Z4963 u120 120),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5605 u120 120),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u62 Z3191 62),(R Z6528 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z679,Z4426,Z7471,Z679⟩,⟨Z1723,Z5211,Z1723,Z1723⟩,⟨(R u63 Z2409 63),(R Z5728 u117 117),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3458,(R Z6767 u68 68),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,Z6893,(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R Z4696 u117 117),Z7711,(R Z966 u84 84)⟩,⟨(R Z1923 u117 117),Z5431,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2662,(R Z5980 u68 68),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z3996 u76 76) u93 93),(R Z7082 u82 82),(R u71 Z319 71)⟩,⟨Z1182,(R Z4836 u76 76),Z1182,Z1182⟩,⟨Z2042,(R (R Z5528 u93 93) u117 117),Z2042,Z2042⟩,⟨(R (R Z2904 u52 52) u64 64),Z6276,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z499,Z4326,(R Z7290 u52 52),Z499⟩,⟨(R u62 Z1509 62),Z4983,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z5634 u117 117),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u126 Z3303 126),Z6680,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4472,(R Z7514 u82 82),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1752,(R Z5230 u93 93),Z1752,Z1752⟩,⟨(R (R Z2475 u44 44) u64 64),Z5761,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3534,(R (R Z6794 u68 68) u82 82),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z88,Z3828,Z6925,Z88⟩,⟨Z1044,(R Z4740 u76 76),(R (R Z7752 u28 28) u52 52),Z1044⟩,⟨Z1951,(R Z5451 u120 120),Z1951,Z1951⟩,⟨Z2726,Z6044,Z2726,Z2726⟩⟩,⟨⟨(R u7 Z336 7),Z4064,(R Z7150 u52 52),(R u7 Z336 7)⟩,⟨(R Z1232 u120 120),(R Z4884 u76 76),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2079 u120 120),(R (R Z5548 u93 93) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2962 121),(R Z6360 u82 82),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z599,Z4362,Z7346,Z599⟩,⟨Z1606,Z5005,Z1606,Z1606⟩,⟨(R Z2319 u61 61),(R Z5659 u117 117),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3353,(R Z6724 u68 68),Z3353,Z3353⟩⟩,⟨⟨Z771,Z4535,(R (R Z7550 u52 52) u82 82),Z771⟩,⟨(R Z1787 u43 43),Z5252,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2509 57),(R (R Z5783 u117 117) u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3618,(R Z6818 u68 68),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3868,(R Z6980 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R Z4778 u76 76),(R Z7825 u52 52),Z1088⟩,⟨Z1973,Z5482,Z1973,Z1973⟩,⟨(R u62 Z2789 62),Z6124,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z387,Z4195,Z7199,Z387⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z4929,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2136,(R Z5575 u93 93),Z2136,Z2136⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6448,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4400 u93 93),(R Z7421 u52 52),(R Z650 u93 93)⟩,⟨(R u1 Z1666 1),(R Z5033 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2365 62),Z5696,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3424,(R Z6745 u68 68),Z3424,Z3424⟩⟩,⟨⟨(R Z807 u76 76),(R Z4580 u120 120),(R Z7592 u28 28),(R Z807 u76 76)⟩,⟨Z1831,(R Z5273 u117 117),Z1831,Z1831⟩,⟨(R Z2586 u52 52),(R Z5840 u120 120),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3665,(R (R Z6841 u28 28) u68 68),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3754,(R (R Z6876 u52 52) u68 68),(R u65 Z21 65)⟩,⟨Z917,(R Z4660 u117 117),(R Z7647 u28 28),Z917⟩,⟨Z1888,(R Z5310 u120 120),Z1888,Z1888⟩,⟨Z2646,Z5926,Z2646,Z2646⟩⟩,⟨⟨Z293,Z3955,Z7053,Z293⟩,⟨(R u31 (R u7 Z1143 7) 31),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u71 Z2018 71),(R Z5513 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 Z2842 63),Z6224,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z455,(R Z4240 u117 117),(R Z7252 u28 28),Z455⟩,⟨(R u90 Z1421 90),(R Z4968 u93 93),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5611,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u126 Z3195 126),Z6604,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z691,Z4445,(R Z7486 u52 52),Z691⟩,⟨Z1732,Z5216,Z1732,Z1732⟩,⟨(R Z2423 u43 43),Z5733,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3472,(R (R Z6777 u52 52) u68 68),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3786,Z6898,(R u1 Z37 1)⟩,⟨(R u20 Z971 20),Z4702,(R Z7721 u52 52),(R u20 Z971 20)⟩,⟨Z1928,Z5436,Z1928,Z1928⟩,⟨Z2694,(R Z6000 u68 68),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z324 71),(R Z4006 u76 76),(R Z7092 u82 82),(R u71 Z324 71)⟩,⟨(R u20 Z1193 20),(R Z4852 u76 76),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2048,(R Z5534 u93 93),Z2048,Z2048⟩,⟨(R u57 Z2940 57),(R Z6296 u82 82),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z519 u43 43),Z4338,(R Z7297 u28 28),(R Z519 u43 43)⟩,⟨(R u62 Z1520 62),(R Z4987 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u108 Z2279 108),(R Z5640 u120 120),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3319,Z6708,Z3319,Z3319⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4490,(R Z7519 u82 82),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1756,Z5235,Z1756,Z1756⟩,⟨(R u108 Z2481 108),Z5766,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3589,(R (R Z6799 u68 68) u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3833,(R Z6936 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1072 u117 117),(R Z4746 u76 76),(R (R Z7761 u28 28) u52 52),(R Z1072 u117 117)⟩,⟨Z1955,Z5457,Z1955,Z1955⟩,⟨(R Z2740 u61 61),Z6057,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4080,Z7158,(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R Z4889 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2089 57),(R Z5561 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6384 u82 82),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z615,(R Z4371 u93 93),Z7372,Z615⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5009 u120 120),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2342,Z5666,Z2342,Z2342⟩,⟨Z3375,(R (R Z6729 u52 52) u68 68),Z3375,Z3375⟩⟩,⟨⟨Z777,Z4547,(R (R Z7566 u52 52) u82 82),Z777⟩,⟨(R Z1791 u43 43),Z5258,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2518 57),(R Z5819 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3633,(R Z6824 u68 68),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3876,(R Z6993 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1102,(R (R Z4799 u76 76) u93 93),(R Z7840 u52 52),Z1102⟩,⟨Z1977,Z5488,Z1977,Z1977⟩,⟨(R u126 Z2816 126),Z6144,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4200 u93 93),(R (R Z7205 u28 28) u82 82),(R u1 Z402 1)⟩,⟨(R u31 Z1358 31),(R Z4933 u117 117),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R Z2159 u44 44),(R (R (R Z5581 u93 93) u117 117) u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z6468,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z654,(R (R Z4406 u93 93) u117 117),Z7437,Z654⟩,⟨(R u1 Z1675 1),(R Z5038 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2380 126),(R (R Z5702 u117 117) u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3430,(R Z6749 u68 68),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z814 1),Z4630,Z7605,(R u1 Z814 1)⟩,⟨Z1845,Z5286,Z1845,Z1845⟩,⟨(R Z2607 u122 122),(R (R Z5847 u117 117) u120 120),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3675,(R (R Z6847 u28 28) u68 68),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,(R (R Z6861 u52 52) u68 68),(R u1 Z5 1)⟩,⟨(R u1 Z828 1),Z4641,Z7615,(R u1 Z828 1)⟩,⟨(R u108 Z1852 108),Z5292,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2613,(R Z5860 u120 120),Z2613,Z2613⟩⟩,⟨⟨Z262,Z3881,Z7011,Z262⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z4809 u76 76) u117 117),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u7 Z1990 7),(R Z5495 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2827 63),Z6172,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4206,Z7219,(R u65 Z421 65)⟩,⟨Z1370,Z4954,Z1370,Z1370⟩,⟨(R u108 Z2166 108),(R Z5595 u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3107 108),Z6492,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z663,(R (R Z4411 u93 93) u120 120),(R (R Z7451 u28 28) u52 52),Z663⟩,⟨(R u65 Z1698 65),(R Z5047 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2390 126),Z5711,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3443,(R (R Z6754 u28 28) u68 68),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3760,Z6885,(R u65 Z26 65)⟩,⟨(R u20 Z926 20),Z4675,(R Z7689 u28 28),(R u20 Z926 20)⟩,⟨Z1898,(R Z5423 u93 93),Z1898,Z1898⟩,⟨Z2652,(R Z5956 u68 68),Z2652,Z2652⟩⟩,⟨⟨Z298,(R Z3981 u76 76),Z7069,Z298⟩,⟨(R u71 Z1158 71),(R Z4828 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2024,(R (R Z5518 u93 93) u120 120),Z2024,Z2024⟩,⟨(R (R Z2876 u120 120) u127 127),Z6245,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4315 u93 93),Z7269,(R u90 Z476 90)⟩,⟨(R u31 Z1449 31),(R Z4974 u93 93),(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R u107 Z2226 107),Z5625,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3207 126),Z6636,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4458 u120 120),(R (R Z7499 u52 52) u82 82),(R Z704 u94 94)⟩,⟨Z1740,(R Z5222 u93 93),Z1740,Z1740⟩,⟨(R u107 Z2438 107),(R Z5739 u117 117),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3519,(R (R Z6783 u28 28) u68 68),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3805,Z6911,(R u1 Z42 1)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R Z4715 u117 117),(R Z7743 u28 28),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z1936,Z5441,Z1936,Z1936⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6012 u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4030 u76 76),Z7104,(R u71 Z329 71)⟩,⟨Z1202,(R (R Z4864 u76 76) u117 117),Z1202,Z1202⟩,⟨Z2054,(R (R Z5539 u93 93) u120 120),Z2054,Z2054⟩,⟨(R u121 Z2955 121),Z6324,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z548,Z4348,Z7320,Z548⟩,⟨(R u63 (R u31 Z1560 31) 63),Z4994,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2297,(R Z5648 u117 117),Z2297,Z2297⟩,⟨Z3326,(R Z6716 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z746 71),Z4506,(R (R Z7530 u28 28) u82 82),(R u71 Z746 71)⟩,⟨Z1761,Z5241,Z1761,Z1761⟩,⟨(R u108 Z2491 108),Z5772,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3603,(R (R Z6808 u28 28) u68 68),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3859,(R Z6948 u82 82),(R u20 Z158 20)⟩,⟨Z1077,(R (R Z4770 u76 76) u93 93),Z7803,Z1077⟩,⟨Z1963,Z5465,Z1963,Z1963⟩,⟨(R u62 Z2774 62),Z6084,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4103,Z7180,(R u71 Z362 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z4899 u76 76) u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2117 121),(R Z5567 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),Z6420,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z624,(R Z4384 u93 93),(R Z7404 u82 82),Z624⟩,⟨(R (R Z1653 u94 94) u95 95),Z5016,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u62 Z2351 62),(R Z5683 u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3384,(R Z6735 u68 68),Z3384,Z3384⟩⟩,⟨⟨Z788,Z4564,Z7581,Z788⟩,⟨(R u107 Z1805 107),(R Z5264 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2542 121),Z5826,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3647,(R Z6831 u68 68),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3715,(R Z6866 u68 68),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),Z4650,(R Z7630 u52 52),(R u65 Z853 65)⟩,⟨(R u108 Z1861 108),Z5296,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2634 u52 52),(R (R Z5869 u117 117) u120 120),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z268,Z3885,(R Z7029 u52 52),Z268⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R Z4814 u76 76) u93 93),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u7 Z1996 7),Z5501,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2831,Z6188,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z428 65),Z4224,Z7232,(R u65 Z428 65)⟩,⟨Z1387,Z4959,Z1387,Z1387⟩,⟨(R u108 Z2177 108),Z5601,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3119 u122 122),Z6513,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z676,(R Z4415 u93 93),Z7465,Z676⟩,⟨Z1706,(R Z5208 u93 93),Z1706,Z1706⟩,⟨Z2401,Z5715,Z2401,Z2401⟩,⟨Z3452,(R Z6761 u68 68),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3775,Z6889,(R u65 Z30 65)⟩,⟨Z958,(R Z4684 u120 120),Z7705,Z958⟩,⟨(R Z1920 u117 117),(R (R Z5427 u93 93) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2659,(R Z5968 u68 68),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z3993 u76 76) u93 93),Z7076,(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R Z4833 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2036,(R Z5524 u93 93),Z2036,Z2036⟩,⟨(R (R Z2900 u52 52) u64 64),Z6264,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),Z4320,(R Z7276 u52 52),(R Z488 u76 76)⟩,⟨(R u31 Z1461 31),Z4979,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u107 Z2241 107),Z5630,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u63 (R u31 Z3231 31) 63),Z6656,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4463,(R Z7507 u82 82),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1746,(R Z5227 u93 93),Z1746,Z1746⟩,⟨Z2456,(R (R Z5747 u117 117) u120 120),Z2456,Z2456⟩,⟨Z3527,(R Z6790 u68 68),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,Z6919,(R u65 Z68 65)⟩,⟨Z1032,(R (R Z4737 u76 76) u93 93),(R Z7748 u28 28),Z1032⟩,⟨Z1948,Z5447,Z1948,Z1948⟩,⟨(R (R Z2718 u84 84) u120 120),Z6032,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4043 u76 76),(R Z7136 u28 28),(R u71 Z333 71)⟩,⟨(R Z1229 u84 84),(R (R Z4879 u76 76) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2071,(R Z5545 u93 93),Z2071,Z2071⟩,⟨(R u121 Z2959 121),Z6348,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4356 u117 117),Z7332,(R (R Z570 u28 28) u44 44)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z5000,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨Z2313,Z5656,Z2313,Z2313⟩,⟨Z3337,(R Z6720 u68 68),Z3337,Z3337⟩⟩,⟨⟨Z764,Z4526,(R Z7546 u82 82),Z764⟩,⟨Z1765,Z5245,Z1765,Z1765⟩,⟨(R u108 Z2499 108),(R Z5779 u117 117),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3613,(R Z6815 u68 68),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z163,Z3863,Z6965,Z163⟩,⟨Z1082,(R Z4774 u76 76),(R Z7815 u52 52),Z1082⟩,⟨Z1969,(R Z5470 u120 120),Z1969,Z1969⟩,⟨(R u62 Z2783 62),Z6108,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z369 71),Z4114,Z7194,(R u71 Z369 71)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z4925,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5572 u93 93),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3046 121),Z6440,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4396 u93 93),Z7415,(R Z646 u93 93)⟩,⟨(R Z1658 u94 94),Z5029,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u62 Z2360 62),Z5691,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3390,(R Z6741 u68 68),Z3390,Z3390⟩⟩,⟨⟨Z804,Z4571,(R Z7589 u28 28),Z804⟩,⟨Z1819,Z5270,Z1819,Z1819⟩,⟨Z2560,(R Z5833 u117 117),Z2560,Z2560⟩,⟨Z3658,(R (R Z6837 u52 52) u68 68),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R Z6871 u68 68),(R u1 Z18 1)⟩,⟨(R u20 Z868 20),(R Z4657 u117 117),(R Z7644 u28 28),(R u20 Z868 20)⟩,⟨Z1876,(R Z5304 u120 120),Z1876,Z1876⟩,⟨Z2643,(R Z5898 u82 82),Z2643,Z2643⟩⟩,⟨⟨Z288,(R Z3919 u93 93),Z7048,Z288⟩,⟨(R u31 (R u7 Z1137 7) 31),(R (R Z4819 u76 76) u93 93),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u71 Z2012 71),(R Z5509 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 Z2836 63),Z6208,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z440,Z4235,Z7247,Z440⟩,⟨Z1391,Z4964,Z1391,Z1391⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5606,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u62 Z3192 62),Z6532,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z680,Z4432,(R Z7472 u52 52),Z680⟩,⟨Z1724,Z5212,Z1724,Z1724⟩,⟨(R u63 Z2411 63),(R Z5729 u120 120),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3469,(R Z6768 u68 68),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3782,Z6894,(R u65 Z34 65)⟩,⟨(R Z967 u84 84),(R Z4698 u120 120),Z7713,(R Z967 u84 84)⟩,⟨Z1924,Z5432,Z1924,Z1924⟩,⟨Z2663,(R Z5984 u68 68),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z320 71),(R Z3997 u76 76),(R Z7084 u82 82),(R u71 Z320 71)⟩,⟨(R u20 Z1187 20),(R Z4839 u76 76),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2044,(R (R Z5529 u93 93) u120 120),Z2044,Z2044⟩,⟨(R u57 Z2933 57),Z6284,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z514,Z4328,(R Z7293 u82 82),Z514⟩,⟨(R u62 Z1510 62),Z4984,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z5635 u120 120),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 Z3306 126),(R Z6684 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4474,(R Z7515 u82 82),(R u7 Z720 7)⟩,⟨Z1753,(R (R Z5231 u93 93) u117 117),Z1753,Z1753⟩,⟨(R (R Z2477 u44 44) u64 64),Z5762,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3550,(R (R Z6795 u68 68) u82 82),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3829,(R Z6932 u82 82),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R Z4741 u76 76),(R Z7754 u28 28),Z1046⟩,⟨Z1952,Z5452,Z1952,Z1952⟩,⟨Z2729,(R Z6048 u82 82),Z2729,Z2729⟩⟩,⟨⟨(R u7 Z337 7),(R Z4066 u93 93),Z7153,(R u7 Z337 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z4885 u76 76) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2081 u120 120),(R Z5549 u93 93),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2963 121),(R (R Z6364 u28 28) u82 82),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z603,Z4363,(R Z7355 u28 28),Z603⟩,⟨(R u31 Z1608 31),Z5006,(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨(R Z2320 u61 61),Z5661,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3355,(R Z6725 u68 68),Z3355,Z3355⟩⟩,⟨⟨Z774,(R Z4540 u117 117),(R Z7558 u82 82),Z774⟩,⟨Z1788,(R Z5254 u117 117),Z1788,Z1788⟩,⟨(R u57 Z2512 57),(R Z5784 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3619,(R (R Z6819 u28 28) u68 68),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3873,(R Z6982 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1098,(R (R Z4780 u76 76) u117 117),(R Z7830 u52 52),Z1098⟩,⟨Z1974,(R Z5484 u117 117),Z1974,Z1974⟩,⟨(R u62 Z2790 62),Z6128,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4196,(R Z7200 u52 52),(R u1 Z389 1)⟩,⟨Z1341,Z4930,Z1341,Z1341⟩,⟨Z2141,(R (R Z5577 u93 93) u117 117),Z2141,Z2141⟩,⟨(R u121 Z3059 121),Z6452,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4402 u93 93),Z7422,(R Z651 u93 93)⟩,⟨(R u1 Z1668 1),Z5034,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u62 Z2367 62),(R Z5698 u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3425,(R (R Z6746 u52 52) u68 68),Z3425,Z3425⟩⟩,⟨⟨(R Z809 u76 76),Z4582,(R Z7594 u28 28),(R Z809 u76 76)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5274 u120 120),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2587,Z5841,Z2587,Z2587⟩,⟨Z3670,(R (R Z6843 u28 28) u68 68),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R Z6877 u68 68),(R u65 Z22 65)⟩,⟨(R u20 Z919 20),(R Z4662 u120 120),(R (R Z7650 u28 28) u52 52),(R u20 Z919 20)⟩,⟨Z1893,(R Z5418 u93 93),Z1893,Z1893⟩,⟨Z2647,Z5930,Z2647,Z2647⟩⟩,⟨⟨Z294,(R Z3959 u117 117),(R Z7054 u82 82),Z294⟩,⟨(R u7 Z1145 7),(R (R (R Z4823 u76 76) u93 93) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),(R Z5514 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6232,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4244 u120 120),(R (R Z7255 u28 28) u52 52),(R Z461 u26 26)⟩,⟨(R u90 Z1424 90),(R Z4969 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5612,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 Z3197 126),Z6612,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z699 u94 94),Z4450,(R Z7489 u82 82),(R Z699 u94 94)⟩,⟨Z1734,Z5217,Z1734,Z1734⟩,⟨(R u107 Z2428 107),(R Z5734 u117 117),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3501,(R (R Z6779 u68 68) u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3787,(R Z6899 u52 52),(R u1 Z38 1)⟩,⟨(R u20 Z973 20),Z4703,(R Z7725 u52 52),(R u20 Z973 20)⟩,⟨Z1929,Z5437,Z1929,Z1929⟩,⟨Z2695,(R Z6004 u68 68),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z325 71),(R Z4010 u76 76),Z7096,(R u71 Z325 71)⟩,⟨(R u20 Z1195 20),(R Z4853 u76 76),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2049,(R Z5535 u93 93),Z2049,Z2049⟩,⟨(R u57 Z2945 57),Z6300,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u107 Z535 107),Z4340,Z7300,(R u107 Z535 107)⟩,⟨(R Z1521 u26 26),(R Z4988 u120 120),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u108 Z2280 108),Z5641,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3321,(R Z6712 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z733 71),Z4494,(R (R Z7520 u52 52) u82 82),(R u71 Z733 71)⟩,⟨Z1757,Z5236,Z1757,Z1757⟩,⟨(R u108 Z2485 108),Z5768,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3591,(R (R Z6801 u68 68) u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3835,Z6939,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z4747 u76 76) u117 117),(R Z7762 u28 28),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1956,Z5458,Z1956,Z1956⟩,⟨(R Z2741 u61 61),Z6060,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z341 7),Z4082,(R Z7165 u52 52),(R u7 Z341 7)⟩,⟨(R u57 Z1253 57),(R (R Z4890 u76 76) u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2091 57),(R (R Z5562 u93 93) u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6392 u82 82),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z618,(R Z4377 u93 93),(R Z7375 u52 52),Z618⟩,⟨Z1649,Z5010,Z1649,Z1649⟩,⟨Z2344,Z5667,Z2344,Z2344⟩,⟨Z3376,(R Z6731 u68 68),Z3376,Z3376⟩⟩,⟨⟨Z779,Z4558,Z7567,Z779⟩,⟨(R u107 Z1793 107),Z5260,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u57 Z2524 57),(R Z5820 u120 120),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3635,(R Z6826 u68 68),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3877,(R Z6994 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R Z4800 u76 76),(R Z7846 u52 52),Z1105⟩,⟨(R u7 Z1981 7),Z5489,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2818 126),Z6148,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4201,(R Z7207 u82 82),(R u1 Z404 1)⟩,⟨(R u31 Z1359 31),(R Z4934 u120 120),(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨(R Z2160 u44 44),(R (R Z5582 u93 93) u117 117),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6472,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z655,(R (R Z4407 u93 93) u117 117),Z7439,Z655⟩,⟨(R u65 Z1689 65),(R Z5039 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2382 126),(R Z5703 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3433,(R (R Z6750 u68 68) u82 82),Z3433,Z3433⟩⟩,⟨⟨(R u1 Z817 1),Z4631,Z7607,(R u1 Z817 1)⟩,⟨(R u108 Z1846 108),Z5287,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2608 u82 82) u122 122),(R Z5848 u117 117),(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,⟨Z3677,(R Z6856 u68 68),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3710,(R Z6862 u68 68),(R u1 Z7 1)⟩,⟨(R u1 Z830 1),Z4642,(R Z7616 u52 52),(R u1 Z830 1)⟩,⟨(R u108 Z1855 108),Z5293,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2629,(R (R Z5863 u117 117) u120 120),Z2629,Z2629⟩⟩,⟨⟨Z264,Z3882,(R Z7014 u52 52),Z264⟩,⟨(R (R Z1124 u82 82) u94 94),(R (R Z4810 u76 76) u120 120),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u7 Z1992 7),(R Z5496 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2828,Z6176,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z422 65),Z4210,Z7222,(R u65 Z422 65)⟩,⟨Z1375,Z4955,Z1375,Z1375⟩,⟨Z2171,Z5596,Z2171,Z2171⟩,⟨(R u108 Z3114 108),Z6504,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z665,(R (R Z4412 u93 93) u120 120),Z7461,Z665⟩,⟨(R u65 Z1700 65),(R (R Z5051 u117 117) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2391 126),Z5712,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3445,(R Z6756 u68 68),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3762,Z6886,(R u65 Z27 65)⟩,⟨Z930,(R Z4679 u117 117),(R Z7690 u28 28),Z930⟩,⟨Z1899,(R Z5424 u93 93),Z1899,Z1899⟩,⟨Z2655,(R Z5957 u68 68),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z304 7),(R Z3984 u76 76),Z7070,(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R Z4830 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,(R Z5519 u93 93),Z2030,Z2030⟩,⟨(R (R Z2877 u117 117) u127 127),Z6248,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4316 u93 93),(R Z7270 u52 52),(R u90 Z483 90)⟩,⟨(R u31 Z1450 31),(R (R Z4975 u93 93) u117 117),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R u107 Z2230 107),Z5626,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6644,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z705,(R Z4459 u120 120),(R Z7500 u82 82),Z705⟩,⟨Z1741,(R Z5223 u93 93),Z1741,Z1741⟩,⟨(R u107 Z2440 107),(R Z5740 u120 120),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3521,(R Z6785 u68 68),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3806,Z6912,(R u1 Z44 1)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z4722 u120 120),(R Z7745 u28 28),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1937,Z5443,Z1937,Z1937⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6020 u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4031 u76 76),Z7123,(R u71 Z330 71)⟩,⟨Z1206,(R (R Z4865 u76 76) u120 120),Z1206,Z1206⟩,⟨Z2055,(R Z5540 u93 93),Z2055,Z2055⟩,⟨(R u121 Z2956 121),Z6328,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z551,Z4350,Z7324,Z551⟩,⟨(R u63 (R u31 Z1566 31) 63),Z4995,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2304,(R Z5650 u120 120),Z2304,Z2304⟩,⟨Z3327,(R (R Z6717 u68 68) u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z749 71),Z4514,(R Z7539 u82 82),(R u71 Z749 71)⟩,⟨Z1762,Z5242,Z1762,Z1762⟩,⟨(R u108 Z2493 108),(R Z5775 u117 117),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3609,(R Z6810 u68 68),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z159,Z3860,(R Z6954 u82 82),Z159⟩,⟨Z1078,(R Z4771 u76 76),(R Z7806 u52 52),Z1078⟩,⟨Z1965,Z5466,Z1965,Z1965⟩,⟨(R u62 Z2777 62),Z6092,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4108 u117 117),Z7183,(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),Z4922,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2119 121),(R (R Z5568 u93 93) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6424,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z625,(R Z4389 u93 93),(R Z7406 u82 82),Z625⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5017 u117 117),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R u62 Z2354 62),Z5685,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3385,(R Z6737 u68 68),Z3385,Z3385⟩⟩,⟨⟨Z794,Z4566,Z7583,Z794⟩,⟨(R u107 Z1808 107),(R Z5265 u120 120),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 Z2547 121),(R Z5828 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3649,(R Z6832 u68 68),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R (R Z6867 u52 52) u68 68),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z4652,(R Z7632 u52 52),(R u65 Z854 65)⟩,⟨Z1871,(R Z5299 u117 117),Z1871,Z1871⟩,⟨(R Z2635 u52 52),(R Z5874 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z269,(R Z3895 u76 76),Z7037,Z269⟩,⟨Z1129,(R (R Z4815 u76 76) u93 93),Z1129,Z1129⟩,⟨(R u7 Z1997 7),(R (R Z5503 u117 117) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2832,Z6192,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z430 65),Z4226,Z7240,(R u65 Z430 65)⟩,⟨(R Z1388 u95 95),Z4960,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2180,Z5602,Z2180,Z2180⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6516,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z677,(R Z4416 u93 93),(R Z7466 u52 52),Z677⟩,⟨Z1712,Z5209,Z1712,Z1712⟩,⟨Z2403,Z5725,Z2403,Z2403⟩,⟨Z3454,(R (R Z6762 u52 52) u68 68),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,Z6890,(R u65 Z31 65)⟩,⟨Z961,Z4687,Z7707,Z961⟩,⟨(R Z1921 u117 117),(R (R Z5428 u93 93) u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2660,(R Z5972 u68 68),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z3994 u76 76) u93 93),Z7079,(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R (R Z4834 u76 76) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2038,(R Z5525 u93 93),Z2038,Z2038⟩,⟨(R Z2902 u64 64),Z6268,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z493,Z4322,Z7278,Z493⟩,⟨(R Z1472 u61 61),Z4980,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5632,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6664,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4464,(R (R Z7510 u52 52) u82 82),(R u7 Z714 7)⟩,⟨Z1749,(R Z5228 u93 93),Z1749,Z1749⟩,⟨Z2463,(R Z5748 u117 117),Z2463,Z2463⟩,⟨Z3528,(R (R Z6791 u52 52) u68 68),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,Z6920,(R u65 Z70 65)⟩,⟨Z1038,(R Z4738 u76 76),(R Z7749 u28 28),Z1038⟩,⟨Z1949,Z5448,Z1949,Z1949⟩,⟨Z2723,Z6036,Z2723,Z2723⟩⟩,⟨⟨Z334,Z4056,Z7145,Z334⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z4880 u76 76) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2077 u120 120),(R Z5546 u93 93),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2960 121),(R Z6352 u82 82),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4358 u120 120),(R Z7333 u28 28),(R (R Z571 u28 28) u44 44)⟩,⟨(R u63 (R u31 Z1572 31) 63),Z5002,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨(R Z2316 u61 61),Z5657,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3351,(R (R Z6721 u28 28) u68 68),Z3351,Z3351⟩⟩,⟨⟨Z765,Z4528,(R Z7547 u82 82),Z765⟩,⟨Z1768,Z5248,Z1768,Z1768⟩,⟨Z2504,(R Z5780 u120 120),Z2504,Z2504⟩,⟨Z3615,(R (R Z6816 u52 52) u68 68),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z194,Z3864,Z6966,Z194⟩,⟨Z1084,(R Z4776 u76 76),(R Z7817 u52 52),Z1084⟩,⟨Z1971,Z5471,Z1971,Z1971⟩,⟨(R u62 Z2786 62),Z6112,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4115,Z7195,(R u71 Z370 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z4926,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u121 Z2126 121),(R (R Z5573 u93 93) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6444 u52 52),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z647,(R Z4397 u93 93),Z7416,Z647⟩,⟨Z1659,Z5030,Z1659,Z1659⟩,⟨(R u62 Z2362 62),(R Z5694 u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3413,(R Z6742 u68 68),Z3413,Z3413⟩⟩,⟨⟨(R Z805 u76 76),(R Z4574 u117 117),(R Z7590 u28 28),(R Z805 u76 76)⟩,⟨Z1822,Z5271,Z1822,Z1822⟩,⟨(R Z2581 u52 52),(R Z5835 u120 120),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3661,(R Z6838 u68 68),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3750,(R (R Z6872 u52 52) u68 68),(R u65 Z19 65)⟩,⟨(R u20 Z877 20),(R Z4658 u117 117),(R Z7645 u28 28),(R u20 Z877 20)⟩,⟨Z1879,(R (R Z5307 u117 117) u120 120),Z1879,Z1879⟩,⟨Z2644,Z5902,Z2644,Z2644⟩⟩,⟨⟨Z290,Z3927,Z7050,Z290⟩,⟨(R u7 Z1139 7),(R (R Z4820 u76 76) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),(R Z5510 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2837,Z6212,Z2837,Z2837⟩⟩,⟨⟨Z444,(R Z4237 u117 117),(R Z7249 u28 28),Z444⟩,⟨(R Z1392 u95 95),(R Z4966 u93 93),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5609,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u62 Z3193 62),(R Z6560 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z683,Z4438,(R Z7477 u52 52),Z683⟩,⟨Z1726,Z5214,Z1726,Z1726⟩,⟨(R u63 Z2415 63),Z5730,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3470,(R (R Z6769 u28 28) u68 68),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z35,Z3783,Z6895,Z35⟩,⟨(R Z968 u84 84),(R Z4699 u120 120),(R Z7716 u52 52),(R Z968 u84 84)⟩,⟨Z1925,Z5433,Z1925,Z1925⟩,⟨Z2664,(R Z5988 u68 68),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z321 71),(R Z3998 u76 76),(R Z7088 u82 82),(R u71 Z321 71)⟩,⟨(R u20 Z1189 20),(R (R Z4845 u76 76) u117 117),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2046,(R Z5530 u93 93),Z2046,Z2046⟩,⟨(R u57 Z2935 57),(R Z6288 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z515 u43 43),Z4330,Z7294,(R Z515 u43 43)⟩,⟨(R u62 Z1515 62),Z4985,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5636,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6688,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4482,(R Z7516 u82 82),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1754,(R (R Z5232 u93 93) u120 120),Z1754,Z1754⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5764 u117 117),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3572,(R (R (R Z6796 u28 28) u68 68) u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,Z6933,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,(R Z4743 u76 76),(R (R Z7757 u28 28) u52 52),Z1047⟩,⟨Z1953,Z5454,Z1953,Z1953⟩,⟨Z2735,Z6052,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z338 7),(R Z4068 u93 93),Z7155,(R u7 Z338 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z4886 u76 76) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2082 u120 120),(R Z5559 u93 93),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6376 u82 82),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z606,Z4364,(R Z7357 u28 28),Z606⟩,⟨(R u31 Z1609 31),Z5007,(R u31 Z1609 31),(R u31 Z1609 31)⟩,⟨Z2336,Z5664,Z2336,Z2336⟩,⟨Z3372,(R Z6726 u68 68),Z3372,Z3372⟩⟩,⟨⟨Z775,(R Z4542 u120 120),(R (R Z7559 u52 52) u82 82),Z775⟩,⟨(R Z1789 u43 43),(R Z5255 u120 120),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u57 Z2515 57),(R Z5786 u120 120),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3620,(R Z6821 u68 68),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3874,Z6984,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1100,(R (R Z4781 u76 76) u120 120),(R Z7832 u52 52),Z1100⟩,⟨Z1975,(R Z5485 u120 120),Z1975,Z1975⟩,⟨(R u62 Z2792 62),(R Z6132 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4197 u93 93),(R Z7203 u82 82),(R u1 Z392 1)⟩,⟨(R u31 Z1352 31),Z4931,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨Z2145,(R (R Z5578 u93 93) u120 120),Z2145,Z2145⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6456 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z652,(R Z4403 u93 93),Z7423,Z652⟩,⟨(R u1 Z1672 1),Z5036,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2368 62),(R Z5699 u120 120),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3427,(R Z6747 u68 68),Z3427,Z3427⟩⟩,⟨⟨(R Z810 u76 76),Z4583,(R (R Z7595 u28 28) u52 52),(R Z810 u76 76)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5275,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2589,(R Z5843 u117 117),Z2589,Z2589⟩,⟨Z3671,(R (R Z6845 u28 28) u68 68),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3757,(R (R Z6881 u52 52) u68 68),(R u65 Z23 65)⟩,⟨(R u20 Z921 20),Z4666,(R Z7665 u52 52),(R u20 Z921 20)⟩,⟨Z1894,(R Z5419 u93 93),Z1894,Z1894⟩,⟨Z2648,Z5934,Z2648,Z2648⟩⟩,⟨⟨Z295,(R Z3963 u120 120),Z7055,Z295⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R Z4824 u76 76) u93 93),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u71 Z2021 71),(R Z5515 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6236,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z462,Z4247,Z7265,Z462⟩,⟨Z1427,(R Z4971 u93 93),Z1427,Z1427⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z5613 u117 117),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 Z3198 126),Z6620,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z701 u94 94),Z4451,(R (R Z7491 u28 28) u82 82),(R Z701 u94 94)⟩,⟨Z1735,(R Z5218 u117 117),Z1735,Z1735⟩,⟨Z2431,(R Z5735 u120 120),Z2431,Z2431⟩,⟨Z3503,(R Z6780 u68 68),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3789,Z6900,(R u1 Z39 1)⟩,⟨(R u20 Z976 20),(R (R Z4710 u117 117) u120 120),(R Z7732 u52 52),(R u20 Z976 20)⟩,⟨Z1930,Z5438,Z1930,Z1930⟩,⟨Z2700,(R Z6005 u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z326 71),(R Z4018 u76 76),(R Z7097 u28 28),(R u71 Z326 71)⟩,⟨Z1197,(R (R Z4856 u76 76) u120 120),Z1197,Z1197⟩,⟨Z2050,(R Z5536 u93 93),Z2050,Z2050⟩,⟨(R u57 Z2946 57),Z6304,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u107 Z538 107),Z4342,(R Z7308 u82 82),(R u107 Z538 107)⟩,⟨(R u31 Z1554 31),Z4989,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u108 Z2285 108),(R Z5643 u117 117),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3322,(R Z6713 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z736 71),Z4495,(R (R Z7524 u28 28) u82 82),(R u71 Z736 71)⟩,⟨Z1758,Z5237,Z1758,Z1758⟩,⟨(R u108 Z2486 108),Z5769,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3596,(R (R Z6803 u68 68) u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3839,Z6940,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4748 u76 76) u120 120),(R (R Z7768 u28 28) u52 52),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1957,(R Z5460 u117 117),Z1957,Z1957⟩,⟨(R Z2743 u61 61),Z6072,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 Z342 7),Z4094,Z7173,(R u7 Z342 7)⟩,⟨(R u57 Z1254 57),(R (R Z4891 u76 76) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2093 57),(R (R Z5563 u93 93) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3018,(R Z6400 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z620,(R Z4379 u93 93),(R Z7390 u52 52),Z620⟩,⟨Z1650,Z5013,Z1650,Z1650⟩,⟨Z2345,(R Z5668 u117 117),Z2345,Z2345⟩,⟨Z3378,(R Z6732 u68 68),Z3378,Z3378⟩⟩,⟨⟨Z780,Z4561,(R Z7568 u28 28),Z780⟩,⟨Z1794,Z5261,Z1794,Z1794⟩,⟨(R u57 Z2525 57),Z5821,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3642,(R (R Z6827 u52 52) u68 68),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3878,(R Z6995 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1106,(R Z4801 u76 76),(R Z7848 u52 52),Z1106⟩,⟨(R u7 Z1984 7),(R Z5490 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6152,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z405 1),Z4202,(R Z7210 u82 82),(R u1 Z405 1)⟩,⟨Z1361,Z4935,Z1361,Z1361⟩,⟨Z2161,(R (R Z5584 u93 93) u120 120),Z2161,Z2161⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6476,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z657,(R (R Z4408 u93 93) u117 117),(R Z7445 u28 28),Z657⟩,⟨(R u65 Z1692 65),Z5040,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2384 126),(R Z5705 u120 120),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3434,(R Z6751 u68 68),Z3434,Z3434⟩⟩,⟨⟨(R u1 Z823 1),(R Z4636 u117 117),Z7609,(R u1 Z823 1)⟩,⟨Z1847,(R Z5288 u117 117),Z1847,Z1847⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z5850 u120 120),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3689,(R Z6857 u68 68),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3712,(R Z6863 u68 68),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z4643,Z7624,(R u65 Z849 65)⟩,⟨Z1856,(R Z5294 u117 117),Z1856,Z1856⟩,⟨Z2630,(R Z5864 u117 117),Z2630,Z2630⟩⟩,⟨⟨Z265,Z3883,(R Z7020 u52 52),Z265⟩,⟨(R Z1126 u94 94),(R Z4811 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1993 7),Z5497,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2829,(R Z6180 u82 82),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z424 65),Z4212,Z7224,(R u65 Z424 65)⟩,⟨Z1376,Z4956,Z1376,Z1376⟩,⟨(R u108 Z2173 108),Z5598,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u108 Z3116 108),Z6508,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z667,(R Z4413 u93 93),Z7462,Z667⟩,⟨(R u65 Z1701 65),(R Z5052 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2393 126),(R Z5713 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3446,(R Z6757 u68 68),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,(R Z6887 u82 82),(R u65 Z28 65)⟩,⟨Z943,(R Z4682 u120 120),(R (R Z7695 u28 28) u52 52),Z943⟩,⟨Z1902,(R Z5425 u93 93),Z1902,Z1902⟩,⟨Z2656,(R Z5960 u68 68),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z305 7),(R Z3990 u76 76),(R Z7072 u28 28),(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),(R Z4831 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2033,(R Z5521 u93 93),Z2033,Z2033⟩,⟨Z2888,Z6252,Z2888,Z2888⟩⟩,⟨⟨(R u90 Z485 90),Z4318,Z7273,(R u90 Z485 90)⟩,⟨Z1455,(R (R Z4976 u93 93) u120 120),Z1455,Z1455⟩,⟨(R u107 Z2232 107),(R Z5628 u117 117),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u63 (R u31 Z3229 31) 63),(R Z6648 u52 52),(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4460 u120 120),(R Z7501 u82 82),(R u7 Z707 7)⟩,⟨Z1743,(R Z5224 u93 93),Z1743,Z1743⟩,⟨(R Z2451 u127 127),Z5741,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3522,(R Z6786 u68 68),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3808,(R Z6915 u52 52),(R u1 Z45 1)⟩,⟨Z1023,(R Z4723 u120 120),(R (R Z7746 u28 28) u52 52),Z1023⟩,⟨Z1942,Z5444,Z1942,Z1942⟩,⟨(R Z2716 u84 84),(R (R Z6024 u52 52) u68 68),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4038 u76 76) u120 120),(R Z7130 u28 28),(R u71 Z331 71)⟩,⟨Z1210,(R Z4866 u76 76),Z1210,Z1210⟩,⟨Z2058,(R Z5543 u93 93),Z2058,Z2058⟩,⟨(R u121 Z2957 121),Z6332,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z557,(R Z4354 u117 117),Z7325,Z557⟩,⟨(R u63 (R u31 Z1568 31) 63),Z4996,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨Z2306,Z5653,Z2306,Z2306⟩,⟨Z3328,(R Z6718 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R Z754 u95 95),Z4516,(R Z7541 u82 82),(R Z754 u95 95)⟩,⟨Z1763,(R Z5243 u117 117),Z1763,Z1763⟩,⟨(R u108 Z2497 108),(R Z5776 u120 120),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3610,(R Z6811 u68 68),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3861,(R (R Z6957 u52 52) u82 82),(R u20 Z160 20)⟩,⟨Z1079,(R Z4772 u76 76),Z7809,Z1079⟩,⟨Z1966,Z5467,Z1966,Z1966⟩,⟨(R u62 Z2780 62),Z6100,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4110 u120 120),Z7185,(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),(R Z4923 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5569 u93 93) u120 120),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6428,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z629,(R Z4390 u93 93),(R (R Z7409 u52 52) u82 82),Z629⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z5018 u120 120),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u62 Z2356 62),Z5688,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3386,(R (R Z6738 u28 28) u68 68),Z3386,Z3386⟩⟩,⟨⟨Z798,Z4568,(R Z7586 u52 52),Z798⟩,⟨Z1814,Z5266,Z1814,Z1814⟩,⟨(R u121 Z2548 121),(R Z5829 u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3651,(R Z6834 u68 68),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3735,(R Z6868 u68 68),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),Z4654,(R Z7633 u28 28),(R u65 Z856 65)⟩,⟨Z1873,(R Z5300 u120 120),Z1873,Z1873⟩,⟨Z2640,Z5878,Z2640,Z2640⟩⟩,⟨⟨Z270,Z3914,(R Z7043 u28 28),Z270⟩,⟨(R u7 Z1132 7),(R (R Z4816 u76 76) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),(R Z5504 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 Z2833 63),(R Z6196 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4228,Z7241,(R u65 Z431 65)⟩,⟨(R Z1389 u95 95),(R Z4962 u117 117),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2187 u122 122),(R Z5604 u117 117),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 Z3189 62),Z6524,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z678,Z4422,Z7469,Z678⟩,⟨Z1720,Z5210,Z1720,Z1720⟩,⟨(R u63 Z2404 63),Z5726,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3456,(R Z6764 u68 68),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,(R Z6891 u28 28),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),(R Z4695 u117 117),(R Z7710 u52 52),(R Z964 u84 84)⟩,⟨(R Z1922 u117 117),(R Z5429 u93 93),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2661,(R (R Z5976 u68 68) u82 82),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z3995 u76 76) u93 93),(R Z7080 u52 52),(R u71 Z318 71)⟩,⟨(R Z1177 u95 95),(R (R Z4835 u76 76) u120 120),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2041,(R Z5526 u93 93),Z2041,Z2041⟩,⟨(R (R Z2903 u52 52) u64 64),Z6272,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z496,Z4324,(R Z7285 u52 52),Z496⟩,⟨(R u62 Z1504 62),Z4981,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5633,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u126 Z3302 126),Z6672,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4470,(R (R Z7512 u28 28) u82 82),(R u7 Z716 7)⟩,⟨Z1750,(R Z5229 u93 93),Z1750,Z1750⟩,⟨Z2469,(R Z5750 u120 120),Z2469,Z2469⟩,⟨Z3531,(R Z6792 u68 68),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3827,Z6921,(R (R Z87 u68 68) u82 82)⟩,⟨Z1041,(R Z4739 u76 76),(R Z7751 u28 28),Z1041⟩,⟨Z1950,(R Z5450 u117 117),Z1950,Z1950⟩,⟨Z2725,Z6040,Z2725,Z2725⟩⟩,⟨⟨(R u7 Z335 7),Z4062,Z7147,(R u7 Z335 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4883 u76 76),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2078,(R (R Z5547 u93 93) u117 117),Z2078,Z2078⟩,⟨(R u121 Z2961 121),(R Z6356 u82 82),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4360 u120 120),(R Z7341 u52 52),(R (R Z572 u28 28) u44 44)⟩,⟨(R u31 Z1574 31),Z5004,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R Z2318 u61 61),Z5658,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3352,(R Z6723 u68 68),Z3352,Z3352⟩⟩,⟨⟨Z770,Z4530,(R Z7549 u82 82),Z770⟩,⟨Z1771,Z5250,Z1771,Z1771⟩,⟨Z2507,Z5781,Z2507,Z2507⟩,⟨Z3616,(R Z6817 u68 68),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3866,(R Z6969 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1087,(R Z4777 u76 76),(R Z7821 u52 52),Z1087⟩,⟨Z1972,Z5481,Z1972,Z1972⟩,⟨(R u62 Z2787 62),Z6120,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R Z386 u68 68),Z4194,Z7197,(R Z386 u68 68)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z4927,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨(R u121 Z2128 121),(R (R Z5574 u93 93) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3048 121),Z6445,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4399 u93 93),Z7418,(R Z649 u93 93)⟩,⟨(R u1 Z1663 1),(R Z5032 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2364 62),(R Z5695 u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3422,(R Z6743 u68 68),Z3422,Z3422⟩⟩,⟨⟨(R Z806 u76 76),(R Z4578 u120 120),(R Z7591 u28 28),(R Z806 u76 76)⟩,⟨Z1825,Z5272,Z1825,Z1825⟩,⟨(R Z2582 u52 52),(R Z5839 u117 117),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3663,(R (R Z6840 u28 28) u68 68),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3752,(R Z6875 u68 68),(R u65 Z20 65)⟩,⟨(R u20 Z880 20),(R Z4659 u117 117),(R Z7646 u28 28),(R u20 Z880 20)⟩,⟨Z1885,(R Z5308 u117 117),Z1885,Z1885⟩,⟨Z2645,Z5910,Z2645,Z2645⟩⟩,⟨⟨Z292,Z3947,(R Z7051 u52 52),Z292⟩,⟨(R u7 Z1141 7),(R (R Z4821 u76 76) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),(R Z5511 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 Z2839 63),Z6216,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z453,(R Z4239 u117 117),(R Z7250 u28 28),Z453⟩,⟨(R Z1393 u95 95),(R Z4967 u93 93),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5610,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6568 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z689,Z4442,(R Z7481 u52 52),Z689⟩,⟨Z1729,Z5215,Z1729,Z1729⟩,⟨(R u63 Z2417 63),Z5732,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3471,(R Z6772 u68 68),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3784,Z6896,(R u1 Z36 1)⟩,⟨Z969,(R Z4700 u120 120),Z7717,Z969⟩,⟨Z1926,Z5435,Z1926,Z1926⟩,⟨Z2665,(R (R Z5992 u28 28) u68 68),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z322 71),(R Z4002 u76 76),(R Z7090 u82 82),(R u71 Z322 71)⟩,⟨Z1191,(R Z4847 u76 76),Z1191,Z1191⟩,⟨Z2047,(R Z5532 u93 93),Z2047,Z2047⟩,⟨(R u57 Z2939 57),Z6292,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z518 u43 43),Z4332,Z7295,(R Z518 u43 43)⟩,⟨(R u62 Z1516 62),Z4986,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z5639 u117 117),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3317,(R Z6704 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z723 7),Z4486,(R Z7517 u82 82),(R u7 Z723 7)⟩,⟨Z1755,(R Z5233 u93 93),Z1755,Z1755⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z5765 u120 120),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3575,(R (R Z6798 u68 68) u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3831,Z6934,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R Z4745 u76 76),(R Z7760 u28 28),Z1049⟩,⟨Z1954,Z5456,Z1954,Z1954⟩,⟨Z2738,Z6056,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z339 7),Z4074,(R Z7156 u52 52),(R u7 Z339 7)⟩,⟨Z1235,(R Z4887 u76 76),Z1235,Z1235⟩,⟨Z2083,(R Z5560 u93 93),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6380 u82 82),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z609,(R Z4370 u93 93),Z7370,Z609⟩,⟨(R u31 Z1614 31),(R Z5008 u117 117),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2339,Z5665,Z2339,Z2339⟩,⟨Z3373,(R Z6728 u68 68),Z3373,Z3373⟩⟩,⟨⟨Z776,(R Z4544 u120 120),(R (R Z7564 u52 52) u82 82),Z776⟩,⟨(R Z1790 u43 43),Z5256,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2516 57),Z5817,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3632,(R Z6822 u68 68),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3875,(R Z6990 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1101,(R Z4782 u76 76),Z7834,Z1101⟩,⟨Z1976,Z5486,Z1976,Z1976⟩,⟨(R u126 Z2815 126),Z6140,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4198 u93 93),(R Z7204 u82 82),(R u1 Z398 1)⟩,⟨Z1355,Z4932,Z1355,Z1355⟩,⟨(R Z2157 u44 44),(R Z5579 u93 93),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3071,Z6464,Z3071,Z3071⟩⟩,⟨⟨Z653,(R (R Z4405 u93 93) u117 117),Z7436,Z653⟩,⟨(R u1 Z1674 1),Z5037,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2377 126),Z5700,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3428,(R Z6748 u68 68),Z3428,Z3428⟩⟩,⟨⟨Z811,Z4624,(R Z7596 u28 28),Z811⟩,⟨(R (R Z1844 u44 44) u52 52),Z5285,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2598,(R Z5844 u120 120),Z2598,Z2598⟩,⟨Z3672,(R (R (R Z6846 u28 28) u52 52) u68 68),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R (R Z6883 u52 52) u68 68),(R u65 Z24 65)⟩,⟨(R u20 Z922 20),Z4667,(R Z7671 u52 52),(R u20 Z922 20)⟩,⟨Z1895,(R Z5420 u93 93),Z1895,Z1895⟩,⟨Z2649,Z5942,Z2649,Z2649⟩⟩,⟨⟨Z296,Z3967,Z7056,Z296⟩,⟨(R u7 Z1148 7),(R Z4826 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),(R Z5516 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6240 u82 82),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R Z464 u26 26),Z4248,Z7266,(R Z464 u26 26)⟩,⟨(R u90 Z1433 90),(R Z4972 u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5614 u120 120),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 Z3201 126),Z6628,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4454 u117 117),(R Z7494 u82 82),(R Z702 u94 94)⟩,⟨Z1736,(R Z5219 u120 120),Z1736,Z1736⟩,⟨(R u107 Z2432 107),Z5736,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3505,(R Z6781 u68 68),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3801,Z6901,(R u1 Z40 1)⟩,⟨(R u20 Z982 20),(R (R Z4711 u117 117) u120 120),(R Z7741 u28 28),(R u20 Z982 20)⟩,⟨Z1931,(R Z5439 u117 117),Z1931,Z1931⟩,⟨Z2706,(R Z6008 u68 68),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z327 71),(R Z4022 u76 76),Z7100,(R u71 Z327 71)⟩,⟨(R u20 Z1200 20),(R Z4860 u76 76),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2052,(R Z5537 u93 93),Z2052,Z2052⟩,⟨(R (R u57 Z2948 57) u61 61),Z6308,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z540 u76 76),Z4344,(R Z7309 u82 82),(R Z540 u76 76)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z4991,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5645,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3323,(R Z6714 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z740 71),(R Z4498 u117 117),(R (R Z7525 u28 28) u82 82),(R u71 Z740 71)⟩,⟨Z1759,Z5239,Z1759,Z1759⟩,⟨(R u108 Z2487 108),(R Z5770 u117 117),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3598,(R (R (R Z6804 u52 52) u68 68) u82 82),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3854,(R Z6944 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4749 u76 76),Z7798,(R (R Z1075 u93 93) u117 117)⟩,⟨Z1961,(R Z5461 u120 120),Z1961,Z1961⟩,⟨(R Z2744 u61 61),Z6076,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z343 7),Z4096,(R Z7174 u82 82),(R u7 Z343 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z4894 u76 76) u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5564 u93 93),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6404,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z621,(R Z4380 u93 93),(R Z7398 u82 82),Z621⟩,⟨Z1651,Z5014,Z1651,Z1651⟩,⟨Z2346,Z5670,Z2346,Z2346⟩,⟨Z3380,(R Z6733 u68 68),Z3380,Z3380⟩⟩,⟨⟨Z783,Z4562,Z7572,Z783⟩,⟨(R u107 Z1799 107),Z5262,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 Z2535 121),(R Z5824 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3644,(R Z6828 u68 68),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z247,Z3879,(R Z6996 u28 28),Z247⟩,⟨Z1112,(R Z4803 u76 76),(R Z7852 u52 52),Z1112⟩,⟨(R u7 Z1986 7),(R Z5491 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2825,Z6160,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z415 65),Z4203,(R (R Z7213 u52 52) u82 82),(R u65 Z415 65)⟩,⟨(R Z1365 u28 28),(R Z4952 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2162 u44 44),Z5592,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3102,Z6484,Z3102,Z3102⟩⟩,⟨⟨Z660,(R (R Z4409 u93 93) u120 120),(R Z7446 u28 28),Z660⟩,⟨(R u65 Z1694 65),(R Z5043 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2386 126),Z5709,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3437,(R Z6752 u68 68),Z3437,Z3437⟩⟩,⟨⟨(R u1 Z825 1),(R Z4638 u120 120),(R Z7610 u52 52),(R u1 Z825 1)⟩,⟨(R u108 Z1849 108),(R Z5289 u120 120),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2611 u82 82) u122 122),(R (R Z5857 u117 117) u120 120),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3690,(R Z6858 u68 68),Z3690,Z3690⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39109 ok39109)
