import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s29624 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7516389387) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 918820090991411228) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192781) (lf 8412724223781565628506) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792662171696) (lf 127555698294832) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 112710479126669) (lf 1116998268757737479) (lf 112710479126669) (lf 112710479126669)) (node (lf 864788446912544912) (lf 8265060173910305767468) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1108007568621060246) (lf 101165002981396) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 17249018081)) (node (node (lf 10182981044251920580612) (lf 1035953265466703883) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1153027620231119024) (lf 1026920778115612726) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1008928926708908190) (lf 972874285662797872) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244349)) (node (node (lf 6375858207) (lf 116553870278680) (lf 6375858207) (lf 6375858207)) (node (lf 120410282221763) (lf 1026940568519524424) (lf 120410282221763) (lf 120410282221763)) (node (lf 13208400242012120989734) (lf 7305676342096147333132) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3285391))) (node (node (node (lf 1597575) (lf 85769423388683) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 8265096193911231774748) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 9150612004428334268512) (lf 6107603027) (lf 6107603027)) (node (lf 991349) (lf 127557845844056) (lf 991349) (lf 991349))) (node (node (lf 1187975) (lf 9060565064) (lf 1187975) (lf 1187975)) (node (lf 135802505339063) (lf 981879284283686956) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711885013) (lf 882787999464062998) (lf 16711885013) (lf 16711885013)) (lf 3293453)) (node (node (lf 12282159251) (lf 9329049706) (lf 12282159251) (lf 12282159251)) (node (lf 14161633475) (lf 8043699256020504772672) (lf 14161633475) (lf 14161633475)) (node (lf 123710025179297) (lf 891820487486259268) (lf 123710025179297) (lf 123710025179297)) (lf 3457353)) (node (node (lf 35736342732825) (lf 1008922871206674456) (lf 35736342732825) (lf 35736342732825)) (node (lf 100344827939109294114897932) (lf 1117019159478976584) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9076870067985174806694) (lf 7969903243938975268876) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506553))) (node (node (node (lf 10000375941) (lf 1116987273641295879) (lf 10000375941) (lf 10000375941)) (node (lf 11879686285) (lf 1026906484464451612) (lf 11879686285) (lf 11879686285)) (node (lf 102762974726248130400632852) (lf 792710508083281932) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2039929)) (node (node (lf 3288473613) (lf 1008922874092453972) (lf 3288473613) (lf 3288473613)) (node (lf 1392794) (lf 8043645207327418089526) (lf 1392794) (lf 1392794)) (node (lf 999920078253801626) (lf 882793497022201888) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326231)) (node (node (lf 8043492070650799079562) (lf 1116978477548142616) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377182403) (lf 981890278997311552) (lf 125908377182403) (lf 125908377182403)) (node (lf 9445746396616225063072) (lf 127556905926730) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3539285)) (node (node (lf 123708011454609) (lf 125351842578456) (lf 123708011454609) (lf 123708011454609)) (node (lf 8117504253868195217548) (lf 9150566957436944203852) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742821) (lf 1044949472826228758) (lf 7315742821) (lf 7315742821)) (lf 3506559))) (node (node (node (lf 9195012228) (lf 105562176553024) (lf 9195012228) (lf 9195012228)) (node (lf 11879702695) (lf 8412580083304722071596) (lf 11879702695) (lf 11879702695)) (node (lf 990910679573102740) (lf 792710509358350348) (lf 990910679573102740) (lf 990910679573102740)) (lf 1153058410315055288)) (node (node (lf 1204243) (lf 119853881704459) (lf 1204243) (lf 1204243)) (node (lf 1581121) (lf 8265060179407863906358) (lf 1581121) (lf 1581121)) (node (lf 14832853149) (lf 1071947979906990118) (lf 14832853149) (lf 14832853149)) (lf 3260711)) (node (node (lf 86322065875085) (lf 1008906378532012056) (lf 86322065875085) (lf 86322065875085)) (node (lf 15503777987) (lf 954875276826345544) (lf 15503777987) (lf 15503777987)) (node (lf 1603345246266892356) (lf 6272586616372495335436) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3375461)) (node (node (lf 15235113123) (lf 819740898920677404) (lf 15235113123) (lf 15235113123)) (node (lf 14027448523) (lf 981901274516242516) (lf 14027448523) (lf 14027448523)) (node (lf 7584211047) (lf 7969885240535582031904) (lf 7584211047) (lf 7584211047)) (lf 9060286488)))) (node (node (node (node (lf 286731) (lf 819740897712504843) (lf 286731) (lf 286731)) (node (lf 19864616998) (lf 1026906483658915868) (lf 19864616998) (lf 19864616998)) (node (lf 101553310987325458780586000) (lf 8486529214475047567450) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958563) (lf 1044949474571059248) (lf 958563) (lf 958563))) (node (node (lf 112711552835717) (lf 116557292929096) (lf 112711552835717) (lf 112711552835717)) (node (lf 105564995944592) (lf 918828889500385324) (lf 105564995944592) (lf 105564995944592)) (node (lf 1777753) (lf 909808497716707348) (lf 1777753) (lf 1777753)) (lf 3195139)) (node (node (lf 14295408787) (lf 125353386180708) (lf 14295408787) (lf 14295408787)) (node (lf 4765294659) (lf 1116992771199942710) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 104465953783870) (lf 53332690018337) (lf 53332690018337)) (lf 3375425)) (node (node (lf 14966595743) (lf 126450682888216) (lf 14966595743) (lf 14966595743)) (node (lf 981896882577490058) (lf 1117012562409111624) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 135805324288199) (lf 8191120057635816423436) (lf 135805324288199) (lf 135805324288199)) (lf 3441009))) (node (node (node (lf 1335443) (lf 864785690750451723) (lf 1335443) (lf 1335443)) (node (lf 11068316686594672508940) (lf 954848890426392604) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14698586323) (lf 1117015860944175200) (lf 14698586323) (lf 14698586323)) (node (lf 991351) (lf 7969930296323065118788) (lf 991351) (lf 991351))) (node (node (lf 1302667) (lf 9329049672) (lf 1302667) (lf 1302667)) (node (lf 1107989974287310998) (lf 1008900882047959084) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1794139) (lf 972859992011636758) (lf 1794139) (lf 1794139)) (lf 3244303)) (node (node (lf 48929945346069) (lf 774704900767711256) (lf 48929945346069) (lf 48929945346069)) (node (lf 55530236715075) (lf 918839884616663104) (lf 55530236715075) (lf 55530236715075)) (node (lf 123709890961617) (lf 999906878543347780) (lf 123709890961617) (lf 123709890961617)) (lf 3391821)) (node (node (lf 35736342700049) (lf 1117009263874179096) (lf 35736342700049) (lf 35736342700049)) (node (lf 121509793849541) (lf 8043735291414593568844) (lf 121509793849541) (lf 121509793849541)) (node (lf 15638249700) (lf 7969930265536739541004) (lf 15638249700) (lf 15638249700)) (lf 3375485))) (node (node (node (lf 13221666949) (lf 100060390408203) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693907596) (lf 819749695013699628) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510599237843) (lf 792724801734443046) (lf 121510599237843) (lf 121510599237843)) (lf 206716307144792)) (node (node (lf 5436219409) (lf 116555346771975) (lf 5436219409) (lf 5436219409)) (node (lf 1423172670715166748) (lf 9150449851752004452406) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 6241869909) (lf 999887087334047776) (lf 6241869909) (lf 6241869909)) (lf 3375389)) (node (node (lf 15944730714125) (lf 954857684640038936) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182341) (lf 8486511185782886891584) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778806339) (lf 127557308579920) (lf 6778806339) (lf 6778806339)) (lf 3473755)) (node (node (lf 8265006124671624773776) (lf 1117019159478976536) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8707854109071898083468) (lf 1008918474234003532) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194637) (lf 828759099197227040) (lf 7584194637) (lf 7584194637)) (lf 9060286475))) (node (node (node (lf 352267) (lf 954868679756480523) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 9150449846254446313516) (lf 12819226795) (lf 12819226795)) (node (lf 14967054535) (lf 909804099670196236) (lf 14967054535) (lf 14967054535)) (lf 761917)) (node (node (lf 10403094675) (lf 1117012563415990362) (lf 10403094675) (lf 10403094675)) (node (lf 1441187619047702576) (lf 8412670160794827784246) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832804045) (lf 909820592344612906) (lf 14832804045) (lf 14832804045)) (lf 3457321)) (node (node (lf 720662262378037388) (lf 1116992771199516696) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 48933166964805) (lf 1035940071326974024) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676963) (lf 7969687071156861091852) (lf 15906676963) (lf 15906676963)) (lf 3506533)) (node (node (lf 1417349) (lf 819740901202378780) (lf 1417349) (lf 1417349)) (node (lf 13893198023) (lf 1008922871877861460) (lf 13893198023) (lf 13893198023)) (node (lf 7449960527) (lf 1044931881713664038) (lf 7449960527) (lf 7449960527)) (lf 116553869885451)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848888546885643) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994466657705893576714) (lf 1116978477548503068) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 123709085556881) (lf 1035947768177016922) (lf 123709085556881) (lf 123709085556881)) (node (lf 811091) (lf 936856486981271620) (lf 811091) (lf 811091))) (node (node (lf 7527046280383705464964) (lf 123151745351691) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 30239992635415) (lf 8412670155297269645356) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426865737) (lf 127553282048020) (lf 66526426865737) (lf 66526426865737)) (lf 3350935)) (node (node (lf 14295408773) (lf 126450951569419) (lf 14295408773) (lf 14295408773)) (node (lf 6644359235) (lf 981890277923422272) (lf 6644359235) (lf 6644359235)) (node (lf 12986944728738600517712) (lf 118759604944984) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506497)) (node (node (lf 12819095703) (lf 954875276826345496) (lf 12819095703) (lf 12819095703)) (node (lf 44535388921869) (lf 123152819290184) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805726941383) (lf 909828289194442764) (lf 135805726941383) (lf 135805726941383)) (lf 3539313))) (node (node (node (lf 1089541) (lf 954857684640038923) (lf 1089541) (lf 1089541)) (node (lf 11068532865973856059404) (lf 981870487788011548) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1728707) (lf 1117018059967381604) (lf 1728707) (lf 1728707)) (node (lf 974903) (lf 8781650087062056714310) (lf 974903) (lf 974903))) (node (node (lf 1433735) (lf 981896874993221643) (lf 1433735) (lf 1433735)) (node (lf 16711622839) (lf 9150611975841031946284) (lf 16711622839) (lf 16711622839)) (node (lf 12765570287955625000986) (lf 720660611901685786) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3178773)) (node (node (lf 1269787) (lf 918820090991050776) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 8412670166292385923136) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709622460577) (lf 936857583271673926) (lf 123709622460577) (lf 123709622460577)) (lf 3178833)) (node (node (lf 87046200935750735069642768) (lf 119854284357656) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 121510062301381) (lf 954875278302806092) (lf 121510062301381) (lf 121510062301381)) (node (lf 61030076604459) (lf 7674755343157132083220) (lf 61030076604459) (lf 61030076604459)) (lf 3473789))) (node (node (node (lf 319495) (lf 1008906378532012043) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 819749697295401004) (lf 4228259887) (lf 4228259887)) (node (lf 121510599237829) (lf 936845487368699952) (lf 121510599237829) (lf 121510599237829)) (lf 136905775456441)) (node (node (lf 14026940557) (lf 116555749425163) (lf 14026940557) (lf 14026940557)) (node (lf 4228309023) (lf 1008906378532159542) (lf 4228309023) (lf 4228309023)) (node (lf 6510321741) (lf 101166210940966) (lf 6510321741) (lf 6510321741)) (lf 3490077)) (node (node (lf 51129505521677) (lf 94565113888792) (lf 51129505521677) (lf 51129505521677)) (node (lf 1026937276495052932) (lf 8486529200181396406336) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369789635) (lf 1071975467697684568) (lf 15369789635) (lf 15369789635)) (lf 3318163)) (node (node (lf 2886000675) (lf 6715389547731715719196) (lf 2886000675) (lf 2886000675)) (node (lf 6376005711) (lf 9150621000632472748108) (lf 6376005711) (lf 6376005711)) (node (lf 7315497005) (lf 909828290536620064) (lf 7315497005) (lf 7315497005)) (lf 9060565003))) (node (node (node (lf 1400971) (lf 1008911876090232843) (lf 1400971) (lf 1400971)) (node (lf 16040583343) (lf 1008900880974020652) (lf 16040583343) (lf 16040583343)) (node (lf 14564253847) (lf 127552745177100) (lf 14564253847) (lf 14564253847)) (lf 1941725)) (node (node (lf 14161240211) (lf 1035951068658057312) (lf 14161240211) (lf 14161240211)) (node (lf 106115691389105) (lf 8412697182392592056374) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338139) (lf 127554758443050) (lf 6510338139) (lf 6510338139)) (lf 3326251)) (node (node (lf 990879889489035404) (lf 981890277923356696) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1477229061658452038) (lf 981901273039798344) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 15638241477) (lf 6272613637970259607564) (lf 15638241477) (lf 15638241477)) (lf 3424615)) (node (node (lf 125355869618308) (lf 7822284264148849655836) (lf 125355869618308) (lf 125355869618308)) (node (lf 16040714439) (lf 1026937270790029396) (lf 16040714439) (lf 16040714439)) (node (lf 16040902830) (lf 828759099868315690) (lf 16040902830) (lf 16040902830)) (lf 123151744958475)))) (node (node (node (node (lf 1335429) (lf 1026906483658555403) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 8412634117704157593628) (lf 11745468587) (lf 11745468587)) (node (lf 1008921229322190992) (lf 1117012562409242714) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023651) (lf 127556906319946) (lf 2023651) (lf 2023651))) (node (node (lf 253969) (lf 125353654517832) (lf 253969) (lf 253969)) (node (lf 11437512784544503578646) (lf 8265123224305089069100) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287234073) (lf 765694409152217110) (lf 53332287234073) (lf 53332287234073)) (lf 3383707)) (node (node (lf 84022336846697872777953286) (lf 1117019159478976523) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235326147) (lf 105560230395968) (lf 15235326147) (lf 15235326147)) (node (lf 123710025212121) (lf 891817188951375934) (lf 123710025212121) (lf 123710025212121)) (lf 3260741)) (node (node (lf 1318945) (lf 112157300195352) (lf 1318945) (lf 1318945)) (node (lf 100344237589254090412032012) (lf 125351842578504) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9076870068535266394278) (lf 7969876222341210996748) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408249))) (node (node (node (lf 9463472261) (lf 1026915279751708683) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577771) (lf 8486511165991677591580) (lf 130304007577771) (lf 130304007577771)) (node (lf 1744981) (lf 136347495825514) (lf 1744981) (lf 1744981)) (lf 16712130743)) (node (node (lf 1695919) (lf 112157300195339) (lf 1695919) (lf 1695919)) (node (lf 12819194011) (lf 1116987273641803820) (lf 12819194011) (lf 12819194011)) (node (lf 122610245001371) (lf 909811796251590682) (lf 122610245001371) (lf 122610245001371)) (lf 3162391)) (node (node (lf 120407060603027) (lf 1026906483658555416) (lf 120407060603027) (lf 120407060603027)) (node (lf 97926090784102505085681668) (lf 9150539929242110165056) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8302034753247350751392) (lf 1071965572093034566) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3391829)) (node (node (lf 123708011454623) (lf 123152416636952) (lf 123708011454623) (lf 123708011454623)) (node (lf 130306155323533) (lf 8412697194487219961932) (lf 130306155323533) (lf 130306155323533)) (node (lf 13355929156955920744490) (lf 1044926383081701398) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3383707))) (node (node (node (lf 1368199) (lf 100064887128118) (lf 1368199) (lf 1368199)) (node (lf 4228243495) (lf 7527136367765052981292) (lf 4228243495) (lf 4228243495)) (node (lf 990910679573217476) (lf 675616919046504460) (lf 990910679573217476) (lf 990910679573217476)) (lf 141303956054201)) (node (node (lf 11879587985) (lf 1026940570868416602) (lf 11879587985) (lf 11879587985)) (node (lf 12953575583) (lf 100063074910262) (lf 12953575583) (lf 12953575583)) (node (lf 6241755165) (lf 936839991085629478) (lf 6241755165) (lf 6241755165)) (lf 3244321)) (node (node (lf 85837127663781805736280076) (lf 100060390408216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 56630151028807) (lf 9150620994035402981440) (lf 56630151028807) (lf 56630151028807)) (node (lf 1035953273856082082) (lf 7453151215494289850380) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3440993)) (node (node (lf 1400995) (lf 8043555121041219354652) (lf 1400995) (lf 1400995)) (node (lf 7449731147) (lf 8265123246295321624660) (lf 7449731147) (lf 7449731147)) (node (lf 130307430383788) (lf 127555698163744) (lf 130307430383788) (lf 130307430383788)) (lf 85763786211339))) (node (node (node (lf 80999653353768227677749252) (lf 105560230330379) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7583703085) (lf 94565516771372) (lf 7583703085) (lf 7583703085)) (node (lf 16577716423) (lf 720657313366802452) (lf 16577716423) (lf 16577716423)) (lf 210014640652382)) (node (node (lf 46731190542357) (lf 123152819290123) (lf 46731190542357) (lf 46731190542357)) (node (lf 141300197744801) (lf 9150566945342316298294) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025195727) (lf 882802293115224112) (lf 123710025195727) (lf 123710025195727)) (lf 3457325)) (node (node (lf 2080595991) (lf 105560230330392) (lf 2080595991) (lf 2080595991)) (node (lf 99740291179273090748661770) (lf 116555346772040) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61029808136231) (lf 8781370831999322030092) (lf 61029808136231) (lf 61029808136231)) (lf 3441003)) (node (node (lf 6912598055) (lf 8486367050803601473564) (lf 6912598055) (lf 6912598055)) (node (lf 53331750412361) (lf 9150621005030519259220) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946225) (lf 8781559999676346351658) (lf 62129856946225) (lf 62129856946225)) (lf 7113736199))))) (node (node (node (node (node (lf 286725) (lf 136348502523928) (lf 286725) (lf 286725)) (node (lf 819750800901554310) (lf 954848888547246108) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62128917192777) (lf 1008926170412744794) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510795824) (lf 1071957878195994672) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 112711552868493) (lf 1116998268757737483) (lf 112711552868493) (lf 112711552868493)) (node (lf 105564995961004) (lf 8412634126500250615852) (lf 105564995961004) (lf 105564995961004)) (node (lf 1108004269683425430) (lf 855765302188163092) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 17249018049)) (node (node (lf 10182981046450943836164) (lf 125353386131556) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1153027620231119008) (lf 9150611981338590085174) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1843297) (lf 999895883427070000) (lf 1843297) (lf 1843297)) (lf 3277117)) (node (node (lf 10805829787) (lf 119852807815192) (lf 10805829787) (lf 10805829787)) (node (lf 8043708269824413548682) (lf 1035947767908483144) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407277777123) (lf 7453250294686092181516) (lf 131407277777123) (lf 131407277777123)) (lf 3342703))) (node (node (node (lf 1204363) (lf 1116978477548142603) (lf 1204363) (lf 1204363)) (node (lf 33538393350187) (lf 8412670146501176623132) (lf 33538393350187) (lf 33538393350187)) (node (lf 5704933443) (lf 9150621011627589025888) (lf 5704933443) (lf 5704933443)) (node (lf 958565) (lf 130857454469230) (lf 958565) (lf 958565))) (node (node (lf 1302673) (lf 7114129419) (lf 1302673) (lf 1302673)) (node (lf 101717107859607) (lf 9150566939844758159404) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950553) (lf 891795198718820374) (lf 16711950553) (lf 16711950553)) (lf 3326221)) (node (node (lf 12282224791) (lf 136347495776267) (lf 12282224791) (lf 12282224791)) (node (lf 15235375299) (lf 8265060184905422045248) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490641) (lf 909834885995774020) (lf 141302345490641) (lf 141302345490641)) (lf 3490121)) (node (node (lf 53328528777241) (lf 1026937269984591896) (lf 53328528777241) (lf 53328528777241)) (node (lf 114912724082885) (lf 7517061192) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835916005) (lf 8191264172823892541452) (lf 136904835916005) (lf 136904835916005)) (lf 3539321))) (node (node (node (lf 1155205) (lf 1116987273641295883) (lf 1155205) (lf 1155205)) (node (lf 15906250925) (lf 9150620974244193681436) (lf 15906250925) (lf 15906250925)) (node (lf 102762974708232082422267924) (lf 1071941381562155034) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1693419988264583256)) (node (node (lf 5435957261) (lf 1026937272333533268) (lf 5435957261) (lf 5435957261)) (node (lf 4362575917) (lf 8412580088802280210486) (lf 4362575917) (lf 4362575917)) (node (lf 990912328639266970) (lf 891800696276959264) (lf 990912328639266970) (lf 990912328639266970)) (lf 3424537)) (node (node (lf 1286173) (lf 864785690750451736) (lf 1286173) (lf 1286173)) (node (lf 125908377247941) (lf 981890279399964736) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859683) (lf 1071967771116290122) (lf 1859683) (lf 1859683)) (lf 3359067)) (node (node (lf 864779649745649808) (lf 1117018059967332376) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8707800064226900869260) (lf 8412724216084984234060) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742797) (lf 7453250302382673575962) (lf 7315742797) (lf 7315742797)) (lf 3539327))) (node (node (node (lf 1138699) (lf 105557948629003) (lf 1138699) (lf 1138699)) (node (lf 12819243183) (lf 8486367059599694495788) (lf 12819243183) (lf 12819243183)) (node (lf 14967054547) (lf 101164466110476) (lf 14967054547) (lf 14967054547)) (lf 1121531562716496056)) (node (node (lf 1543675923) (lf 119855828041818) (lf 1543675923) (lf 1543675923)) (node (lf 35738356260913) (lf 918834387058524214) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101305045) (lf 792727002032767018) (lf 15101305045) (lf 15101305045)) (lf 3375401)) (node (node (lf 121506572230805) (lf 1026920777309929496) (lf 121506572230805) (lf 121506572230805)) (node (lf 15503843527) (lf 981896874993221704) (lf 15503843527) (lf 15503843527)) (node (lf 130307766132963) (lf 828747003226963980) (lf 130307766132963) (lf 130307766132963)) (lf 3391845)) (node (node (lf 1417379) (lf 7822239228152575868956) (lf 1417379) (lf 1417379)) (node (lf 14027448519) (lf 9150566961834990714964) (lf 14027448519) (lf 14027448519)) (node (lf 7584211023) (lf 7969930276531855818784) (lf 7584211023) (lf 7584211023)) (lf 112159246352408)))) (node (node (node (node (lf 548875) (lf 864776894657298443) (lf 548875) (lf 548875)) (node (lf 19864616998) (lf 1035913683047874588) (lf 19864616998) (lf 19864616998)) (node (lf 101553901283135817486237712) (lf 1026940568922259546) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958547) (lf 1044957171152568368) (lf 958547) (lf 958547))) (node (node (lf 112711552966797) (lf 116553870278667) (lf 112711552966797) (lf 112711552966797)) (node (lf 1515669) (lf 9150503889449974857772) (lf 1515669) (lf 1515669)) (node (lf 53332287332425) (lf 936830095480979476) (lf 53332287332425) (lf 53332287332425)) (lf 3227907)) (node (node (lf 10537312389) (lf 125351842578443) (lf 10537312389) (lf 10537312389)) (node (lf 6644342851) (lf 1116992771199991862) (lf 6644342851) (lf 6644342851)) (node (lf 53332689952801) (lf 107764488667204) (lf 53332689952801) (lf 53332689952801)) (lf 3408193)) (node (node (lf 10671579287) (lf 7114129432) (lf 10671579287) (lf 10671579287)) (node (lf 981897982089117834) (lf 1026943867054456904) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 128108608413863) (lf 828759097855049740) (lf 128108608413863) (lf 128108608413863)) (lf 3457393))) (node (node (node (lf 1597587) (lf 864785695783780396) (lf 1597587) (lf 1597587)) (node (lf 11068532865974057410602) (lf 9150539909450900865052) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 14295916739) (lf 1035953265735155812) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 7674755370644922777670) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433739) (lf 136347495497735) (lf 1433739) (lf 1433739)) (node (lf 1107986675685179542) (lf 9150593961442522431532) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 52233044189259) (lf 999881589775908886) (lf 52233044189259) (lf 52233044189259)) (lf 3260687)) (node (node (lf 48930482233367) (lf 819740897712504856) (lf 48930482233367) (lf 48930482233367)) (node (lf 55531042021443) (lf 9150503900445091135552) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709890961569) (lf 127556503273540) (lf 123709890961569) (lf 123709890961569)) (lf 3440973)) (node (node (lf 53328528744465) (lf 1008926169741606936) (lf 53328528744465) (lf 53328528744465)) (node (lf 130305886871749) (lf 8265096220299510841420) (lf 130305886871749) (lf 130305886871749)) (node (lf 136355080093924) (lf 1044949472155140108) (lf 136355080093924) (lf 136355080093924)) (lf 3391869))) (node (node (node (lf 1613957) (lf 100064886849590) (lf 1613957) (lf 1613957)) (node (lf 1433647) (lf 7527091331768779194412) (lf 1433647) (lf 1433647)) (node (lf 119311307530437) (lf 1071947978631921702) (lf 119311307530437) (lf 119311307530437)) (lf 141303956300009)) (node (node (lf 9731940489) (lf 116555346771979) (lf 9731940489) (lf 9731940489)) (node (lf 1564735) (lf 918834384642572342) (lf 1564735) (lf 1564735)) (node (lf 6241869901) (lf 127554087354400) (lf 6241869901) (lf 6241869901)) (lf 3391773)) (node (node (lf 18143888187405) (lf 981879282806915096) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276964839618) (lf 1008911876761583680) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6778806307) (lf 1071971069651173456) (lf 6778806307) (lf 6778806307)) (lf 3490139)) (node (node (lf 1008911880453079184) (lf 7517061144) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1695823) (lf 9150593979034708475980) (lf 1695823) (lf 1695823)) (node (lf 7584194605) (lf 855785095008075808) (lf 7584194605) (lf 7584194605)) (lf 123154362793995))) (node (node (node (lf 614411) (lf 954868683447631936) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 918828887084433452) (lf 16040452267) (lf 16040452267)) (node (lf 16577716441) (lf 936825697434468364) (lf 16577716441) (lf 16577716441)) (lf 1711431637323710524)) (node (node (lf 14161191059) (lf 1117012562409111563) (lf 14161191059) (lf 14161191059)) (node (lf 1441187619047702560) (lf 954863183674900534) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 14832803997) (lf 936842190108885034) (lf 14832803997) (lf 14832803997)) (lf 3195179)) (node (node (lf 990879889489084564) (lf 105557948629016) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 48933703852103) (lf 112157300195400) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369789637) (lf 8191048000041778364428) (lf 15369789637) (lf 15369789637)) (lf 3539301)) (node (node (lf 1876141) (lf 819740901605031964) (lf 1876141) (lf 1876141)) (node (lf 14966972619) (lf 1008922872280514644) (lf 14966972619) (lf 14966972619)) (node (lf 7449960495) (lf 127555698212902) (lf 7449960495) (lf 7449960495)) (lf 119855827861528)))) (node (node (node (node (lf 1106053) (lf 981870486713761803) (lf 1106053) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 7822338307344378200092) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123159329751244) (lf 1035947768579670106) (lf 123159329751244) (lf 123159329751244)) (node (lf 811059) (lf 127556503666756) (lf 811059) (lf 811059))) (node (node (lf 7527046286980976582794) (lf 125351037042695) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 34638307581975) (lf 954857686116761644) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972287513) (lf 1071938084302340116) (lf 48933972287513) (lf 48933972287513)) (lf 3449251)) (node (node (lf 954848892909928580) (lf 126452897808486) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 13356277955) (lf 1008911876090298432) (lf 13356277955) (lf 13356277955)) (node (lf 12986944728738600517664) (lf 122058139828318) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3522881)) (node (node (lf 14966579351) (lf 981896874993221656) (lf 14966579351) (lf 14966579351)) (node (lf 42336231399437) (lf 1117015860944044104) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407143297191) (lf 936849886958714892) (lf 131407143297191) (lf 131407143297191)) (lf 3359091))) (node (node (node (lf 1409392645) (lf 981879282806915083) (lf 1409392645) (lf 1409392645)) (node (lf 11068532865974057410572) (lf 981870488190664732) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1728659) (lf 1117018059967430756) (lf 1728659) (lf 1728659)) (node (lf 7986798647) (lf 7969930299621600002122) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695879) (lf 1008918473160097803) (lf 1695879) (lf 1695879)) (node (lf 136902151184567) (lf 1035922479812231212) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765570287955624935450) (lf 101165405634586) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3195157)) (node (node (lf 85232590831888008332066826) (lf 954848888546885656) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 46734143692805) (lf 8486457142587358347328) (lf 46734143692805) (lf 46734143692805)) (node (lf 141302345441441) (lf 972886380290703430) (lf 141302345441441) (lf 141302345441441)) (lf 3244369)) (node (node (lf 87046201075363972919820304) (lf 1117012562409111576) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 130306155323589) (lf 954875278705459276) (lf 130306155323589) (lf 130306155323589)) (node (lf 13355938164705535475786) (lf 1044949472692011028) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3506557))) (node (node (node (lf 581639) (lf 1026920779659116598) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 819749697698054188) (lf 7449485359) (lf 7449485359)) (node (lf 121510599237781) (lf 127555160940592) (lf 121510599237781) (lf 121510599237781)) (lf 136905775325369)) (node (node (lf 10805715081) (lf 1117009264881107028) (lf 10805715081) (lf 10805715081)) (node (lf 11732417495893667069982) (lf 1026920777310076982) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510321693) (lf 882796795557085222) (lf 6510321693) (lf 6510321693)) (lf 3522845)) (node (node (lf 85835946946058649289785356) (lf 94565516541976) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8412670172895966150788) (lf 1026926275271098432) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789603) (lf 127558248104030) (lf 15369789603) (lf 15369789603)) (lf 3342687)) (node (node (lf 3422871587) (lf 7084324429206577840156) (lf 3422871587) (lf 3422871587)) (node (lf 7449747535) (lf 112157703094348) (lf 7449747535) (lf 7449747535)) (node (lf 15906676941) (lf 936849888300892192) (lf 15906676941) (lf 15906676941)) (lf 9060614155))) (node (node (node (lf 1663115) (lf 1026926274868150283) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 1026915279751938092) (lf 1450033) (lf 1450033)) (node (lf 16577667223) (lf 1071933686255829004) (lf 16577667223) (lf 16577667223)) (lf 17181802716)) (node (node (lf 945840594210685075) (lf 1035951066443415563) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 106115691389089) (lf 8486484158687564480566) (lf 106115691389089) (lf 106115691389089)) (node (lf 6376087631) (lf 1071950178930245674) (lf 6376087631) (lf 6376087631)) (lf 3375405)) (node (node (lf 2214846487) (lf 1008911876090232856) (lf 2214846487) (lf 2214846487)) (node (lf 1477229061658452036) (lf 1008922871206674504) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 15906676933) (lf 828750301761896460) (lf 15906676933) (lf 15906676933)) (lf 3457383)) (node (node (lf 1368103) (lf 8043645193033766928412) (lf 1368103) (lf 1368103)) (node (lf 16040845519) (lf 9150611997831264501844) (lf 16040845519) (lf 16040845519)) (node (lf 16040706222) (lf 127555698245674) (lf 16040706222) (lf 16040706222)) (lf 125353386082328)))) (node (node (node (node (lf 1597573) (lf 1035913683047514123) (lf 1597573) (lf 1597573)) (node (lf 11611234467) (lf 918820093407363100) (lf 11611234467) (lf 11611234467)) (node (lf 123159329751184) (lf 1117012562409291866) (lf 123159329751184) (lf 123159329751184)) (node (lf 2023635) (lf 127557308973136) (lf 2023635) (lf 2023635))) (node (node (lf 647185) (lf 126452897726536) (lf 647185) (lf 647185)) (node (lf 11437512780695877238806) (lf 8412697176895033917484) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769369) (lf 792716006916489238) (lf 66526963769369) (lf 66526963769369)) (lf 3178765)) (node (node (lf 10256524826167014998022) (lf 1117019160754192486) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 13624729795) (lf 105560633049152) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212113) (lf 972881982244192318) (lf 123710025212113) (lf 123710025212113)) (lf 3211591)) (node (node (lf 35736342749213) (lf 112157702848536) (lf 35736342749213) (lf 35736342749213)) (node (lf 100344827885064449117683724) (lf 1117018059967332424) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8781695141208057757862) (lf 1044942875085275148) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424633))) (node (node (node (lf 10000343173) (lf 1035922479140667403) (lf 10000343173) (lf 10000343173)) (node (lf 11611234445) (lf 1008892085552283676) (lf 11611234445) (lf 11611234445)) (node (lf 46734814781461) (lf 81372988219412) (lf 46734814781461) (lf 46734814781461)) (lf 2023655)) (node (node (lf 7600842271574581133446) (lf 112159246647372) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1556650) (lf 1116987273641852972) (lf 1556650) (lf 1556650)) (node (lf 120410684874907) (lf 127553684701210) (lf 120410684874907) (lf 120410684874907)) (lf 3211543)) (node (node (lf 14698127515) (lf 1035913683047514136) (lf 14698127515) (lf 14698127515)) (node (lf 97926681115941660810297348) (lf 8265123235300205346880) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9445746397716005191840) (lf 936859782294929482) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3424597)) (node (node (lf 106113677893777) (lf 123152819290136) (lf 106113677893777) (lf 106113677893777)) (node (lf 121509793800333) (lf 8486484170782192386124) (lf 121509793800333) (lf 121509793800333)) (node (lf 13355938164155175485482) (lf 828759098526138390) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3408255))) (node (node (node (lf 1630343) (lf 100064618741814) (lf 1630343) (lf 1630343)) (node (lf 7449468967) (lf 7822284272944942678060) (lf 7449468967) (lf 7449468967)) (node (lf 990910679573217428) (lf 693631317556019212) (lf 990910679573217428) (lf 990910679573217428)) (lf 136904835801273)) (node (node (lf 14027071633) (lf 1026940568519524363) (lf 14027071633) (lf 14027071633)) (node (lf 12819292335) (lf 1116992771199664182) (lf 12819292335) (lf 12819292335)) (node (lf 15101305051) (lf 972868788104658982) (lf 15101305051) (lf 15101305051)) (lf 3277089)) (node (node (lf 85837127663780156267462668) (lf 918834384642424856) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027628456416746422278) (lf 105560633327680) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1876069) (lf 7674512144379207122956) (lf 1876069) (lf 1876069)) (lf 3490145)) (node (node (lf 1859747) (lf 8264916049926136627228) (lf 1859747) (lf 1859747)) (node (lf 6375989319) (lf 8412697198885266473044) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 7969849211738563002400) (lf 1957999) (lf 1957999)) (lf 94560952975371))) (node (node (node (lf 81000833945388945089052676) (lf 105562445267008) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62126769446957) (lf 1116987273641525292) (lf 62126769446957) (lf 62126769446957)) (node (lf 16577519767) (lf 747678911131074580) (lf 16577519767) (lf 16577519767)) (lf 210014640652350)) (node (node (lf 10182728842672787832836) (lf 1117015861950873696) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 106115288670369) (lf 8412724203990356328502) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025195679) (lf 891809492369981488) (lf 123710025195679) (lf 123710025195679)) (lf 3506477)) (node (node (lf 4228112411) (lf 105560632983576) (lf 4228112411) (lf 4228112411)) (node (lf 99740291233317385788735498) (lf 116555749425224) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 65427854647335) (lf 7453232280287582666764) (lf 65427854647335) (lf 65427854647335)) (lf 3457387)) (node (node (lf 6912663591) (lf 864776897476165660) (lf 6912663591) (lf 6912663591)) (node (lf 62127843434569) (lf 116555749605460) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856716849) (lf 7969930282029413957674) (lf 62129856716849) (lf 62129856716849)) (lf 7113736203))))) (node (node (node (node (node (lf 548869) (lf 136347495104523) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 981870486714122268) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53331750363153) (lf 1008926170815397978) (lf 53331750363153) (lf 53331750363153)) (node (lf 1657386792527724592) (lf 1044939578966261808) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 95118293049477) (lf 112159246352456) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318457409680) (lf 8486421102795223040044) (lf 97318457409680) (lf 97318457409680)) (node (lf 1108007568620961942) (lf 882786899952435220) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 17248821441)) (node (node (lf 10537312403) (lf 125351439925259) (lf 10537312403) (lf 10537312403)) (node (lf 1153027620231053472) (lf 9150620988537844842550) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 53332690051161) (lf 127555161096240) (lf 53332690051161) (lf 53332690051161)) (lf 3309887)) (node (node (lf 10805829783) (lf 123151745351704) (lf 10805829783) (lf 10805829783)) (node (lf 927853687049044106) (lf 119853881704520) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 128108608643271) (lf 7674611223571009454092) (lf 128108608643271) (lf 128108608643271)) (lf 3375473))) (node (node (node (lf 1335435) (lf 819749693805658123) (lf 1335435) (lf 1335435)) (node (lf 26941055131661) (lf 8486457122796149047324) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107586627) (lf 123152819372128) (lf 6107586627) (lf 6107586627)) (node (lf 958549) (lf 7969876249829001691198) (lf 958549) (lf 958549))) (node (node (lf 1433745) (lf 9329000520) (lf 1433745) (lf 1433745)) (node (lf 855785096552431766) (lf 8412724198492798189612) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 136904298930389) (lf 909809597228335126) (lf 136904298930389) (lf 136904298930389)) (lf 3162383)) (node (node (lf 819742003734659206) (lf 136348502524016) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8338874188302428700867) (lf 8412634137495366893632) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025113761) (lf 936856483760046148) (lf 123710025113761) (lf 123710025113761)) (lf 3195211)) (node (node (lf 35736342732817) (lf 116555346771992) (lf 35736342732817) (lf 35736342732817)) (node (lf 130306155323595) (lf 136347495776328) (lf 130306155323595) (lf 130306155323595)) (node (lf 136355080093924) (lf 1044946173620207628) (lf 136355080093924) (lf 136355080093924)) (lf 3187075))) (node (node (node (lf 13221601413) (lf 100060390408199) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577741) (lf 85769424027676) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726246480931749908) (lf 792721503199559712) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 206716307161204)) (node (node (lf 3288604689) (lf 1035944471588290644) (lf 3288604689) (lf 3288604689)) (node (lf 4362575901) (lf 864791191127326774) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 936836692550746144) (lf 1810525) (lf 1810525)) (lf 3522841)) (node (node (lf 18143888236565) (lf 94562832187416) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747289221) (lf 9150566950839874437184) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913040483) (lf 972891877848842320) (lf 6913040483) (lf 6913040483)) (lf 3391835)) (node (node (lf 1008894837821505680) (lf 126450951569432) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8707854109071898132620) (lf 8486511192379956658252) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315742765) (lf 828759098794573850) (lf 7315742765) (lf 7315742765)) (lf 9059893259))) (node (node (node (lf 106507) (lf 105562444988480) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 864785693569187884) (lf 16040468655) (lf 16040468655)) (node (lf 14564352199) (lf 882782501905924108) (lf 14564352199) (lf 14564352199)) (lf 893021)) (node (node (lf 1812127763) (lf 119854284357643) (lf 1812127763) (lf 1812127763)) (node (lf 35738356260897) (lf 8043735279319965663286) (lf 35738356260897) (lf 35738356260897)) (node (lf 15101305037) (lf 101166479376426) (lf 15101305037) (lf 15101305037)) (lf 3408169)) (node (node (lf 121506572230797) (lf 100062672109592) (lf 121506572230797) (lf 121506572230797)) (node (lf 1035941177349128326) (lf 1008918473160097864) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108474425541) (lf 7010456379322219577356) (lf 128108474425541) (lf 128108474425541)) (lf 3424613)) (node (node (lf 15369347235) (lf 8043600157037493141532) (lf 15369347235) (lf 15369347235)) (node (lf 14966989007) (lf 8412724220483030745172) (lf 14966989007) (lf 14966989007)) (node (lf 7584210991) (lf 1044949473497317408) (lf 7584210991) (lf 7584210991)) (lf 112155286503435)))) (node (node (node (node (lf 286739) (lf 85770967253020) (lf 286739) (lf 286739)) (node (lf 2424880) (lf 85769021095964) (lf 2424880) (lf 2424880)) (node (lf 101553901350691461298487312) (lf 1026940569324912730) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974947) (lf 1071984266475061296) (lf 974947) (lf 974947))) (node (node (lf 6346382602072256233604) (lf 119855827861576) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1507476) (lf 8043735273822407524396) (lf 1507476) (lf 1507476)) (node (lf 66526963769429) (lf 972858892500008980) (lf 66526963769429) (lf 66526963769429)) (lf 3252619)) (node (node (lf 117108525670533) (lf 125353654616164) (lf 117108525670533) (lf 117108525670533)) (node (lf 5033746499) (lf 918839882200711232) (lf 5033746499) (lf 5033746499)) (node (lf 53332555800609) (lf 108864000294982) (lf 53332555800609) (lf 53332555800609)) (lf 3440961)) (node (node (lf 12819095707) (lf 7516782616) (lf 12819095707) (lf 12819095707)) (node (lf 1679437) (lf 1035951066443415624) (lf 1679437) (lf 1679437)) (node (lf 131407143526599) (lf 8781442889593360089100) (lf 131407143526599) (lf 131407143526599)) (lf 3482023))) (node (node (node (lf 1597603) (lf 94567060275244) (lf 1597603) (lf 1597603)) (node (lf 11068532859376786292748) (lf 8265123215508996046876) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14295916691) (lf 9150621013826612281444) (lf 14295916691) (lf 14295916691)) (node (lf 8121147447) (lf 8191264204709729747014) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695883) (lf 136348502523976) (lf 1695883) (lf 1695883)) (node (lf 1107989974220062870) (lf 1026915280154820652) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 52232909840411) (lf 127553416265750) (lf 52232909840411) (lf 52232909840411)) (lf 3293455)) (node (node (lf 48930482233365) (lf 864776894657298456) (lf 48930482233365) (lf 48930482233365)) (node (lf 46734412161093) (lf 8043735284817523802176) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890896033) (lf 1071964472581406788) (lf 123709890896033) (lf 123709890896033)) (lf 3457357)) (node (node (lf 53330676293657) (lf 1026940568519524376) (lf 53330676293657) (lf 53330676293657)) (node (lf 112713566560397) (lf 8412670172889455689804) (lf 112713566560397) (lf 112713566560397)) (node (lf 16644907238) (lf 7453367392674450538516) (lf 16644907238) (lf 16644907238)) (lf 3416479))) (node (node (node (lf 1105927) (lf 954863185621057590) (lf 1105927) (lf 1105927)) (node (lf 3288719403) (lf 8043600165833586163756) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530389) (lf 101166881873968) (lf 119311307530389) (lf 119311307530389)) (lf 141303956299961)) (node (node (lf 10805715085) (lf 116557561544788) (lf 10805715085) (lf 10805715085)) (node (lf 4362592311) (lf 954863182198407222) (lf 4362592311) (lf 4362592311)) (node (lf 6241869853) (lf 765703205245239334) (lf 6241869853) (lf 6241869853)) (lf 3440925)) (node (node (lf 33537319477269) (lf 1008900880973791256) (lf 33537319477269) (lf 33537319477269)) (node (lf 954875284410613892) (lf 1008911877164236864) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7181492323) (lf 999917873659625560) (lf 7181492323) (lf 7181492323)) (lf 3539291)) (node (node (lf 1008911880453062800) (lf 136347495776280) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5436465227) (lf 1026932872340865100) (lf 5436465227) (lf 5436465227)) (node (lf 7315693645) (lf 882806692772347936) (lf 7315693645) (lf 7315693645)) (lf 125353386082315))) (node (node (node (lf 1155211) (lf 981890277923356683) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 954857684640268332) (lf 12819226791) (lf 12819226791)) (node (lf 14967054487) (lf 972854494453497868) (lf 14967054487) (lf 14967054487)) (lf 2105581)) (node (node (lf 10403111059) (lf 1117012563684425818) (lf 10403111059) (lf 10403111059)) (node (lf 1441187619047604256) (lf 9150539923744552026166) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832738461) (lf 972870987127914538) (lf 14832738461) (lf 14832738461)) (lf 3244331)) (node (node (lf 990879889489084556) (lf 918839882200645656) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 48933703852101) (lf 112157702848584) (lf 48933703852101) (lf 48933703852101)) (node (lf 130307766132933) (lf 1044919785340747788) (lf 130307766132933) (lf 130307766132933)) (lf 3359079)) (node (node (lf 15369347205) (lf 864776895194464284) (lf 15369347205) (lf 15369347205)) (node (lf 16040714443) (lf 9150593983432754987092) (lf 16040714443) (lf 16040714443)) (node (lf 110620845065368920025317422) (lf 1044946175365038118) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 119852807421963)))) (node (node (node (node (lf 1138821) (lf 1008892087498440732) (lf 1138821) (lf 1138821)) (node (lf 10994736874783114616842) (lf 8043699236229295472668) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1008921229322190992) (lf 9150621008329054142554) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 679987) (lf 127556637884486) (lf 679987) (lf 679987))) (node (node (lf 7527046286980775231620) (lf 125353386082376) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65424633159703) (lf 954857686519414828) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426865689) (lf 720658412878430230) (lf 66526426865689) (lf 66526426865689)) (lf 3482023)) (node (node (lf 1237015) (lf 126451354222603) (lf 1237015) (lf 1237015)) (node (lf 13624713411) (lf 1026926274868215872) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738600452128) (lf 15570763912) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3547567)) (node (node (lf 14966841503) (lf 1008918473160097816) (lf 14966841503) (lf 14966841503)) (node (lf 44535388872717) (lf 1035953265466703944) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805189808295) (lf 7453340366678639755276) (lf 135805189808295) (lf 135805189808295)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 1008900883591462956) (lf 4630618117) (lf 4630618117)) (node (lf 11879686315) (lf 9150566931048665137180) (lf 11879686315) (lf 11879686315)) (node (lf 14698569923) (lf 1117019159479009382) (lf 14698569923) (lf 14698569923)) (node (lf 16712130791) (lf 8191291228506517274698) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433759) (lf 1026932874287022156) (lf 1433759) (lf 1433759)) (node (lf 16711688377) (lf 9150620983040286703660) (lf 16711688377) (lf 16711688377)) (node (lf 12765561280206010400794) (lf 882790198487318554) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3227925)) (node (node (lf 10671595675) (lf 981870486713761816) (lf 10671595675) (lf 10671595675)) (node (lf 55531042086981) (lf 954868681233039424) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345375905) (lf 999907978054975558) (lf 141302345375905) (lf 141302345375905)) (lf 3342673)) (node (node (lf 87046201075363972919787536) (lf 1026943867054456856) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 114912724033677) (lf 9150539935839179931724) (lf 114912724033677) (lf 114912724033677)) (node (lf 13355938164705535475754) (lf 828750302432985110) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3539325))) (node (node (node (lf 1122439) (lf 1035927976698888203) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 9150404810258172526636) (lf 3154468903) (lf 3154468903)) (node (lf 119311307415701) (lf 1071953476190060592) (lf 119311307415701) (lf 119311307415701)) (lf 141303956185305)) (node (node (lf 11879456905) (lf 1117009263874179083) (lf 11879456905) (lf 11879456905)) (node (lf 12953575607) (lf 1035927976699035702) (lf 12953575607) (lf 12953575607)) (node (lf 6241820749) (lf 891803994811842598) (lf 6241820749) (lf 6241820749)) (lf 3178785)) (node (node (lf 85837127537679366701088780) (lf 1116987273641295896) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1026937276964839556) (lf 1026926275673751616) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15504007363) (lf 130857454076014) (lf 15504007363) (lf 15504007363)) (lf 3375457)) (node (node (lf 6644097059) (lf 774704902646890524) (lf 6644097059) (lf 6644097059)) (node (lf 5302214727) (lf 1117004865827848268) (lf 5302214727) (lf 5302214727)) (node (lf 15906676909) (lf 972878685319921696) (lf 15906676909) (lf 15906676909)) (lf 136348502523915))) (node (node (node (lf 1155085) (lf 1026926277485690944) (lf 1155085) (lf 1155085)) (node (lf 7583703087) (lf 1035922479140896812) (lf 7583703087) (lf 7583703087)) (node (lf 14967005383) (lf 675621317093015572) (lf 14967005383) (lf 14967005383)) (lf 7986733119)) (node (node (lf 1220629) (lf 123152416636939) (lf 1220629) (lf 1220629)) (node (lf 141300197744825) (lf 981884781439172662) (lf 141300197744825) (lf 141300197744825)) (node (lf 12913153249393756454942) (lf 101166882029616) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391789)) (node (node (lf 4228128799) (lf 1026926274868150296) (lf 4228128799) (lf 4228128799)) (node (lf 1663051) (lf 1026937269984591944) (lf 1663051) (lf 1663051)) (node (lf 1062977070778040516) (lf 7453205258689818394636) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3359083)) (node (node (lf 3691307043) (lf 8265006121918684200988) (lf 3691307043) (lf 3691307043)) (node (lf 8781650092566125297862) (lf 1035944469642133588) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131407076245678) (lf 7969903260431649685546) (lf 131407076245678) (lf 131407076245678)) (lf 126452897726488)))) (node (node (node (node (lf 1204359) (lf 85769020735499) (lf 1204359) (lf 1204359)) (node (lf 11745452195) (lf 9150503880653881835548) (lf 11745452195) (lf 11745452195)) (node (lf 123159329734800) (lf 1026943867457142880) (lf 123159329734800) (lf 123159329734800)) (node (lf 1859795) (lf 1071971072872398928) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723245044590002182) (lf 126450682888203) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015777091751) (lf 8486484153190006341676) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426767385) (lf 101165137199126) (lf 66526426767385) (lf 66526426767385)) (lf 3195149)) (node (node (lf 10256632915856606773254) (lf 9060614250) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14161600707) (lf 1116998268757803072) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179345) (lf 127556100620350) (lf 123710025179345) (lf 123710025179345)) (lf 3227975)) (node (node (lf 35736342749209) (lf 1117004865827602456) (lf 35736342749209) (lf 35736342749209)) (node (lf 100344827939109294114947084) (lf 126450951569480) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9076843046387410583718) (lf 7453376395475658784780) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3449251))) (node (node (node (lf 1122437) (lf 94565113888779) (lf 1122437) (lf 1122437)) (node (lf 15906218155) (lf 1008892085954936860) (lf 15906218155) (lf 15906218155)) (node (lf 48933972254741) (lf 82472499847190) (lf 48933972254741) (lf 48933972254741)) (lf 16577781943)) (node (node (lf 1187857) (lf 112157702848523) (lf 1187857) (lf 1187857)) (node (lf 1556634) (lf 864791188845625398) (lf 1556634) (lf 1556634)) (node (lf 999920078253867210) (lf 792721504474628128) (lf 999920078253867210) (lf 999920078253867210)) (lf 3227927)) (node (node (lf 10671579283) (lf 85769020735512) (lf 10671579283) (lf 10671579283)) (node (lf 117111747289283) (lf 8412697187890150195264) (lf 117111747289283) (lf 117111747289283)) (node (lf 9445746397716005126304) (lf 972888579313958986) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3473749)) (node (node (lf 123705863938193) (lf 1117015860944044056) (lf 123705863938193) (lf 123705863938193)) (node (lf 130305886822541) (lf 981896876067078220) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 7453367393773962166294) (lf 1941613) (lf 1941613)) (lf 3441023))) (node (node (node (lf 79174032212100) (lf 100063074762763) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449600047) (lf 8043645201829859950636) (lf 7449600047) (lf 7449600047)) (node (lf 972894631594852500) (lf 720652915320291340) (lf 972894631594852500) (lf 972894631594852500)) (lf 1153058410315186392)) (node (node (lf 14027202705) (lf 1035947767908483083) (lf 14027202705) (lf 14027202705)) (node (lf 12819292319) (lf 7822338321638029361206) (lf 12819292319) (lf 12819292319)) (node (lf 14832853205) (lf 999890385868931110) (lf 14832853205) (lf 14832853205)) (lf 3211559)) (node (node (lf 88521223397525) (lf 954863182198259736) (lf 88521223397525) (lf 88521223397525)) (node (lf 12027736546106405347334) (lf 1116998268758081600) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13134604257418382426180) (lf 6272568601973985820684) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3514795)) (node (node (lf 11476983971) (lf 774704904928591900) (lf 11476983971) (lf 11476983971)) (node (lf 7449731143) (lf 8486484175180238897236) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929895) (lf 7969876233336327274528) (lf 62129856929895) (lf 62129856929895)) (lf 100059182202891))) (node (node (node (lf 81000834017446539126980612) (lf 105560632983563) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583834161) (lf 7822338316140471222316) (lf 7583834161) (lf 7583834161)) (node (lf 1108007568621060294) (lf 765693309640589332) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 210014640521278)) (node (node (lf 83418980732527781374738436) (lf 1117015860944044043) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 141300197695665) (lf 1008906379203444790) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101321423) (lf 909823890879496240) (lf 15101321423) (lf 15101321423)) (lf 3522861)) (node (node (lf 4228112407) (lf 1116998268757737496) (lf 4228112407) (lf 4228112407)) (node (lf 113813212455107) (lf 1117009263874179144) (lf 113813212455107) (lf 113813212455107)) (node (lf 13208400242012121219142) (lf 828755799320117260) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3506539)) (node (node (lf 88859811120685952352403462) (lf 864776897878818844) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 53331750395977) (lf 1117009263874359380) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722499121) (lf 855785096081817648) (lf 62129722499121) (lf 62129722499121)) (lf 9329000472))))) (node (node (node (node (node (lf 155659) (lf 774704900767711243) (lf 155659) (lf 155659)) (node (lf 1035927981061849222) (lf 1008892084880998428) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62128917192721) (lf 9150593986731289870426) (lf 62128917192721) (lf 62128917192721)) (node (lf 974965) (lf 7969903263730184568880) (lf 974965) (lf 974965))) (node (node (lf 112710479093893) (lf 112155286896651) (lf 112710479093893) (lf 112710479093893)) (node (lf 105564995960976) (lf 918828889097732140) (lf 105564995960976) (lf 105564995960976)) (node (lf 1108007568218308758) (lf 891794099207192596) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 141303889002688)) (node (node (lf 117108525670547) (lf 125353654567012) (lf 117108525670547) (lf 117108525670547)) (node (lf 1153027619828400288) (lf 100063075188790) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 53332690051105) (lf 1071953477465129008) (lf 53332690051105) (lf 53332690051105)) (lf 3350935)) (node (node (lf 12819112095) (lf 125351037042712) (lf 12819112095) (lf 12819112095)) (node (lf 981897982156300426) (lf 119854284357704) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 128108608643239) (lf 7969759128750899150860) (lf 128108608643239) (lf 128108608643239)) (lf 3408241))) (node (node (node (lf 1597579) (lf 819749699509993516) (lf 1597579) (lf 1597579)) (node (lf 33538124898317) (lf 954848890023739420) (lf 33538124898317) (lf 33538124898317)) (node (lf 1745107) (lf 1117015860944126048) (lf 1745107) (lf 1745107)) (node (lf 2023543) (lf 7969903274725300846660) (lf 2023543) (lf 2023543))) (node (node (lf 1695889) (lf 9060614216) (lf 1695889) (lf 1695889)) (node (lf 1107989974287311014) (lf 1008900881645305900) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 136354476007636) (lf 936831194992607254) (lf 136354476007636) (lf 136354476007636)) (lf 3211535)) (node (node (lf 18143619768341) (lf 136347495825419) (lf 18143619768341) (lf 18143619768341)) (node (lf 1613893) (lf 918839884214009920) (lf 1613893) (lf 1613893)) (node (lf 141302345490593) (lf 972885280779075652) (lf 141302345490593) (lf 141302345490593)) (lf 3375437)) (node (node (lf 53330676293661) (lf 116555749425176) (lf 53330676293661) (lf 53330676293661)) (node (lf 114912724082829) (lf 136347495825480) (lf 114912724082829) (lf 114912724082829)) (node (lf 136355080093924) (lf 8781559983183671934988) (lf 136355080093924) (lf 136355080093924)) (lf 3219847))) (node (node (node (lf 1220741) (lf 100064618414134) (lf 1220741) (lf 1220741)) (node (lf 15906218125) (lf 7084369473998944649260) (lf 15906218125) (lf 15906218125)) (node (lf 102762974726248130400518164) (lf 101165808132128) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1693419988264583256)) (node (node (lf 5436088337) (lf 1035944469373550603) (lf 5436088337) (lf 5436088337)) (node (lf 4094009373) (lf 864791191529979958) (lf 4094009373) (lf 4094009373)) (node (lf 6510321755) (lf 972865489569775648) (lf 6510321755) (lf 6510321755)) (lf 3244315)) (node (node (lf 18143888236557) (lf 918828887084204056) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311429) (lf 8412724209487914467392) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181475939) (lf 999913475613114448) (lf 7181475939) (lf 7181475939)) (lf 3440987)) (node (node (lf 1008911880453079196) (lf 126451354222616) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8707854107422429315212) (lf 1008918473831350348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194661) (lf 8781559990880253329434) (lf 7584194661) (lf 7584194661)) (lf 100064618266635))) (node (node (node (lf 221195) (lf 918839882200645643) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 864785693971841068) (lf 11745452199) (lf 11745452199)) (node (lf 14564352151) (lf 891789701160681484) (lf 14564352151) (lf 14564352151)) (lf 892989)) (node (node (lf 10134659219) (lf 119856096477274) (lf 10134659219) (lf 10134659219)) (node (lf 35738356162593) (lf 8265096208204882935862) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101304989) (lf 891806193835098154) (lf 15101304989) (lf 15101304989)) (lf 3424553)) (node (node (lf 88521223348365) (lf 100063074762776) (lf 88521223348365) (lf 88521223348365)) (node (lf 44535120453701) (lf 1026932871938015304) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241507) (lf 7453178237092054122508) (lf 15638241507) (lf 15638241507)) (lf 3457381)) (node (node (lf 1876131) (lf 8264961085922410414108) (lf 1876131) (lf 1876131)) (node (lf 16040730831) (lf 8486511196778003169364) (lf 16040730831) (lf 16040730831)) (node (lf 7449960551) (lf 828759099599880230) (lf 7449960551) (lf 7449960551)) (lf 116557292929048)))) (node (node (node (node (lf 548883) (lf 918820090991050763) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 85769423749148) (lf 1400875) (lf 1400875)) (node (lf 123709085573325) (lf 9150612001129799385178) (lf 123709085573325) (lf 123709085573325)) (node (lf 974931) (lf 909834889216999492) (lf 974931) (lf 974931))) (node (node (lf 7526974222789667537028) (lf 123154362794056) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1499191) (lf 8265096202707324796972) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 999880490264281108) (lf 53332287332377) (lf 53332287332377)) (lf 3260675)) (node (node (lf 14295474325) (lf 1117018059967332363) (lf 14295474325) (lf 14295474325)) (node (lf 5570617411) (lf 954868679756546112) (lf 5570617411) (lf 5570617411)) (node (lf 53332287299617) (lf 114361558433872) (lf 53332287299617) (lf 53332287299617)) (lf 3473729)) (node (node (lf 14966579355) (lf 136347495497752) (lf 14966579355) (lf 14966579355)) (node (lf 44535388921925) (lf 123152416637000) (lf 44535388921925) (lf 44535388921925)) (node (lf 127008828350631) (lf 882806691430170636) (lf 127008828350631) (lf 127008828350631)) (lf 3506545))) (node (node (node (lf 7158066364012550996100) (lf 94562832187403) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651596) (lf 8412697168098940895260) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1794259) (lf 125351842627684) (lf 1794259) (lf 1794259)) (node (lf 974951) (lf 8781560015069509140550) (lf 974951) (lf 974951))) (node (node (lf 1302663) (lf 954875280248963148) (lf 1302663) (lf 1302663)) (node (lf 12953526455) (lf 1026915280557473836) (lf 12953526455) (lf 12953526455)) (node (lf 12765570287955625001034) (lf 1071939183813967894) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3326223)) (node (node (lf 1261056276323049492) (lf 85766739034136) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 55530505183301) (lf 8265096213702441074752) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345441489) (lf 909835985507401798) (lf 141302345441489) (lf 141302345441489)) (lf 3490125)) (node (node (lf 87045020344130017658339344) (lf 119853881704472) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 130305886871693) (lf 8486457149184428113996) (lf 130305886871693) (lf 130305886871693)) (node (lf 16644907236) (lf 7674728321559367811092) (lf 16644907236) (lf 16644907236)) (lf 3441021))) (node (node (node (lf 188423) (lf 1008906381149601846) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 8412535047308448284716) (lf 3288719399) (lf 3288719399)) (node (lf 117112149942421) (lf 855780694075883568) (lf 117112149942421) (lf 117112149942421)) (lf 136905775456473)) (node (node (lf 11879456909) (lf 116557293158484) (lf 11879456909) (lf 11879456909)) (node (lf 4228309039) (lf 981884780365283382) (lf 4228309039) (lf 4228309039)) (node (lf 6510321749) (lf 792724803009511462) (lf 6510321749) (lf 6510321749)) (lf 3473693)) (node (node (lf 51129505521685) (lf 1026915279751708696) (lf 51129505521685) (lf 51129505521685)) (node (lf 1026932878448541828) (lf 9150593972437638709312) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15504023779) (lf 127557845450840) (lf 15504023779) (lf 15504023779)) (lf 3277151)) (node (node (lf 1335331) (lf 136347495825432) (lf 1335331) (lf 1335331)) (node (lf 5436465223) (lf 9150611993433217990732) (lf 5436465223) (lf 5436465223)) (node (lf 7315693613) (lf 891813892027105312) (lf 7315693613) (lf 7315693613)) (lf 126452897726475))) (node (node (node (lf 1269899) (lf 981890281211904064) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 981879282807144492) (lf 16040452263) (lf 16040452263)) (node (lf 16577667271) (lf 999876092217769996) (lf 16577667271) (lf 16577667271)) (lf 2105565)) (node (node (lf 14161207443) (lf 1026943869403299936) (lf 14161207443) (lf 14161207443)) (node (lf 1441187618913386528) (lf 8265123229802647207990) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1826911) (lf 999892584892186666) (lf 1826911) (lf 1826911)) (lf 3309867)) (node (node (lf 990878240020267148) (lf 954868679756480536) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12101460473106039095364) (lf 1117004865827602504) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906709733) (lf 8781343810401557757964) (lf 15906709733) (lf 15906709733)) (lf 3408231)) (node (node (lf 1876101) (lf 7527136358968959959068) (lf 1876101) (lf 1876101)) (node (lf 14966972615) (lf 1026937270387376212) (lf 14966972615) (lf 14966972615)) (node (lf 16040902862) (lf 1044949473899970598) (lf 16040902862) (lf 16040902862)) (lf 123154362794008)))) (node (node (node (node (lf 1204357) (lf 1008892084880637963) (lf 1204357) (lf 1204357)) (node (lf 10994736874783047434250) (lf 8265060165114212745244) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912791199888) (lf 119854284488794) (lf 114912791199888) (lf 114912791199888)) (node (lf 13651122103079349665842) (lf 936859785516154954) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 139275) (lf 125351037042699) (lf 139275) (lf 139275)) (node (lf 11437512784544503578662) (lf 9150539918246993887276) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769417) (lf 747680010642702358) (lf 66526963769417) (lf 66526963769417)) (lf 3514795)) (node (node (lf 30238247673875) (lf 1117019160485757030) (lf 30238247673875) (lf 30238247673875)) (node (lf 14161584323) (lf 1035933474257174592) (lf 14161584323) (lf 14161584323)) (node (lf 12986944727638820388896) (lf 130854232850542) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3195205)) (node (node (lf 8191210140627843104918) (lf 1026932871938015256) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 100344827939109294114947140) (lf 125351439925320) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076870068535266394310) (lf 7453367388276404027404) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375481))) (node (node (node (lf 4630683653) (lf 1008900880973791243) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 8412724189696705167388) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 1117019159479058534) (lf 14698569875) (lf 14698569875)) (node (lf 2040055) (lf 1071984268622544976) (lf 2040055) (lf 2040055))) (node (node (lf 1695903) (lf 1035940071326973963) (lf 1695903) (lf 1695903)) (node (lf 136352328261814) (lf 94565517049900) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066907) (lf 891797397742075930) (lf 122610245066907) (lf 122610245066907)) (lf 3277077)) (node (node (lf 10537361555) (lf 1008892084880637976) (lf 10537361555) (lf 10537361555)) (node (lf 55531042021381) (lf 954868681635692608) (lf 55531042021381) (lf 55531042021381)) (node (lf 9445746397716005191888) (lf 127556637491270) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3375445)) (node (node (lf 123705863954589) (lf 1035951066443415576) (lf 123705863954589) (lf 123705863954589)) (node (lf 121510062301325) (lf 8265123241897275113548) (lf 121510062301325) (lf 121510062301325)) (node (lf 13355938164705535279146) (lf 1044923084546768918) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3359103))) (node (node (node (lf 1237127) (lf 100062672109579) (lf 1237127) (lf 1237127)) (node (lf 7449468971) (lf 864785691287486508) (lf 7449468971) (lf 7449468971)) (node (lf 121510330671253) (lf 666609719791747084) (lf 121510330671253) (lf 121510330671253)) (lf 141303956185273)) (node (node (lf 14026940553) (lf 1008926169741606923) (lf 14026940553) (lf 14026940553)) (node (lf 12953575599) (lf 100062672257078) (lf 12953575599) (lf 12953575599)) (node (lf 6241820701) (lf 909818393321357350) (lf 6241820701) (lf 6241820701)) (lf 3211553)) (node (node (lf 85837127663781805736280084) (lf 864791188308672536) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 9150611986836148224064) (lf 1630279) (lf 1630279)) (node (lf 15504007331) (lf 7231790286609372577804) (lf 15504007331) (lf 15504007331)) (lf 3408225)) (node (node (lf 1368227) (lf 7822194192156302082076) (lf 1368227) (lf 1368227)) (node (lf 6375989323) (lf 1117004865827897420) (lf 6375989323) (lf 6375989323)) (node (lf 15906480301) (lf 999900283084193824) (lf 15906480301) (lf 15906480301)) (lf 85770966892568))) (node (node (node (lf 42334217805837) (lf 1035933474257109003) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362477613) (lf 94565114118188) (lf 4362477613) (lf 4362477613)) (node (lf 14161600663) (lf 693635715602530324) (lf 14161600663) (lf 14161600663)) (lf 7449862207)) (node (node (lf 46730922074131) (lf 123154362925152) (lf 46730922074131) (lf 46730922074131)) (node (lf 106115691323553) (lf 981884781841825846) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101321435) (lf 855780695350951984) (lf 15101321435) (lf 15101321435)) (lf 3440941)) (node (node (lf 6375612447) (lf 1035933474257109016) (lf 6375612447) (lf 6375612447)) (node (lf 58829979623499) (lf 1035944469373550664) (lf 58829979623499) (lf 58829979623499)) (node (lf 1892455) (lf 7969714092754625363980) (lf 1892455) (lf 1892455)) (lf 3391851)) (node (node (lf 3691372583) (lf 8412580074508629049372) (lf 3691372583) (lf 3691372583)) (node (lf 1712209) (lf 1035944470044786772) (lf 1712209) (lf 1712209)) (node (lf 131407076245678) (lf 8191264189316566958122) (lf 131407076245678) (lf 131407076245678)) (lf 126450682494987)))) (node (node (node (node (lf 1335431) (lf 85770967580700) (lf 1335431) (lf 1335431)) (node (lf 783720904639398026) (lf 8043735265026314502172) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1728595) (lf 1026943867859796064) (lf 1728595) (lf 1728595)) (node (lf 16510632146) (lf 999917876880851032) (lf 16510632146) (lf 16510632146))) (node (node (lf 1187979) (lf 126453166161992) (lf 1187979) (lf 1187979)) (node (lf 105015777091735) (lf 981879283881033772) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272277) (lf 855766401699790870) (lf 15101272277) (lf 15101272277)) (lf 3244301)) (node (node (lf 10671546515) (lf 7517061131) (lf 10671546515) (lf 10671546515)) (node (lf 15235342531) (lf 7822338327135587500096) (lf 15235342531) (lf 15235342531)) (node (lf 141302345490649) (lf 1071961174046523454) (lf 141302345490649) (lf 141302345490649)) (lf 3342663)) (node (node (lf 53328528793625) (lf 981901273039798296) (lf 53328528793625) (lf 53328528793625)) (node (lf 100344827939107644646129676) (lf 126451354222664) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9076870068535266164902) (lf 7674755338759085572108) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473785))) (node (node (node (lf 13221568645) (lf 94567329038380) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125901) (lf 9150593952646429409308) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726248130400632900) (lf 111059802169418) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2023607)) (node (node (lf 2214731789) (lf 1008922873824018516) (lf 2214731789) (lf 2214731789)) (node (lf 12752076954) (lf 7822284278442500816950) (lf 12752076954) (lf 12752076954)) (node (lf 999920078253867162) (lf 101165808287776) (lf 999920078253867162) (lf 999920078253867162)) (lf 3277079)) (node (node (lf 14698111123) (lf 85769423388696) (lf 14698111123) (lf 14698111123)) (node (lf 125907840311491) (lf 8486484164185122619456) (lf 125907840311491) (lf 125907840311491)) (node (lf 9445746397715736690848) (lf 999910177078231114) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3490133)) (node (node (lf 123708011454621) (lf 125351439925272) (lf 123708011454621) (lf 123708011454621)) (node (lf 8707854109071898132676) (lf 981896876469731404) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194667) (lf 1044942875756363798) (lf 7584194667) (lf 7584194667)) (lf 3473791))) (node (node (node (lf 79174032212100) (lf 1116992771199516683) (lf 79174032212100) (lf 79174032212100)) (node (lf 11879702699) (lf 8265006130714777223212) (lf 11879702699) (lf 11879702699)) (node (lf 990909030104334484) (lf 765688911594078220) (lf 990909030104334484) (lf 990909030104334484)) (lf 1153058410315186360)) (node (node (lf 7674638256168252833928) (lf 119853881704455) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 864796144030826654) (lf 8043699250522946633782) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832853197) (lf 127554490007590) (lf 14832853197) (lf 14832853197)) (lf 3227943)) (node (node (lf 88521223397517) (lf 981884780365135896) (lf 88521223397517) (lf 88521223397517)) (node (lf 12027736546106338197510) (lf 1116998268758130752) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1603345246266892386) (lf 7453160222693544607756) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3539297)) (node (node (lf 15235080355) (lf 774704905331245084) (lf 15235080355) (lf 15235080355)) (node (lf 7449862223) (lf 981901274113589332) (lf 7449862223) (lf 7449862223)) (node (lf 7584211051) (lf 1044942876427452448) (lf 7584211051) (lf 7584211051)) (lf 105557411430411))) (node (node (node (lf 95118293082253) (lf 105562445316160) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446929) (lf 8043699245025388494892) (lf 62126769446929) (lf 62126769446929)) (node (lf 999917878626533526) (lf 792714907404861460) (lf 999917878626533526) (lf 999917878626533526)) (lf 210014103650366)) (node (node (lf 10182981046451145187346) (lf 1035953267681312868) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 141300197695649) (lf 1026920777712959542) (lf 141300197695649) (lf 141300197695649)) (node (lf 15101321375) (lf 936845488643768368) (lf 15101321375) (lf 15101321375)) (lf 3424567)) (node (node (lf 6375596055) (lf 112155286896664) (lf 6375596055) (lf 6375596055)) (node (lf 120410416455883) (lf 1008926169741606984) (lf 120410416455883) (lf 120410416455883)) (node (lf 13208400242012121219110) (lf 7231889365801174908940) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539307)) (node (node (lf 127005875298467) (lf 9150449837458353291292) (lf 127005875298467) (lf 127005875298467)) (node (lf 62127843418185) (lf 1117009263874408532) (lf 62127843418185) (lf 62127843418185)) (node (lf 1657386792662171728) (lf 909828291610361904) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 9060614168))))))
set_option maxRecDepth 524288 in
private def p29624 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e343b9472d8f1a1cb2390c78d0e411d9e3c687668c2f1ee430b47758f721dd23b6c7b90ed91c1e38387828ea71c1c3a942c98f020b223a7c7810e9d1b6e3c086da8d131e9c34447178f4e1c5a335c7b50cd51eae3d9866a8f531eac33547938f5219aa381c7b10cd51c063d7866a8c2f1e4c30b42c98e060b22347c7010591004634780108d171a2c00846898d12004276bc4eb1dad1a5e31b86969d8301c47604e8581b63a121c1c073070502560368094812301b4048420380b2080a1c2c07307090e260398388840f0164103420580b2081210fc071043d0d9602d8364824b015c092408f80da023a046c06d0119024e03680929c9301bc724414180de05027b9c0d71e0d3a3601f8e8c9ee3174c3394f6f830a1b8602b86e09edb0ed420b46f98f1a1be27b5c2ff0ce6174c0f84f65819a01b4047808d038a3d940e14f698d0a39527b3c057030a04927b2c6851cad3d8e2b8834e9ec314ac7afc5330ce53d760c4852103893d6e21784c28ea3036c20b47058ea21c127acc0e3024e04627abc06f031e3d427aac18501753d4e0eb81f08d570ab415b409d8d56027202ec03900aa017201ec03d1d19035601e80d49e8b00447a280789ea303741f280ba9e8b3d1434f4f0f9e1e01f235bc7810d6d3d3e3c887150e260bba7a6cf3703693d2e17d81ca9c9f188472747258f4e1c927a4c07104be02ea1c3c073070d0e2e039838a82f705ec0338f488eef029c05c82848e3b1ddc3d687bb0cf11aa604e86a90f2a1c742bc835e9e930394149868c8e63029c143440b8e62102a7a3c26b0be51abe357809c9e8b1e543454f4388aa129a352c6a501393d06087845e9e7f028c05a82868d8f1af436346ef8ea21bba79ec0b908351c7e383871e9e1f3c3c04e46a78d4e027273ec09d081239f4352421180d2084279dcf2d04121ba43cf4f2d8c423cb279cc2c304ee0bba349c6930dcd3cde35e86d89e6b036414346a18dde1d443504f33819e09041404f1380da033c1208f128e6b1e6c38646918d221cd2798c6451e5f19ac3cc87ad0f551ba63c686e89e0b028c0578f048c8f188421084950992191a796c6290c893cae2d185989e531eec3a2c7ad0e893c9e13e82e88f371e743cd46ad8d5a0272792c0f505191ce63d687389e47127c22d4f21837e0c1278fc029002e07c278ec3e70be53c6e13885f29df3015c0c88ef89e3300f403046df8f2a1b7a08dc04f02350176065805c8d1b013c346469d8f4e1a7278bc7b70cf9398e3108ee90f6f19ac73187b69e2b392c3b04f1380860232375c7a70dd53c460df83069e1f1a943d2869a8d23027434886ae9e1b1aa404e4f0b8f2a1c72784c16703853c1e01e805e9e0b00ec02e4f0380e60f8405d4f019e02027235ec7950d793c063558ea102311a3604e86a90d1a1af408e46b98f4a1ae236ac6d503613bfe04e86a90d1a1af408d46e181ce049235fc6bf0f021b820d7c1af01f61b5c359c7a70d653a5e0398e969dfb1eec77dc7ad0eed3be614f81249def016413681d704053bd602c826d03ae08123c5c6010d2b1a543c54ef38c5219ec72686429c9f18a47274eb9892e100c75c4ef189d2116234bc4a10cc1077e0ef861e8c8f110439f86470d2e1e82777c4d30346144a776c08107913bae31586428d331e5c34c87b71dd318a433e4ee78c720ac43304ee58c721a0c15986609dc71c441754ee19d3200ba76fc7091dbb1a643db8ed49db709f45574ed983b2010c0f84ed7884e12847684ed58c6219f2769c42709d63b46087845a9d9f1444766c7390f5a1d5a349c6930e193b2e26f86729d930ac4146473b8f3a1cea3a1c7430f721b22763c7371d8b1ee43a14ec3837e150213fc4ed010206f40b641a984fe06a41774ec184ce087a75fc4e90ba60d0c1df4ebd894a1a0432e4ebb8cf217fc3db87b90f093ae63218511083b1e6c3ce87588827104c053841c9d6f005c015834c9d6b07641604eb3857a0b04758c07103b209a410f40d580aa035402e406180aa0182757c07307d20c6c1c54ead8b0a187a755c6810b5d3aa605180a70a013a9e05380b703893a961b58d369d47016c31d83649d431e0435f4e9f86ca16262c285890c3d3a7605680b3005d3a6e33587650f3a1eba74cc1db0c3d11fe31d847f00b60fa41b24e9787d60e2a74ac6370cb93a4e27283c49d23186430e84809d1f13c428a4e8d81a6017a745c0e702253a2627283c8839b028405781c8838f073405181c69d0f175c3394e858a4a3a0e1f2841a9d0316bc2d486350c3d017e02a805e9cff036417d82869cfb1e943984e7b84ca17d2242c4850c3611fa73cc5350a5a19ca28dc5230a3619ca73bc3e50836028c2804e75890211fc31d8e749cdf01cc18a8e6e9ceb0f8c739c05b06260d92738c3e50a0139be1d183e1070539b621884331cd139ae33582e90f561eb43854e6983de079c0174e678c5a126c3234e6589da19ca731c7b90f5139862e183770b6d397e31086450abe39763cc87638f5a1d8a72dc22b1cb319ac37c878d0f61395e2eb8e5589ca19ca729c4cb06ee12d2728c4c70961393e322867b1c9b1e5c725c7b90f6d392607881409c8f187430d859d0b2e09bc1014e458c4218b43234e43858a0b1c5334e4193fa0b0c4ef4e3f885610b40174e3d8b9609ec3024e3b84f6172c1154e3983f60822321c6210c85) (ReplayFast.packedGroup 6 0x19cc3ac866900ca03d403386cb02a6134c479868510ee06843fb4fff9f9e2442731c759099a132480d475981ea019c03287590cce398c0ad901e9cc7408436647599cc623743ac88f301ea4074812900710360b1443b86850ce6138c7ff5027892a1fda812ce6311ba03d4310806700d601943c987ab1d8a1b447dd815b2035407673188dd0eb223cc80e8914a0471c04810c79b1e59407e803881aa03b19c4336862900ce01ac03489110bbe16dc3bc877d1df61e6c3a58787203a12ca803ce6311ba03d40878fff918e1fdc24a90029cc7398c80f89149cc710bc803875911e6136c07a86291cc619cc3428877058a206c09d810f097e231c3fb84ef092a3ffa731c6210f561b4426d806700ca056c40d8ff70276398c27784bea03f19b4803875911e6136c314806b00d224442ef85b70ef21dec77d879b0f7e1e1c33c901d89de17fc32183f7091214da80dc81b021e231a802d0050881406648885b78bbe16da803c9110b7e24527fdc5c512213fde1658ff582760af27dec685037e0c0a3acd007118e123407a875901ea3fdc80388c7091a405480188dd00d601a428884ef1ff61e6436587391df611043088fbd00ce01947fa4ffba00e3fec46350178eea1c9a80ad003085e2372809c7570a21401e803810f103640460d187f6a00f3fdc31487f70936145c20e86429fef3fdc24d87f69fef3fdc46386290c861e643d0875b2022401c80750119fee231c36580f500ce01942858155201f043c40d500d913a402e2018914a01313c4259500180ce01ac20f8429096a23727fbc0f500d601a42468ff70eae1ce477d84410c2224442dd85df12293fde07a848d200623747fb850b2002206c803ceef0fed401639f87a10c85400e033806b1f7610843a3873b08813ef63338fbca003142c246862902763ffe32186290f2e392c33e8ffd85960af27fbc48d1fee144a7fac15b1fe93fee24686489fef13c446e848d0c523fdc7fcc7990c853dc626f8f709fef10bc27780f500ce019436581551feb206c7f9c4e11fe304ec25f47598eae1d6439c879b0882183c3214fef88023fb62e4839c9fd70c9c2ae4fe9821a117a7f3c5530aa200ba7e3c4d31f8d3f963ba87929fc71234220843f01ea0c9c0b883c903320fdc28b4fe1885212f27ddc4c91f753f7e39a82ea9fbb09ec1174fdb858621da7ebc06700d6131426d84e31fad3f66033806b09d613847ebc8dd1f76231a7eacf2f0c853f4e0ec821e9fa3174c4888fcf12013f2603580651f913f3e03580691f813f362de806b00ca01a433484d1116e175c2e9883b122224042a385b90efe1bf41184fcb8f361de27e4c40107393f1e0338065058a069c0ac4fc58e8e3f0e3cd86429f83151c2dc4fbf8d0a19ca7dec5b912213eee21084b49f731cb43674fb780da033405d4e8989be130a68fc045011d33de1c3838b062a3a2212ecd1f19ee097468347058066013c05f87050f061ae434d4705829601e2169c6ad0e0a0b4a68fc25304a2347a7dac4e702e136766d385791b393ece26d84e50282005c0474fb18bae0f1a25bc4b71c9114fe05380a50be514e629f866f0a713ebe0c581249f5b05f414981189f5710bc26d84f70979350e3768f0b06ba15dc2bc8d428f6b09540e887b480fb030c01a839500f9000e34e86eb00053ea614280b9082d38d606e82849c57022c0b645918b220f441ed8e2a8b2338d41e78e2c8b1b16342c8861e9f4f156430f4fa580da05ba18ec31f063a187a7d1ce79038d3e8613182f11f2d3e7e3d7834c9f3b0f8c1b24f9b884e11627ccc2fd0ce53e2e7c5869e9f2f03741434f9585e20a027c9c19302493d5602b8f549e6b02d40e142f785ee098c79a4f9189d219ca7c7c2d901753d4613181951ea11b5e0d8807b0d3a1b5a7c6c7af06a13e2e35e811a9f130e5403d4f8789d2116a7c2c2250f693e0e2b88f818cb616ba7bfc2470ce53df62bb85ac9ef70c4c1a64f79805a0d3a7bbce9903e1142628481b11e6f3cdc08d4e4182361ae435846d58d4a1b52205c6a50815350e6a182710be91b1e1e583d1079e0f4c69f8d2f1a86065402d8e408267046c36381329eeb089401e8c689ecb0b8416f4f598e2619aa787c18703853a7e2e387289c87174c7324e4184e202ea71dc57106a1000e03c800304251ee618983508f6b01e435082128f67036c0e247b18cd61c4c17547af86320c5c30f47ad8076017a3d4c0db08291e9e32d85ac8f4b01040b38f648f3b18fc153479580ca3c3a3c6c05b1d3d11fe23f848082f709640bd478382e63d6203ec06500f9084e03482128267019c099407980ca01e21bcc06b06f10d6e029835a86bf014c1af435d80a60d720fec05103f90476027811c8233013c08c407b80ca01ea221c6250885111e3128446888b189422244418c4a110210bc069042d0dee035837a8c8b188432246498c42192221fc625087d085603482148f03390c7204771858638ea2b0c6230ac11576311855c8abf188c2af47658f3a1dc237fc79d0dfd1b9e3ce86e68d871e74361475d8f3a1d92394c7ad0f511c563d687288deb1eb437a46cb8f5a1b2a345c7950d151ad63ca86b48d4b1e9435247138e2a1c4a37ec7150df91b4e38a86d28d8b1c54362475b8eba1d6a3a5c75d0e951cfe3ae873e8e5f1d7439747238eba1c8a368c75d0da11dee3c6877a8ee7)) (q (ReplayFast.packedGroup 6 0x61c45bc26905bd0e762de89150eb2246403580691202175c48888b70b6e1df4397839d1f9a135444ec8f3118e12941aa439d80d601941ce83ff1139310e2148458920304ec759483b8eb2246441d890111e6133c46384a1207d240641d84e10eb224646d488c72096227241dc91509c220ec3398c43205920ee2de8d77107623cc8138fc9120222dc3118fd0907735dc2de8759123201ac0328069122216dc3bd8da9118e18947e88703116e40c41cf883b066a17544804da9894a40fa6bbc06b00d235da621c4e10eb2246403580690d0223cc621883b011622dc2e490249aef38cc3934c438eb2246434188770d0223cc03280690b9640c413d822f0de61bec37e8ec50e5e19ac311862512024004463439989c21d6448c806700d601a40b08911122a16fc2db85df0efa1dec3978fc9116e022c41d839906fe0ebc2f7867318861a0c7ed87028733370c6e3826b0be10d560358069122a0d543ab8efb20690d563ac891907321a044798355118e133c6bb80f5113a122c80188dd122a100c80a868310ee19bc03285170a22069c277881b097e12f40b086371b5211f41f087cf86360d921aac3990cde0d547cd43999aee03d444e806700d601943e788f31c5213141cc88c709d213ac26e88b7103623741fe90090e921d3439686d3073a199c0ad4e2986aa1d6448c8fd7107638a446384590c36197433985d50b5138a63e788f31fae20ec1aa889d091619cc2eb85d5116e104c4808915065e0ffc7144fd786aa3f5c7cd88c69faf3f5c3e788f30c4a3fec26787030ef640643394fd78eb2246416188771bf70ad46ccc6370cc11f3e44e875912321f3c0318d991bf620ec7eb82c70586206c43b81bf056a150429d83071ea20c0a6fdc89d1b3237ec4808fd98baa19ca6fdc89d1b3201ac03286730b7a175c45b891512220cbc6fd4fd780d6019403489150b9609e411786f31c671dd481a4d9989c60e64463435586aa3664463834312020c9c48885c10a8e3f3c713c55d1beb1d743bc4d9986aa366441d85d7064e35dc07a889d00d601a46fa88f3099e122c223873d0ef640da6fac3992091366644e8d7706aa36644638ffb07321d6448c806b00ca37d416188770d061fdc339849320b1381e1d586729beb0c9c44e8fd7113a35dc07a83991c0e23cc312904b1be9381e31284cf091637d682784469b330d0c6cc89010b9e37d437987751ffd37d62e7806500d208c21aacd77116e0d546fa84d9201d37ee1ff8fcf202e0e6a6fac32700ca01ac45b901d073e1c9c3ba872a9b330b1c807472b80d601a481b4355916e35dc024832701ea22740358065118e0d3426a831506aa40741cf435580ce01ac39587270e763b142238fbb091623747d588f286970d2c00d83549aef35dc44e9043118e3f64479848b00ca36648288915080636a41d184129b3335dc44e9043118e3f64479848b00d6415445b83fd082638ca6bbc89d2086231c7ec88f3099e415c24583990eb2246403580691b320cc41968901116e409c6bb8df51f6219cc11b86831c0e21dc13e89149aef227482188c707323f64479848b099e415c6cc83311202409c805832d116e1d6448c80651bf60f2433983e10d0621dc20d80db02e235dc0d3881a9bf70e9c034823b1bf5366644e9043118e3f64479848b00d601947138d99122a100c71483a708254176381905b8d2a181282cc3ab077a368282bc89d1fb223cc41d806500d2245420185cb04f2181411686f50f0d415603580651b420ed48058e32a0a703440485051808a0eb418a834c9fb3227482188c707321d6448c86811fb219ca827c73f0f553f6644e9043118e0e6403580671fb23eec46e904b0eb2246434086251fa213dc7d585370a7641361f087509fa316f42eb8fd110761dec8188702a097199426a88b720923f442e989110ef224042a3875d06621572824c7591232411634086729fb324543a4877b00d601a481a4fd789261fda1ccc4c5073223cc7eb84e509b6139c3a388b711ba206c39d832d0842411c2224399898a019c0358065091641147dd8fd911ba206c26f88b707fa0cb41cc872b0e76111c823c0f90fed4116262806b00ca1d24396904511ba137c45b83fd065a0e62822c7450eae122c26284f120161442821c06700d6019481f88dd200e131427484e3116e23cc1fe90090e921cb480e839ca08313c42638512a07f1374214845aa07b17047e7503b82760b0281cc7390ec61574308843e9e47109c791475980d601a43ac87991df640de48a9035922216de2df85b6a06710a422f501980d601a42de9019122940c616182c710ee206c09d828d02d640be17982bca05b04ec0b7500180ce01ac032902d2002402446e84dd08be0c9c1a1889d116e0ff41cc502d898a131c26888dd116e10a4815c34308bd1d6644e86290eb223cc24b8642a05318fc243502780d601a42de85d3116e2454812c9111f92405c2db501f884e117280ec5c912290a6616682988eb318a444e87590c85406e381877b0b711d663ac84890922231c2719007884e116a731c7750de51d663ac8e6311ba401c46384d71036406c21b84350f9e018c09d80471d6a00ba80dc759200e231c26b881b1cc62374262901b0f2e392c09d8ff7097e13bc774501b8c92401c81388c6a00f18a408786450eb2206c26c88b7098a19943cc8efb1fa2) (ReplayFast.packedGroup 6 0x2cc057805b00ae140431b842f0905433e05780a10d7e072c3418d988d7f1afc02b8055219b34440958c9ca1971afc640805700aa43260938c9c8d7f015465f411d83fa1afc08e50b1a162196c85380551a9142c605980a1083642c2863c63720d543161668ed521870ba4860c7130f8542fe270813b02d542f644787e1035a218285dc67309d613b41a650b98162028414350b789c219ca85ac84703f6226a859c05900ae0aaa858c0551a1d42be02d8059215b153c2ce50ab80b6015468650a9a102404a853c0b30142106a852c30906d20d6a01fc03f00c1428e74e8364a14302dc05381ca8bef029c05285f6a13f0bcc15d509d819a057c046509b88620c8c30f413384aa07f2072c17901ca05140938132a1333f7c32450978ef61d2284ac7990ec615723a1c74302b1424e2e88396a123109c847c63f0c3d00ee01d8060a11b10ac1a7508b86623262844c4e70a79421e21784bd0f9e121a842c1871c65420e2df84f121061844307871d0b65420e27885bf11ba12ba840c5c7099e122c1989038a0ff1e1c302507d8c7e11f2713c5c70bbe151c71385b2895f131c27884aea0f717742a685b2a0f3175c0458248a0ef173c1618277046541d61668ce8a0e716a483550718bce15fa837c55f20db1d743c44deb83f637aa835c6830cbd37f66dd8de7052637f2834c3ff0bfd419e039806f09c21302832ceff0a25418e2518d98a0c3392c33d505f8e7e10fa82cc4ed0789415e3148f30a0ab19c4124504f80da01bc275810f02dd410e036806f2085412e31686449e47138c791504989b23cc2823c62d1e631884798504389ce06fc0b650378e021e6c3245035891e40c62108440a04f01cc03784dd204b10a4261501d89de12c22c1c5830c3d1e2e3c58702a02b09240559014a033151c2af5015813e0a1a808cfe50b69248638186950c05243648685c70b822482486c9070b7e2432807c41b0789403627884b09eb701cc0378f5aa017008c0548124a0071a543815001a09e10fa7ffc6211fa93fee13381dd04093d161308f449fe301140484fdb87de1e327ebc5c50bce1ca43dd8d569fa3078430f4f858c3e07841604f758e8a1d5c28946ad80d209343564f4583ae0812797c0d905f60a02768c3d9061a15e41af4e0789be0d526bbc0c1018a31726abc62f0cf535462728e069a87097c1424d3987c6105a683c02b1ad238fc0894cfd8b8e20ea679c56119d739743224ce985860baa670c43108f20c7c30f4cd780ae3f42666c42f1fe13296273849f084e3b4264cc5470ab932260258f8c98fb38cc05d806f058122d663e8885066222d263ec335065a2252639c391071e355a001c003056d271e3108e4505863cba3dac2c304f639aa363c60104971a543cf42158e761de2001cd770c6e061c0e581c309460b04037813102ba057c09d81371ece0b7c05c824b04da098c13887b50906121420f861d0862109c2d0838b007a000c67d8c9b19c6333c6838c7f1a0233f42bc81290b622712001c1870396149427782df04e209b412580b90386050c165800318fa1b1c10a8c7319e633346758ce70bf615e44e34c73809e01ac2d88c731a72338464980c10066089418681d101c63d12363cce91a761b1c7ba8d2f1a7a335c1b58d431b8531f663e8c891a7a04a46524c7d842a326463e85b1192532660948d50842b32642d88cae80073f5c0018d510252316464c80330429000e7c28c8718ae31f46498c8b18f600141e780c1044a15e41af80030e353f5e4d789651daa26942648f2909611ed631b81cb09461a047b381c309ce19cc32e87b50a6e11d430f85850ac60c7c350ce990ab10856060822500f21a8410a4f8598ae31f463d80c103a23e123dac1cb0d02070c27386730c6e128c0a185250902105c75784270bae0ecc7838fd71fb6315c63e8c93191231ec64280c1044a00d43da4fdb9aa23f6c62c8c99192e32bc7fd8ca49aa331b466d8d5119da34f47fdc0c1006608943dac5b10f693f6e07181291fb610f46328d2d1a5203041ef817f00ca371a7edc96f04ee25227ebcc9b19c6341c63f8d0119fa33e42d88129087a26927e8c05b09091bc638386f09f9b098c16f4f518e261d3277fc75b0f5538ce0388269017538a61dc90529b8f013c77f4dc383a208426b6c04b005d35a62aa89198c7a187a3e7c3e90f9d24562da8911859623ce10782ba91bb1d2c3e087490ef6177c2d982898c1a19e2122c245019e0242141c289014a0a0a279c4f30bd219e2463c4ed011605c242ac855060d2276725867890ef100c75d48559ea2150241dc5450abd206e2bf876d0ec11d66289872b8eb61f021cec6830ce50e66271845886ab10bc25f415580ca019c3ac89190732206c1ce872b0efe1dec36987bf06aa0b1443b8683056a0a3407a815503320c0c16582d510aa245431889110fef177c33d43558e561df41aa839d0da201941cc881b00ce05640ad87f7202223ca3fbc39910361d6448c84a5208e231a1cec39910361d6448c84d709a622721ccc355073223741ce88f309e21224263806b00ce40243a28757201a14421cec759094624621ccc7591232019c03284e110760e74339868111e61fdc32a813b1ad2231c26783991ad935a63ac891909421fde09d8759123213841ce86730d0223cc41d806700ca043c46387f7099e123c1cc8d689aef))) (q (q (ReplayFast.packedGroup 6 0x185c0ea456380aa158c1b58d488c2f13bc66b456380aa353a187c0b30142185a0eac56303aa0c3c145844298df1a6479646bf89ca0d32221c05b00aa3434688836b1a1d0c3e187856319ae016c02c80550a4614942218d0d19a2344435f9063100618a479684910f2e1f9c725859f0cf215e43fa4c3b9a6e0da469548f18a36335a30bc3b3082d158e18781d500aa158c28e85310a5214bc6898cc91aa6015432d86171a0638ec339461780ae01546558173018a02cc050841700aa185c6948673071a015402c8cdd049e016c69a80b1009a007c47885d7077234fc10f8c6f07aa33bc01a82250f29185e22a8d3a8ac7075402a85630516344a2b1c1d5061e30ec28c851f0ac60d9c02a802100263df430b8d0a9a7734ec85e4f7d80aa19cc69d8d2b0cb63d2e2b785ae9a77115444e456380aa0c3c68785631a91230e69d839318d5158e32d851f0a3219cc23584630ac522be45a88af065e230a61dc05500b634d4231805500b634dc1878c3b1a69323e26490309877015402d8d0d0cb6147c28c846b0ce6158e30f85630b5d23c605980a1074a105a44ec02100260d442e9834c8c2f11541a8834d0ba642f22c1c4170af7174c2d7430f861e045c0ea8f430c2e02cc05080550886342c1b390e288870a2c0ea430f8886185c872805900aa0c3c66d857b0b3e23c22bdc11711f615ec2bc8643113a1e5a221c61721ca045c47d80b30142015445f84910886349c1b3841b1a89110e02c90e5022e23ec45f849100aa336c02b8ca900b60c9c32487990f2e1ce47258443083e183c241863f0b0619f23e5c63f0559185e0ea805b00aa0a2c686430fa1ca045c18741d583aa016c02a8c868b070a4c42743118166028420b41d580aa075408b863709461a04646865d06d20a5464241d580aa323c872805503aa0da46488c85052a0c3e3f7849d11f50a56791891c83ab0154646846308d6075479185190a3a147c86841d580aa320447d90a71916436c1e78295061e3df43e581d511e10c3e05780a100aa031c0648c791e9631fa14ac05700aa31d405780a102fa05cc64190ab18f1075602a805918f6015c63a8c3b009a43ac2c18c9283a707540e98616801f3c34785835f001e0c44187868d052a43a2875c57904b63c34785835f001e0c44187868d052a0a44874c6430c2e1e5a868cc8b10a6436c8688672a1cb0154281840521ca429c64550e58a060a2c87250e78a8e17042af50e58166028402a840521c7106c68750e18c92200a86fc61d0c32120a85ec01d00263994089502b8af217d46a54e3b816202842d785d50509167e31d90d48b37167c30c859a9bf713a48034925815e02840e5491d8042004c71d440580b601540ba84051a1924262b8824103e122ee2b68672903f109c274902a8fa718a433c4405822e101424b849910051aa625c8500880b016c0ba805500b2335402b8ca307f2101405780a10d52330c0e281cb05e634640be829304b205ec65b815f02ba319c643806501c61a32354c11700b605d402a8d33094e015c65184031bf6049c0d18c87021e207a211c5d701160f220bac3f9080a100c08b836b06ce249432487990f2e1e8439c8e4b0eb622ec46784cf088e10fc289860f084605d409387fe82eb1f4c02c805700aa013464b867d0cf205d412c86a891772424201836b07fa22ec48e8dfaa1570bcc0e5491d884e045c49286490f421d6c777881f09d23d041a185ae9213045c201892506d619243d0875b0f321d8c1fe88bb06ce01546a790d31a563d0c64890ab068624246fd81270a2619942ae8547123942ae02a836b2156353a858c0af003a39940a050ab822e129a63bccb118f2315c0a38c76996342ac62e8149196142ae0a5814518b523be05780a103961f22287c7c51b8d045e05780a100aa42c4287811711de196c85e90df039642ac1b38d0b08aa1f246fd50ab8cb642aa86fd0ab00aa008400983671c76342a0fac1f5109d42f605781170142072c28788ef0cb6015485e8cbe91df045c47780af0142072c86590d3024e436c14590dd80aa345286dc055192143662678512a1a7015c02a8caca197015466548ff8b9e158208bc11711df42c46fd87e0822f42cc08b485b80aa342a429c05b00aa2136643836719091f2602a90ca86bb131c78b41178a1e128428790b50cb642c402a80210026434c47f8351022e223c45f90d911dd045e28790b10cb623fc4268577022e211c0fac40310b5045e010801306a2016c02b8055009a07d464e8d0b1a1a045c1e7830906ce0d743e48889112a1c6c19b8688909b0084009835100b60154426885321b607ec6858d0d06ce226a86dc055108e43661988d0aa1a7143c85a865b00b2015466850d18042004c2b68350a19f18e4159906aa16b18dc15a906a8a1f143c86880551a9937ee3f784030ffd143e28786831bf542ce31c82b12165143e85880af0142016c02b80550396143c6518c9506d642f2287d0b1015e028402a81cb216a1fbc28790d1199142d605780a103960154867812902560a2c63c491384fa0bba47fc5a311fe434c201885b03f6244a47fc5a32169214e42981fb11fd231686c90d5118943663f787e121aa122c3f350d7993604a463f50d580b6015c2138482918b2314249848f111d231645f84991111213646281fb1099434e42781fb11e142c68588cd721a3) (ReplayFast.packedGroup 6 0xc3c1fd4689815e028400981c3038a023c29583bd1f7d185e13d82c305dd160e853851f8a4a335a202c2b50b050fee05980a11cf2106a1fccf611249073628181cc876f11441a6417b89be0f1204cc1cd102901e602d8055028e015c6868ca301c601e469980991986049c0b9811b0d7a1b640bd83b71a6214a41fd80bf07f10fee294850300aa016c02b8ca302e6049c0d8814b07f31f3463343b78a06015402d8057194605cc071812702361af436c86c10ea602bc050801d0026031c0d88143029605146338cb7011e02340a08fb30bae12a4339851f1a6a0f4427a417b80aa016c02b8ca3028e343404c8cc302e6038c093811b0d7a1b648538d31018e07340d88143029605ec63341cd8a1610120bdc05500b60284009808d044207340bd8ce6839b015402d8057194605cc071812702361aec375805919aa09546e14149829605220bdc0a1002608ec046417980d207443444149817e01ea04cc05b00aa01e469980571946038c0a48099214e34c204cc92500aa016c02b8ca305e634640be805919aa0bec67d824f0526026406481790d1a05ec0328cb702be319a0bcc3f907f623da0a4c05b00aa01e4699853100ae328c2908d3502fe34c41e8853301c602640df84e700b2335405880a1093e052465b806702f239fc67d80c902f61a3468c828f000505e602a805b00b23354058824f1cfe33ea0a4c05500b634c40a1805919aa02c4026815f18ce19cc0328033018622746908f891cfe1a6c67d824f0d49026602c805b00aa335402b8ca3015e02847ae81c3038a34d417d82f30a6205fc67d8d191a62093c064829307a21a343e587c680f3015402d80af01420084009848900f210e4245843d1a420d3404c814902f213940e2414980aa016c02b8ca302521224057801d02921fbc65b848509ee05020bcc89d039905962938cd6813301e421c80210026016c02a843d1a420d3444e8057194604a407184ed0132059407a817082cb122433982ff0c2e02bc050805b00aa34d429381ca81330084009834d09da227402c805b00aa335402b8ca320a20ed40458d2f1a6201ac1e690db19f6093c0648dc702e605e4661909d196d01e602a805b00ae328c094848901ea02bc00e88d300f2319c04c8cb70282059480387e68133015402d8057194604a407a88d300f2319c24480a100260264047808d02920edc2eb81cd80b6015c242867305fe149c0e643b780b601541db83bb044b34c41b68d208293015402d8057194604a466181450fad026602a805b00ae328c094848901ea1f9c275900680f3015402d80571946038c03c8cb702f239040a440798066015402d80571946038c02c8cd5016202bc00e8141028603f435886b50d721a7c7d6811b1a3202640b982b900f2330c6738221044a3cbc67d48d38912016c02b903f090a13bc27b8117117f22fc24b88d2829300cc0a480fc8d7f008400984e30d7d1ffe3f183ff0ffd1b5e0a586d68d2315d430e845e828f02cc050814708361a42874c4a709d23f3e213845e8d231a4402d80551f9e40ae6868d0b06ce343a7e7c69121d53e5602d80551e9733046628367198535de02d805519bb34dc429cd2b06ce35223d2c36719b10c46635836718c9075667c836719fd051e3488cdd03aa02c4057805b00ae0154026801f1f9e051c18888531a42330c6518c870a6205fc69887a507a2319c01a80c3072a39fc67d824f0f2a0884112821f19cd214e879805510a633047af84a31e9634aa429c05510a614c4665865b0a5e43cc68bc67309de43a2429c30906ce0f6c05980b1015e0154026885321e233140bf87a518d639fc67f86a30e3e0d7c2bb902a8d47019412780c10d5d0c460a3869119ba016c02a8d0d1a1632fc1b385311a1d051e7e7869119ba075402d805502ee0c446868d0b07b60d9c1848d0f0a52338c0a387cd18c5051e35180b3014201540268065017e00d4357825904aa105c6848ce5071a01ec0a38cb3857232ca671c05500b634341ed80b301621c7c1af85770af217d468b431180b60154188828b190d1f362978673016602841dc84168b4b016c02c863b0b390c4666e81d509de066434890f321da0154251831121d234aa188ccdd0d2207547e784a309de066487990ed0cda14f41ed8177091202c4050801f06120c442eb85d307721f3410f82bb0b4a3e540cc8055009a338c3578d77017e3182671c24f19c516961ed819909de02cc05880550e3e0d7c2bb85790b4a17d46aa50f3803a004c29484e309ce044c42950f180ae015465090ef86ce329a876c69119ba19cc29790eb8516214e02a8853191543a633686710b0614f2671c25519c5169605980a10cda19c429e84170ba616923eac05700aa32841b38ca70faa32b27e7c69119ba016c02c805519aa3344669836719b2337c3eac5290a5e196c2c186728fa314bc29486728b0702cc05085828f9b16f43ea87cd0c921e6477d8fcf0fa143962a785749a7f046c27a87530d811a4669f828b0d21438e34a87130c02199c17446ab8c761aaa71dce3b21b73e6485c469180aa32442b890da881b1a4420650db9a7e01546488f8119b9434617890b8a17b016c02b861d0c32121a855c5e1059a355a818c6730cb2129a7bec531214d34fe66e80551a7e11546404d3f923a437269dcd0d1a070da46854cef816202bc34282de99bb)) (q (ReplayFast.packedGroup 6 0xea2072c7990992108407243bb8c4e18ac85787f4875300140a38127100606d419384890c860d663cf872106e508de1d48146836b051c11b81270ffe051c11b8127039a1fbc35f87c5018e05cc03c805900aa0e341dd835918e2337c1de83f9024e093c0da43f980aa051c0938173018e07341dd8c7101fa02c46828f991e650eee01986d686b315c40a38237024e07343f780f50042004c7918350846f00140a380fd01ea0d6411b83bb2196196c253850f103e16ba1ddc0af014201540108013124a071420683bb069a0d3c22886730ada17540488c708777004c00f84ed080a19ca11bc359000a03f402a86bf046e14cc1dd844318e21a241de81bf07f1110e32d867307f715b42d743bb800a14cc35f80550042004c1a783fb077631c21fdc0a100261a2404881bf0baa0fe21ddc021002622ec1a742378042004c8658f6300aa31741d690cb0cb60fdc2d78ebf046d0d66002814701fa03d41ac83bb1e4611440108013003e0fec492840d0ce615cc1a784058bae3daa1fdd0cb0cb610141fb8ebf0a3d0eee00280fd06b211441dd83fb08860d0c3398659081a147e2d790ca88870fec1dd800501fa0d642288673080a103617f8924880b004c010834f0ae2432a1fdc0b300420eac1c243bb828e03f40028359075303d47914359923a2274010807506b2004c1a683a92062432c2998d5086b322740108013069a0fdc05780a106b23a4c27684a7038a196c86543598042004c1a6889d078906d60638173079e038c0268f37081a09f40da42959ea212c211bc91d219507de77f851683eb12e40a0417984221bbc35641759a960d9c696416580b201543d28cd281cb1ce421f409b895a0392002c079028e03d402a816506d60da40028d250136052605980af00b6015c0108013090a05241a6903f0a01026e03c816506d20dac02a80051a4a158c0a380f5052900160a38165025201e404d80048293016c02b84851bf613bc08b88bf0916124447d409b80b6015c24284ef0a4a0522002c12906d2038c07a805b00ae015424284ef0292148c79184f702ea33040b9811b0d761b0435e869d0e3e1b6404d800482eb008400983bb061e0514858834c82931fbc08b84971005051607a8055196205a43eb400586d202cc058805900aa334c00287f50af217d469640058166028402a857706be105c002830d071a052469183a718c9026e02b805b090a0da4057805900aa0084009809b06b21fd42cf863b0fce120c24584910c3a06c4401859d028605142d184b706a232d20b2c14701c601e407a805502ea0594663817302f20f3c1ac83d51a8a1fd408d8d3d0b3e1aec3a987e70d3a349c19680370fc605241d38c6c82f305d402a814702ca1f14663805919b603f403c8179051e0a4c68d81f500aa331c03c8d4506ce073469387ef0d7e33bc2a041f582e6016402a8cdb01c63e84680824f018a371a0bcc7c502e6015402c8cdb01c602c4050804d0f061aec0fa8f01018e02fc0628d4518da34041dd8d27061200dc0bc8ced046e0a120fac05900aa336c12782591a02434468d416580aa01e42c18d4506ce349c0fa86bf028e03d40b241f581fa01e42c180551a8a051c0718175079e249402c805519b6013417d82f31a02346c12780c9052605f43e28f0082eb015407e8079028e02bc0508127198e05d469383671a8a353c0fa851f039507d685384051cf105d602a8147024e331c02c8cdb01fa03d405780a10042004c1fd8d4502ea07140e582ff05e6346c14990bb00b2015c338889d08b607d430d82ac82eb1afc02a814701ea049c663816582ca401c44e416582ca19ca07ec14700aa03f40ba81f7025234420fbc05700aa32720bac05500ae32740ba8055028e03d407e87c900f2216c1b38f7d1a1d05d602a80fd028e03d43e48f7d1a1e03f40a380f521ba24740ba8f2311dd05d6009802121ba15c41a7891d08a2007c0ba85d703e105d607e814701ea1f247af805900aa03f40a38cd101ea1f2402b867305f20a94684829303e903f603c814700ae0154009801f193a038c3e58d0f06ce0f3c86e8d0b02ea05fc2218cf501fa00cc4848c6281fb01540a387cb1a1e01e41b38d0b0db61aec35981f721ba247402a8057193a038c07a80af014210e407e81431e460712287c02100263d8a221c05500ae327402c8cd1049e0324287417583ee015403c87cb1a1e110c02c80571a2614840ba811711f61f3442782a511a70b2c63747cd822e23ec02a8057193a0164668829318dd1b6e0fb805500f21f2c6878443028e015c64e80e300b233447d687c71a2614840ba811718de23ea0fbc0550f96343c03c83cf028e015c64e80e300b2334405880af009a32fc3e28173018e07343e686bd1f5a1e0c684828f03ee027436d8f65036907de02a805903ee33423e6c05500ae32740b9805919a2013436c8f0d0362096412a81451a1232cc67247cb80aa016466880790f96340c6858d1106121f3436090a70a3a338c68947cd80f201543e58d031a223df402a814700ae32740718cbf02e6046a3e5c0b30142106c3e5838d028e01541dd8c630066015c64e80e30f9a32fc0b98f8b02911f36298851e8f97051c07a80b30142008400984151e460d321ddc0b301423db21dbc02100260eec1db47c782fe046a39ac7350c911d4e0108013074639bc81f834c87f7) (ReplayFast.packedGroup 6 0x18dc23e4ce78e7e1da236bc6d70c12182c2dc909709691b5e3c9901b1d8a1b5a672c629091a3f146314ce3a0421ef266dc48d09222e3a66cc61d0c3211f266ac18b01da0502669c0db0835333608a84848d3b18a434e8778842b08542204cc9a1360e2a659c5a30a9e32ca661c5a321c9330677d8cb78f0e17fa65ac62f0bc219e2658ccb117f532ce31a8596996317845fa4c9d8bbe179c5cf4bf78bbe179c5fb4c6d8c6e426a631c421095d31760178c3f8866187a61ec4211f763b1c21f492588660484814491d8b822d1a48bcec50ea924262a786351e55107620e86488d331a6432145bb8a9a179c2dd48f7876e2e8a478c5df1de523be02583c891bb16dc2ef877b0f7e19ea462cfdf1c891f9e31882cd0fcd22fe2f08d569177060c05d489d834e07da42dc5c70cd5214e2a38814909f37d42af483b891612345d248358b6e16fc7f2481b866233ca40ac6291cbd203612f82869007068c4ba47ff800a20323facfcb0b6d1fce00288888faf188c3eb47ef880618123f5c1a702ad1f9e0fd80e48faf17043eb47e38eea16da3ebc547203514260bb85088813170420447d589122312351c0510d451f3626490348f97177c84147c98b82422a3e3c5bf11b91f1626390088f4b17247e44795898e3a3a260c4e10981075626e81d4828f063c0a341f5831e07d2206c5330819108e27684228f07170464c47538b7e41ea399c2cd1da91c6e2708ccc8e2f03b47d746db8c42399a04cc587013112de3409062875f063c25b423f875e08fc35f86db01211bbe1c3838508520c5422f46db8032006c10f80b907091b5e30884b4898304ec26046bf814a029c10f802d07091ab641e85d512091aa6033806b083e10a425a88d68d3b1e6c3224689837e42220eac13b03a9194e0eb82028bfb129444b8335111517d672c822e8be3129433045efa0fa3dba2cfc6f5045d160e77d87870c0115ee2e7883a8ac7039c00b802b06a237ec1a7451f83ae081a287c5c70ab9110e302824b0c91000e179800281270344049413383a204ca1fdc4c907f510ee70c8e230b6237ca204c3351931101654985cb17f50fee26b84d514290fe6499892f092225021e7c4e308b50eee4cf84cd12650ede2f085df17390d6e31e854f0b2d0ce616082351d650c466a48ea51a9d0c3e6658c71195a1c14648429797f20cd45e84291a0da180211bc1d903e1075621484be83a7030c1e98794839b187c3d781758aae00ba0b2c1dd1d8105260c280cd1e11051e1f586a8828b03b477c40fd8bde02e42f840e58bc219ec3de86ff0eca0a5c309857e8183151467e85e11035026630c861d03be0984102403586da0e5401a80c3079e0c24852871b1e161c5c3998339091e102203cc309079e01f434f8f0b06b501362e6855c803b18ac2a290950c8900462e68e5e800b051c03c80050022015c02a80f519520dac1b48ca719420c3c47881488023015c02a800501fa01e40088c951efa43c47c190d280230664008800500f2051c07a80b30142015c02a80210026007462c814b009a10548788ca7069a02642288170809b051c002805700aa007462c814b0332004407a80b3014200dc04c841b194d00de2768170803b01540028057187a004424480fd00f2051c85390f1194e0edc86981cd0cb638ec47d8c9b006e007440a814d029e192447b87990bfa1ca201bc50f21a5007602a800500ae03f403c8011214e329c869865b21e20edc71d8c9b039a022c41a827911ed0046008800501fa01e43e8830f0fa9004600280fd00f243c4869865b07f601e400290f121a61afc33985711d55003e0728648800b0514002814701fa01e402a8011024e00dc00e800f07ee14c4297851d0a52074a007c05500f20514002814701fa0044093801d1f2a148402680b3004208dc1c2800e809b34a41b38d46801f051c03c80fd000a05140088237024e00747ca852b0a6635dc01b8673001e18ec2b785aa801f01e41ed817f028e004409381451f2a059407e80b100aa013473f81d5049e0eec188806501821a8c38f83f900f205140b2817f028e038c1ed80fd000a0044093801d0d1a0a447ca8521217a015401b848900b6016402681750b4215e47688917187e003a1fcc0b3016217ca1ddc0a10026091c0484237824e00747ca852b1aee00dc11b43a982be023a11bc57b1ebd074e6648d17046d00de02a865b10a60fdc11b401d81ea02cc05780a1006e129c213845f09d613a40e284151f2900460a2800501fa01e40a38011003a00dc253401d81ea02bc0508055003a004c213845f09d613a426e81c50fae05040478cb0806f015432d90a710a5004600280110946200a008c145000a12240a380e300f203d479187e70c921e6439c801106ce0f3c0da850300aa1fac27b8d2902fe34fa008c005091219243cf87210f2e051c07a8f230fce18843e280e300f2016402a804d06e60c2401b832d08760cc43f187f30ba618a400887d119b1004672581d300223a843e38fad0cf9051607e80051f0605120dac4c9084210fa0a2c1b5000a051411bc0551a923df46654145836a0c9c0028489028e049c0a2835921c1051611b8503028e049c0cc800501fa016c02b80210026194c32c811709de1284243834d113a10bc8588673076e051211bc147024e00143f784a3028e049c3f780210026200c11b83510776)))) (q (q (q (ReplayFast.packedGroup 6 0x43aa84ecb0f16c229b45be83770586188484e51699df6392c6ab4faf8c4a2e245378faf162143ae16190eaa16b0b0c8b44ce58f9633945d350b3a16a42cc34182b5051a3acc2b781630ce545ae13d878a97a72f4c5c78b1316ca29c45c882c3106945a62ef827b1241459676284b0a16b42d485950bd835a4192859c1ef1d6604d409b840d217a39a400f90b322c9459e1bb87cb16f542f621890bca2cb10340178fa501620b7c15d50bd8c6e42f430f5163865a0ff42458ecf9d9e06d28b0c7470e7606d20fbcb71133e0ff40fb515f8bbe345a45bc2c1116e0af28aec27d0c011db63b68784a2b709e4540515989aa2f228abc2770c01455613b90c4a2a72454300515183ae167248ac7870f0a3bec72586790cfe183448a514f8f0e1e1477d8e4b0b6e2444876514d8bbe18c433c514b87d60e128a4c4ef0e35450e0ec91169faf3f5c2f3854d12293e2e0d682ee9a6b3e2c8a144af89e234d4257472d88420ddc245832d07fa10fc1cb872d0e79451e13d82ee97632ec42e885c315252ec65d885c514f939462108e50a28b0064016834ca287450c26884c71751450e5d584cb17b124662a78918a20344042e185c514fd4036210900ca28345042e185c5150145065e385d1154d154e2a98551224544fe8858728a26b44d4807513d891a124424a8984880b10142df85c5152944ee1618fc0a2733abc23e50238992408a89bc5df1a5944d62478493172544ce2ef913184f243e2072c63101c942f609b8135027601bc2a985511d3a42f4891512f9ede39d2896c4cf0992301a893c27705d1403e4de898f091626a27f8c06d00e6027c056900e8fc300143f04c3d899230f27d2d127224510360378025214d0d267a0834906820d0c275810f051a3e942b981e70ce63fc4891840d200d44ae2a685dd0b693d0627584271e8142f628090bca2530ddc84e51278162087a892d11b057a061c0b542bf80de01c415f5123805e448609b90a69fe33e940b8816b1fe204dc050802e9f4b01bc7d2511f839605b288ec4031c79446e0b5816f019a072a6f9cdf3078d44665538b4b04f60ba288bc25f043d445618a8384a227177c3e951118aa6187a887c3770f952f4e5e985c30b8a16fc54441f7893207da886c40107fa2e8a6abc54d0bce24546ab510ba216305c2e28aa0a21716fc2e58a9ea1cb43942e285bf1575442688485c30b8a2a2a884cab90ba22f52883c60f059616d47288f83841e3e0a882c5a30cc5440e2e285bf14a5440654f85d11779430e861867aa1ff154c2a790a2906b0ddc26588350e061e4c107877b1c960aec16590eca1fb16fc2e28aa8a1f7177c3cc87971df6392c2db84ab0fa543e63638f2ca1ef109c2508458a1eb17842ff50f3832a0af284ec4c70f263b14381877b09e21f1425781310c22183c2dc8f17041e4272878c131096943b62ef85b30c1a19ea875c497206d439661c85cb1571437626784c717bd2f4e86e8bd30ba22ada870c315071143762e485cb150d33b62138ceca1b7436c2e585c71559436e61785cf156d1fae26987eaa1a713442638bb899db128467650d195f20b345a250cb8c7a155c30f50bb981e131c61050b1a162301c2668a3ea163131c2698a34a15f059415d4f7d9efa03a416050a785820af4134821ea14b131c2688b20a13b0b2c15f509782620b0284ac315211701241a74f2b8d3a3caa7b6c621206d3b8e31d861e9dbf17047b64edd8da23b8a286c2db0575141616685070a1a1414462cedf05d5141e1668e45118a1e5c2838edca10718f40e6507d89ba10a483dc04b008e117a831c4f10e8e1ef43e2905f9dd23ff60988ffca0a30b34735503584ee39aa818c6390c3d408654684c7151d406e80d84c7099a288280dcbd909a6287a675c5c119d63262809cc992013417c3b4500189ce39ba7eac4d71fa93bb62768eec9fd30cd41988b6a9fcb13242678c029fc70cd43a04fd58992133c5164fc980960d427e2c131041e0b027e0c4210e813ece19a90389f5f12347d6c6291f430b0c7ea4f9585861eaa7c5c4c909aa133c5db4f898c7e426a7c1c131057d3df61608e4102813db62e28a609ed718dc30f4f65841e3462760cec10ed13d8e31c82b3054d3d8626a870293cf133c4f34f5fa186345a0fbc1ad03ed3d4631e82aa9e6f1c4c79c47418c4a4002362c7410d8a04ba135c26b05753cbe488867a9e0317047804f2b8a9a179c2d94f0b81ba0a02784c75d08112f365e685cf0b9a2a1a5e6caad0ba22f32780c5c50b862a0a118ce590461284e7808f09142613445104f0989a613645d54f0189aa133c26b8a169dff010c0474ed1834e1ec2763c2cd05d5397672e86489d831cfc2234eab86461562752c3f70a6d3a8621b813f097d3a3e1f083849cff0c6c1f483849cdf05041604e67859a2b92720c2dd057538ee2a385c11d36157a6a5c0a31a9517be2f784848b4318d42d049b5834e06844da4e198c7616826f9c38b07c20f22401c80313ed371e05b82de9b87069c49e4d51971e126c4c54d4b8282029c015838a9a8f06844624d3f89d20d147f44d3d800a22b2430c00510c1231616688c4914300144504d358e8a404a698c5c7206d34be2df901a9a5b100c2ff4d29859619f2690c431005d34662e08fc09a2f18c4166867a9a270c8c1c54d0389da1e643d087390eb63f8a677c4a319db) (ReplayFast.packedGroup 6 0x436c76b8f8522a613c45eb84c70c46177c8b087290f261eec7628d770cfd45867c2800f21b6454c278915b8bbe2454427c5470c02088c42790fc97af2f5c59a51539682151c837c5df20de154a10ad12505823a6c07a820f083e085487e509d86ea09ec16186230cd61bf411980750ee21c0c3b387830b620c9c84e86f6a2830b0c7c550eb82620b040b6820f00ea43aa89dc7290e16451a86dd0db0b7e17142e08aaea26f1c4c8a35109826e01bc08781cd08bd44062679020a1fb151c2da4f85827618dc2178e9b9f0a429a64cce9b193143ae16185f584f617d2872c4cf098e2f8285ec4cf098e2f6a7a7cf4f0c0942ce13d8e3d14ff29fc17450a9880642a284ec3f7078137be0fd8deea1272d5458d8b43204b0cc4210901281a7034c0b84ffd8806420465b4f37891e3cda53ed0dd14f93f5e13e8ab69f5f153431985dd1f4307ec2bf4f958e161bd41154f65967a0b0c54d4ce7888a339c64c4f37a2c23942784c6c30e193c06275813b20493ae6784870086e71da43918372987b0ddc19a81b5187a1cf4098877b1eca0b02672c7af069d2f367808bcc9953188c71d4c0799ce158253ecbef166a2a4c60389a49323264458f8a7d175a301e3118226872f0ffc1cb4bd989de31ba007c901001d2f265ad8401164d2f1e2e28f9496ff12645be4a7f8d2a1c3a490c625099e40da479c2770cd639ac37e88e9859623cc115443f887e18945f04419816e1062471c27d14ad20ee24d84428fdf03d432346f784f60b0c490443f954226c41138b4286b318043c391690f090d26161848f2179089e16181ad1e6e19aa0fbc3eb070d003e1a490b3001e089c0fb8c0317be2e1454f883b0c52190c3cf8695182e442c3f741f7844e003c85981f703de0d243148359171e2fa455384c9084212443248fc30f321bdc39c81b508820cb407a8bc7051a13b472182ff05ea05c45e482bb00ea172c13c820f04590d6631484c709e22ec45bc8eb917f5089e00790b306922ff45d28c19184e133c1ac84f114fd003e0078227069210fc5bf8a9917b2171424886490f3e1a5460285df0aa709e4300443f8692154c21f47ef84f21fba2a9d10b092e19243cc879f0f2e3bec34a8e4b1aae44dc0f7840d11c6304c2a98fa0887f29bc5b885c5091a2e1c32485df04f21b1a113c00f216607bc20688e90aa63f5c6038b8906922f8c5518bc118360ff4196848b099e18942e285df04f234b482e87870e2a1ce477d83a1087e089c30885b4919f10c430f47e387c20e1a221c401080b09e4221400fa16607dc0f783490fc6003c72185d3080a43f44678a8f22662faa5e9c5df21f1233e46790fd09da18a4264842109223f0c3a387891792177c77985ff0c860b2c1fb8799057a1ce409881b515023eea5e4c4910c921e6439c844101ea0a3415782ff1d66129c03089bb026e04d40928917998e049c65448cfa1fa29c48998b90880b174c2768629098e13c45d88405122e125c75c88cf17a63ebc32483750f421d6c28883f70ae20efa48bca6d17ae2dea007c3491a6a245c8a0800f151e2eac1bb8ce517d5003e8a086291ffa12447e1878909222f24196800e97932f242ef915b0c013ff68a08b6514e20ddc5c88ce58bbe09e48a78600922f18a41a484f11762245c75c849717660ddc672491786922ec48b38b608fc742cc0f7840d0fc6245c47d85531faf2f4c2d68fa18c7639b430f4c63886239a248bd0e5069213c47d0835917fe100c257c5df122a17fa1acc5d309da07bc1a4848b06b212bc1ba857109e2131c1df8eb307ee04c42888917201912be2458421098e174c63184af0e8e0fdc39d81b50ae20d9c2538061077e3abc6994fa1a1ca2e9c53d8bd78bbe09e48a947e3a1660d2469a910917ae2f2c5558b9317da0cb43128c2906ee0ffc2ef8835229e424c301872704461f8a5ebc34917ae2ed45be83771f5d2f5e8848bd722e61d5a5ebc4f11f42122c396851108062f5a7d0cb6f221e2e9a0fbd0b303ee1a1c7214d779ffa40325e9c5d31d6604dc0f7840d0aa615d419f8e68976313c42678629091a3f0c3a387bd20be4032540c375064e0efa1acc48b09e2133c0f7840d1d6604c480687470e8a1cec3ab81b50a220c9c1fb85751aee154a0fbd0b3069207dc8a0835917da2a3c5f48bd9165e2eac31082c3106a2faa1acc1f722820d2469a90b315020d646138b4b178e2e3c5538cdb065a44ea540c62516fe2a6459d8bb1180d0d6631281f722820d2469a90b306b22a04312832d17a612440074bd395562d3c161883518512a065e58b2315022ec631484911f410d663128bd283ef0d2469a90b306b22ec40fb8fd715262de459a90eb17f93f5e84e8faf06ee45b27d7c7cb17fe125c672c6490f36418a1acc3491a6a42cc31283591076339460c910116823eb454f4ce5907613c48b987990c922e9453fd16317a90d661a48d3521663394880862503de3ebc245835916422f047d68a7e86b3122c19683fd1fae0d643244fd78c4a103455188e9168a0b0c2a987930e821dd420f8fd70c3e18ec60a4ce5869234d4859862509e23394245916322e61e64324910922dd45ce3a29171a01a04c4759516f95162cac1619065035a2672672cce516de2c345358629091a17141618ffe99cb0ddc67241f797c62cb45d48a8d0c420b0c0fb516d963e2ed453e90eb8c42)) (q (ReplayFast.packedGroup 6 0x102a77ec969229a273a440c2150f2a24042678880955f10c42aa8ee29103306c33fc5df0eb10d263ca84cf042a0d2455c8a6912aa123c0d68901154613c44a7851315161d5c27691368bd310bc30f4349899e085478b8623120217a45ae8c19069227322f4c4cf042a3c5c31185e905862f1c3a5867f201a04c415e82cb206919fe2678227136517ae2188d688bd3133c10a8f17110622045a2897d09e2123c4a785eb057a0aec098820f201a2abc3a4874506621dec3ab85e921f917ae10a8b4512fa253c24784f11102220c26782cb1dfa04c48068aaf0e961d1419887c10eae19fc2f4c5130a22177c2f585e9033e06ac2054efd842a25f44a78b2b09da3c5c8928efd0e7a3c963b390189e2f173c2e08ab89dfb03d43e6897c9d9f133c278900d1e523b525e4c13b116e43cc38d4795979208545f6890117c61e545768eb985aa0abc554c63f15511e562788bfd0a8e2a5c71a879505960aec1078bff19d3177c8a68efd0b691e5631884f1098e188c78b879517fd2f2610a8bed152e2ce471a862317922f8c2638ece97932ce45fe8a971c6a188c09d82bd05820b2c1078ce90e163ae477d84d11a322ed41ba842f1d111d662e786230eb238ea126cbc90c9105e612681789d9f089c4d44eb993222ce2674cce9035a26a2728c6231d7138d62e785c1152530963218bc98f322bf63b1901880eb01d483b4afb856e0a32557cb451e6e25f23a7c33506622db210ac00f06060854007874f155e2bec5e48be495f71d3c10a800f1f0a300457e8b46955f1d3c10a800f15f62abc76b8be4955f1d3c10a800f154a2d1c60e8f85180209dc5574bd7a0c21e125e4c2b114dd2bf610a800f0e9e307c60e85df154a09ec16185c50c4a13243c54aaf8586171431284c920a12ab616682e895130b342ef8f5e8e9f003c1818ed7151208547c28c25154e2d2c16185cf0c462fa47f287290e1618dc3a78afd05622aa416591188e9f2a9c5a582c3059a446227ac09d0e9e13d2554d0af054d2a267c28215001e3b5c1818aa915122a64547894d099210845568a7095133b5c2e08623155e2a245a68beb099223ca544caaf1dae32a426485df15122cba557cb3b164e3012554caaf14be2aa4593c5df15112abe1618b4d0f2b177c3ca4aad8b820cc424990129513170413e829120312a1e2ec8672950700a48904991858640d2427c087006d0856007830304290dce1b988fe8f2b199c3acd01920da213a33ec4a1200d0c0e31b8683056a3b5c759828d02760584085815d02c60c1c181867304c638d40f885d9050a00b4053835119920f02222c7590cf910fe87e8efd0cfd08560078f85042a10fc2228bcd0f2a2a0c8698ed713222a1c31290a917e12a1e8948b27137d26464cb8bad132213c40d6862520c92a0e5e68ed722763032222cf65088a0b0c5418aad221e2aba222cb53088a2c923cacb53164a2cf4222c3770f962d5221fc4450c46003c10a8bcd1f0a1e5421f8ed709e22a245e489cb150e44a25e4c623164e0b0c55b894f15292c9e0d684f1098e44a4832848f14f92a264cd84c70c4606b44c8906505862a224c8c48f13212a1e161895294df043c146443f9f0a08540078bcd088a10fa3cac445042a1e5476b8b5b16522cdc61e848f12f51e567c28b43088b003c10a8bcd1f0a2c9c76b8d3514de13c422290eb17922a1c4a88401066a06b424791070f292f26278909c888b13c431182c31f8a1ca4380870b0f761cec3999147035a26644d2896508420cd41588f2508892c9e5e690a51dae39445938a59221e2992593c4f117ae3ff4593897917920cd42478ecea20f3b340da4ffd89e2456c7e24e51a2a629724a7c48f187908567c2800f21b608544a78b55181a2abc27884c705863b5c4e08bf1035a1894883494f842a003c27690db1f0a3b5c85e8ffd227642a4312894f155a26fc1a4c4f10691253e27885df05120b0c8b1894e851313c431287291ca21eec14450a99522268c5f7827b215144ee85e8a9b135a2f6c16181ad0c4a44ea7fed0db16a62cf42ef84f1122a34b458a42159f0a13b400790db042a10fc27884c71dae3ff44a98a6722c62a527fec00f21b63b5c7c28215087e13c426386231ffa2d6c4e5834917f5441e24790649ffb003c86d8ed71f0a085421f84c70c463ff45e3874b22e2089c4d34ffd801e436c76b8f85042a10fc4bd8b37091e131c86d9092887f3b5c872843e9f8b131c31187290f261eec762877509e2151c2ef867f220e19e210ac215001e13b486d8f851dae29bc26384f11ffa43ac7e2895122c706b424790d90eae44de39c87450f9a403407a813122493f1600790db042a3b5c7c28a6f09e23ff487584c70c46151c2ef8e51122a1804171867f0f761d1477d900d1f8a16d2875ca93213b177c48a915c9ffb131c31184ed05861ca43c9870b1d8a451c0cc81ad1ffa43ac8064ffd898e269484e87ca94df44dc5468a9f0bbe3ff453751378c460b0c13d9137099e1ca43858787228e06b44d785df0c0144de13d899f17be42a60d685df0c023e0e16191370f21394627884c70e521e4c3dd8ec50eea19fc80685b505963e0a10ac00f09da436c31b8f851dae42a44a18a5d14ca296c24784c709e2177c10a81311ca21d1c8b0c75d203142a600790db1dae3e148a984c709e22f5c8b08979091e42a458c5161801e) (ReplayFast.packedGroup 6 0x13241158279168641d457b47958c4638ec16185df21250c960078681094612dc273832517f62cd4549873705622baa39bc2c304f60b3486290b309de3a92192c00f096e0ac419244ab8d3e17fa192c901001e128c27390db0f2a210439b82bd05760c94107815f007a07640f89019043e006c025876101720e2c1e087750a4a34642558d4c9083003c4808a830e6e0af415d8135024a2104192c2bd026a0aec00786810c6e128c32e84e7208a103429d85410fe616a400e83a507720ecc10e803702163e94218855519c20c92420c20f0262139c3ca86370946436c0af803d03b2406410f81f10ec202e40258ec50eea33241e090fd0a4a120420f84b10cee346a39bc00f096e1a0425184e7208a1cdc37788b70eaa1f362a083b9051600da3cacb2d164e2f8234cc69914f51d560de815d00060a3239bc4e7094612dc29d81bd00051c8634284e7150d1c1e00784e70bb24112377c13521e51bb68b287928dc7177c13d90c28d3f177c48a84ab229d0dc616d82dd06e11a6619890128a0f04ec15e82d705b20dc2212c2cd0f690dc6206800f0276429c13f801f01760dfc27c84c0866f0cdc26484cb17690cde5f184d517810a561988b6e842b0cc447f41d597fa2d745ea82c31fc505960858afa803b104420780ba801f00740b2800f042a308460e8aa50b8a44cc60f4165803a0854007816518620cdc14a84c7099e302c0ea8bee866f126c4df4295803a003c0b2837103aa302c27582151862241c481810f1506109c14a845f16a626fc02581ad066e30ac77587a10eb613c428941d589d610a409d81d509860fac087869886e3003c10a801d02ca30c45f789011762302a0b2c42502ca003c14ac10f051a13ac213854b08be34fc0f881d90576427c17a8171077a39920b2c4251d72240414a801d001e1bb41b88bdb091a05921b8cbb109e2268c36d87971c96444c5f84165801e007414a89010dda1bbc2e2869f0f321e5c77d8e4b1aae3024759813506e213bc28083f307de3b5405c82cb0576059410f81e11c310dc6541800f1202007414a869f0f321bbc2e28efb0f2e392c6ab8c090c763acc09a81250f3e1c841b884850dc6141c24346e39dee42ba1b8c35717020dc42018c0c8a0f18742328e190bb644c46064425852a0074007840d084a19a433284c70dc6240421390d3167a23644d68d3f0c52126c283864315e21e643cb8efb1c96355c03d8c088dc70074007890121791096371842709d6003c087845f0096109484881db03e11096371810f08491b8e14a801d001e240437186ef0b8a3db4246849b13451bbe5488bb115351b8e3718f6505862ec454846ed95d22ec457846e396622ec459e469f95e21b6c4d64295803a08540078eb3027642ec607813115621714278829516ae3ae45818631173630cc2ef8876852b13c416189c3035a089c13b82ef0c160a5234cc4eb08be05bc1d686ee833f18ec30f81758aaa05d200ec01d033e1a7c2758699154e043c79687990ec623fc1938fce8d5f432c017469f833e18a400e869917d226e424a86430f321ce44808c03036a0cc45c74699833e1a2e31482888cff132433f454b884e117c204c04b069e101e01681f0833f067c7598215003a309c78b810f09d6151c47d842708be0c9c025855d0ec2392c3ba8d57184618ec88443378c760732195c4210f321e5c3a28e4b20be12c2185c20f1df643f2144c5470b82397a116c6290d3103de72e855e80f735a48659122803b10240cf801d06562ec44808eb905122a7c4d78af50db61e643cf86950e721bd42e788df11c212342678629028640e472f830b066a0cdc308854b088203dc60b868b080a09e430084070d3e1bb42f2807b042e08b2204c00f021e13ac204862921b6109c22f832719e51a3e193856089e70b0c8aa4425851a085415b440b8912401a204c10f09d60854204840b1572109c803845f09120c9c5d28373080630e2205c4f109d6003c213845f064e012c3c181f10ec2076474c8e4b0576189c6944409842a3c5c759813b154630642a3906f18350f4e5a282c315450de631483498b823092195c48d12022ec41448a9f1682173c161892085131704246824c803b067c71a828906923ae41958bdf1192232c86e89a515d613c424d86db0f321e5c3d0879b0e8a392c3ad90631dd21f4c289851105960b3c16883d3018e0af435386af02621c9438384b1084a0de4200838f003a17b21a4c2891c6a003c53e832b9c6a214c0cf4289833e04ec15e82cb17b21c6a0cfc00f042a067c5f98c2105122d5c4808c0f09e2133c6188eb916063acc098900d0e961f048a68c3285132fcc3128c311562171426782c30e521e4c3dd87751aae30b41958c0f0512177c619432b827610bc31d8e9a833f1e5410a819f184e2aac480912d0cfe30a20d5cf9505d1067e10a8f170f2a188c0078143099e0d2417089011d72067c55c8841108629544aa8aa30356123c4a784f10e6e1d543c98a8b036a1f34289868f09da0cac19b80f501ee06643458171039e021c0f8419f8f2a240410a819f18322c240d586e3187209e410641ab89e2133c7258ec51aee3b520cfc2150f2a133c44084f11d6604c480687470e921d2c3ae877b0f8210243c1903d06623bf433f8b0b099e403427887450eae123c28981ab033e14443a587c10c623b3c27982cf1156))) (q (q (ReplayFast.packedGroup 6 0x408a0cecbfb166a09ec16188c91196269424e8f2d21f21e7c3d185e30bca1a543898e3d228e06a40ce8e7c86fb1a2c19242e385c6393a192c16521b601d40eac489001e0df40ea8a9712aa124c53d41d58912003c1be88fb0912003c1be869f0dfa1b8c480800f06fa188c2ef8737033207541fb867f09921bda0eac2c30c7e2404007837d0c46139c19287230a72020427786ef09fa087409881d48e6f09ec161862305de1c2c39484c90e451bf658e849312f90dbe1b78e9286fb1a04773436f99ee0df474b416582ca1904185836f02ca109403a46ed892a2542212c425092212544a2442594da12744a4436f801e059403a90db037a0dbc2128491092a262a212cb79093a26921b7c36f09221254483436f920612744b789a706de267a111c3311931087621084c90dd9075615e90a70ee20b020b2c223043a1f3434f8165157229a455d8a5503aa29ea0b2d0db044608743e6869f001e06f4311816518322c2461c8b5d09921092371cba70926273a0b2c21d0f9a0adc0b2422b8c7616620b2c075044608743e6869f001e05940de848909ce0a3475981f102c204c401686e306a213bc6f9866d0a75087600782230e7e0a3415b800f036e237c45b87550576087410780b902be06640de90db00ea139c31b8cc903e2012c1e083f704561bf45498a770926254237ed0190ec21dd487e88410dfa124c2ef89528dfb177c54a422b8912003c34084e704561bf439b8493139625e47c18e3c8e6f2c645d1873715ad1bf659a8aeb0e6e2fea115c62320321d843b5875d0eea1c4c37e90fd122a08ac38082c31242124c2ef897a9243177c58d49158bbe3ce459b4907931a25641b9896a92072c3c5bd8373159923ee5fe89cd09262e92371c6230dc6132421084b10e961f045e38b5f229a2b22371c6e31689237e16f88d99fa60aea455c00f09ce1a1433981bf0a820ecc7cd488189063e4c23e47958ab204d40ae81611fa214343ca48778b5e388241ac00510591eae09d84c28f2b00741924771803e38ca39fc1b702ba22da383c0a501460b7a03dc40d00f5141e2a385b280eb088c03a430b821e2bea111cca5001d01d61858eb921b61c1c007830b0d0a01d427386730bb2141c314873f0ee213242108fc30e8e088c07a900484471a140df84e702d605c4098901d04451dc654f86490f321d8c10a8b848e7f003c34281bf09ce2fec5498aeb1c8a1e5c725840507ee1a242a084ef08c611ac65a8c6f0c3e2fd41658557060a1cf688b82ba8e0f0de403a43498c5a0d22185d0db00ea2404185469997c2132c5d9430b8e7e1a64264870706160de460b430b899219a41858a9f0c9209ec39e470796822d0c185c5df1de61924165879906160aea34cc6230ee21a641268fad156d1a6638386990c921e6481c833114ed1c1e31187068ee3093432487990eb340e41988b188e7f0de45fd8b35152609ec16186490e7b1e643d186f50e260ba416582bb041e1dc239dc5df0d8e1922383c5df206e23c417190f88d330b0c3118d30852b0cd414a422389ce19cc1dc908883ab177c3e48f151a2d01d600784e700ea2f3438381bd04461cec55c8c1908421a640de833703a91cee00780750e0e06f419b82230e42003c0de8bcd0c461cec61e8a8b16560b0c8b087008e770f4c7288bc0844701d4383800f179a139c54b8bfd176a088c34cc685150d088e59c82c3037a2f8c311883517fd06f627b871a80eb06f44808f1700ea2ff460c8ba50662301c0da407580ea3ae44808f17001e12ac3ac84c908421a640078f1712023ae43ac84210992139c3428673037e188c39d83f7077200dc07a84410e7a1cfc3b3877b0d2a1eac3e48ba70bbe180c11190fc8e771084264800f0d0a06fc27386890a8213bc231846b1d3604c425887470e961cec3e081b506622e9c8a68ada8eb3306c57c85df0eb20fdc5c487c90ed31d8c65b47598d0a1a24277914d17121eec3b187c889572a5c5f18aed17fe177c3b483f709561d623b4c6850d1213bc8a68afd0f7501d678b89010d3e01d455c8b5d18320b0c2648fc106622e9203ac69f120201d2192c5390a8213f43368cc91d2501d678b807515461324210869880eb3c5c311807507ee0c94161867f099210843a08331216a2e9a33fcc1b171209ec2ef87c920da180a192cb45064a2c7203acf170c46003c273867f05861c8c2648421178e1d04381874b064e1be475981311f760dd403a83c08e472c9c60d46e38586434457c8c1b0c621b8a33fcb450cfe2d7a34fcb3917fe2c9c5fe4373858618c416686e286df09ec2ef87590d3e18020dec303001e12dc15881bc864b132481241bd864a24041b7800f09ce18dc25184b721b62a0c3e68199037a06dc0018f67116e0aec0af820f03b207c410f801b009602e41c583c107ee1494240841f06e6299453b8a5106620b34712437386e61da42648723182d1da616186230e061d0437c83310ee22e8a1b9cb1906620dca391cb4104f20b0c7a7436f864a240400784a309ce436c25b8a830f9a06f40db80031ece1e5445b82bb02be083c0ec81f12032087c00d804b0ec21da405c838b07821dd439183f70a4a43f4242835710820cc41b748418bbe29e23e6c00f096e1a0425184e70f9a41123cac00f096e436c0cc81bd00060aec10790190ec21dac3ba87130dfa43f43ca822b8cd2) (ReplayFast.packedGroup 6 0x3a3e30c82a68d4b0f440c086a49adb19bc0b843a7874e414c00d8e8e98af07ac2d746f1882e165420d85d71f7d0476178811d05751b7e0ef8204823b097c08e4595882e139420d41fd8b1e165430f400984b2002208ec2350509003618e8364801305f4027829300123c3434686df001a07f2004c007001204722f6c015013e017a12bc7af1ad9084e12b82130de217b22bccf1918ad000e3838002861315e418483dd06bd351603f81708def349c1b38d448ddf1bbc37b913d093a125c4d04db1851a36be02381129ab711bc232861e98e731cc6d74d599ab236c41c98d5a9ab30e541c78d5886a7012c1a9489d858a2272806c2c1031a0aea296c52d0f513ffe06b87ac9ffb0b0c16289d49fc713c4243842f11193f7e2138ee29fab1be41174fc58802145a581c5d316053f0e21080f908812c0e27483431605260633789809f83175c73247b58b961ed244ec4d311393eb62ef8c1c9f4b174c2ba4fa18b8613643944f9b8c6e1a1a7cacb2f09a627c27c9ca2b099e28fa511c4d3099e288a713c3c9078a0c9c1ba8e269f1f3de47c2c21b05753e0e214833d073214bc3b54f79805e04fc15e42f9827605b417c82bc8f1718843c54f65858e134c3944f5f8b8e18027a7c1f30afd3d360df853a9a3f0ed468f4b2b8c5a2caa79bc63d05593c5e3fb8f1521cd3bf63198fa09dd70ffc82e4ee9a0723fe2767c21b05813b1e00c8f789d4b07ac1414e6b87fe181272ec4e906861162728c6e3005d063e0c790f2919310bc4644e3b89be12f2662c0c5019233120d9c50b0365024626d84e7028100e601c80909c6b010c8294e259e46138c24f8e19809211622dac5df0b690fce1f98f1a8f6f0e9c02090528cf713ac22f45b38b7e19ec3bd85b321da18243db467b8f7e1c0c303867a9b77345c86090749aef14dc06d853a9a9b189426b87288497092c3024d439a86326a671c3a319c5350e0958d009a63009c1a74d298952050268cc319069d341e2c3861e99ef172c2e38a7299e7028c05b841699c70f8488a4cc1802e330266dcf4905752ae655c8c7e999301a40338d60998300ac1a7411982e63d3408c49f9947224ec0d689f8996f1a042a04267832639c2101c1dd04ce080a64cd11b030a05aa646cf53117f0abc023828c8f87178445f827d0f7e438c3e14c8184ca1cc473d4b7f892a135c7ff46c58d022dfa2cec55506c2167225fc61d097e130c191914a888f1b142234c63858a3b1a628c10f207d310e2ef876921cd30fe1ff832f0bfe41b402642d383020f441694c3d859607cc1534c338ee61efa618c8bf1e2a33f22bec2af051905e62ef86290a9a3cb47278303183a1e643cf81811df61dcc34a857d00a605e248ac5df122a0c1413990f8985733042d94c299d2e44e2613c04b120103b602b82bd01da00ba612c219001d0be617c8672984313443944c1f859608b2125c24b0c891d4e0938cca8c57016402b861905550a9615782a482f3178431585bf0ea615342da90f521f20f5c2bf81d102f1307613c85cb21f105e60648178911f001444747eb858a1faa060c62f0181046e093811a96ff18dc5bf413989c204e2206c08b0819141e2e085068f5713843d54c078b8243f2344c6850d112fbe7ea901a8f4b13443d2435589b60d525ecc4dd18850f0e0168d0687830f0c33883c0823705cc08d4bd58c461ca25e5c4cb0e012f1e0248eb702252dfe251865c96e709f47354b5d80920d325abc5bd0ce52cae7ef86449617336c5bc849717d12c262788ed4930301bc0368980960701b403983c695fb120c3b8848095db0484155409181960242564c551068215d255cc12719351cd639a82ee956f06fc7da4ab18c7a1672083c4eb020e00ba555c0eb02dd2a9e01781370579233e31f88ce954b0af40c388b686ab13dc1aa4a91997e43246404a8b868210ac22f4a878c7630fa541c06f00e20b0253eca7d17da13445da4a7d899e13545e54a558306072a4c0c09f0152447a480c0731201253e09b810502dd248606c81ca8273041409c816e922f10bc84744198146106248ac2cb1c9d241e025857492073b143e24901862a00ba47dc9171919046e071811a91bf049c66348c986420e0a455d08f10831b8c63147cd8586449a3cac26d04091dc61f783648ed70e041df437d89c210dc09c837d2296130a1bec4e106fa12fc1c281391d39041e083813722491d567348105051903be15580ef0c3d1cfe231846b1d311cde082802e8e5b02dc1b2472388e61bf6233861e882b0f9420a46f78dee260424d8b728def125424689848ddf44d48078b7f17d91bb62e1872c8dc718fc61f469f89d638fc017810708b51a2e04590588cff139c82244af81d6187a255cdbb0526379a206c4ed1f610df627084bc864b314482e430399c61f4a0cec2d71f1d05962738fbe80f701ec75c807500f6059400784e709121a140df853b033a15020eac5df1d750676277800f037e104434288d3060a350c15d416580ea122403d88ab02ca0c0c47d4165801e139c03a848900f61a140df853b037a150486d84ef07ee22ac18184ab095e1b8a03dc075091205940ce8901081a003c2738f23084e18fc848810d08b23a6c86a807b067a1e520d4c62919d5067686d807502ca0df40ce8a930dda07520cec07506fa436c192800f0a060e340ce84951202188c4bc89af0586)) (q (ReplayFast.packedGroup 6 0x196c69e88610c5644f401a865b05021aac16584890c921e8c38987cd106a18ac89e80350cb6315a292c4dd20650a0689e862b0f4e00d20e5c7cd05960aea057c0551a0100d63f080af0142015c02a803503960a048a788fa8503223c3f087d5093618dc69e4035a1720a043f0800510c202bc050805b00ae015401080130e6a22b40e184e7114e09f464d8cfb025231fc66b81670a4a149c6308cff0ce63f0401a85d5069e33e2456c0550fc200144308057114e09f46a18cbc8e6b01540028861228e3402140c7e110c202c4050805700aa0a0441a82771a8632f400f862b05161cd200fc013003e07c239ac0af0142070c27380a101620a0402a80570fc2218441a82771a860b0c89e80050ae215bc230867f0fe622b424a8734a29f0a2c315514b9996052c638513d800a218489e914784fa229a89ec0b101420a1c02a8d04a22317046ab506989ee421a774c5d50cfd34262e68ee88def016c02c80570dee40a2315cd090c56015c02c86f7211d3426002884710c202c4057805505be0b3468448b59a2e22be3df869522b9222645a88af111137d62df85dd0bfd1aae02c80570d551a462e9834309d21a42300cfaf0eda18026f2c4eb08c1377e2e490689b7f444462e4db3895e113c1d64dab8f0637d428348bb80de22ea382cde51b561c146d94d9b9b36377c3828dbe9acf01940358d668b67177c2d9513ba1be394255dc27704fa2aea89cc06900ca01ac6c151379c7e117a728c8cf1ca144d6124866d0a8144ce30f8437886e10d401751178c3a445a898c2cd058a1ec20c2c4db0d0210bc31b84f7030a1202897c681094614da1cbc5c9065e0e5a777ceef0a7944b609f843701e544ae05180b7083539367228e4d1a2d446e88d8e909b6f05dc0bf8db6a253013c0288db8a24f10bc2404d8180d201946c051258116175c6f94efd89423972302c4010c0934c600a8d308a9b153477e4a03892a12745014c75825631d2891c5bf0f61448609080f2a2371dc486f41858a76061488d47b9809615c43dc48c5859a2312256c067095a0f5c27a511f884e0e6288dcd77038614ea88cc5851ce539d62138e7507313b462698ed0a22f03cc0ba4f959f2a135c26789f4a22b2f942e08be8923b24745a55109960217045834dc39b8627042e089ca9b87171c2df89be9373370c5a58a3b034226e2883c9bb12f6069c49f5101925e43fe4f681ad140d43f63b88482a1c7100c1ff8bb6a167172c8ab4fb38b9a3eca7e1c4c91f8541c631790708b6b16fc2da437d80520df203dc55b00f501d62ad8074a0bf138c8714f4d8d0a3d32765c5d71d953b6611d8ed88b3b18ec2ce43ed87da3d1a7f0c4dd1fc13dd60b38f74a027057482f4cc980ca3322712c4271c49347e0688d1e8787009c1e1407986ce01e2800c2c3216510fe2e0843e99d316fc67444438ba2110a7f7c5c120250df600b837c880b172c202483b8b9620ea777c4db2001237e09488de8ed7137c3b54ee189a23fba692c50322011bf62a890fe8ddb132437643a9819a0ea21d6c0471dc10c560228315075a0d3a284c12b0a111bde30d82aa844b089437b836b06d23492112c2250df9370e6e181a3035a27ea6e1cdc312f13ba62688335091a3ba220ec49b083a3bba7e2c4d11f8943e62508124a1eb18dc250865c99673f0400743b187623e62223c0f9088d09be31a8cb3215a09bc32950f38bf60bba860c1a7218143b67fd82baa1d70ebc24150378b9240da86cc1ad091e436282dc73304fa416c3df50e3894a116a42ac68509ce21547de46c78d8e1912761c4e71d853ece26a8fb2a1ab03e48024f4d89ce3d32869c5451df91c0616385cb0e012dce1628b72a1930b1438050afa15e0e62860c7332182318a862c5a3219d42ee2df873a987342ec61b85e7187142ee2ef85e1186942d61f3841aa10717042e78a64a0e315348384e59858e01dc26c8e5904650a4613c829099c7188c3128b748ed3171c2ef87690f052f5e5eb85fe88ff10a48138f23093e13dc1aa8fab1c4a03a466b831519c611fc29c8f6f0bde420c3e747c789961f1a857c537225e14ea854c54f1dc5429624180e7110109b615482ab04da1b7a0c6c20305760b04136818d05bd064e32a8672824b109c803845900920d3c0158319062611f424181932122049284ec4d313ad3a3e74785988e3b177c38e474f8e9e2dec1978bb2844717041114d239a4a0e446915099803200a40894f35814a3cd2849c10b020a05d2844c0491f193c5678a8782a0ef0f2426f838b0781301e2ef8c06808305b4020816aa0eb011c021816e99cf0cd46734d2181d63482837c4fd0a7241961f18484a0c715d42a88df28d5f35a4357506181d2050282fc0e9030605027bac0cd011f0104047481b886e10d473444b1898e13c47ba84b08af7171c40d42918b961784148857aa06f10042ff432386460e227b1c1a105d61c4c26c866a9dcb068484c4d33893a03da53fca7f0c011bf637b8d32813318e434190cf1dca3d8c154830101321bf281ac5d7082d1f1e1bb87c709653a0e06e8e82a04b433465f4e5d884e3972118c2c70ba201dc26c8230a04716fc895501d826e0b0411d8168a0370c9c1ba840ca0330b343e6500f8c36043c347867a9f273e4c26b84d317d90f1e2eb800e877f19bc33683bf078e0344046421d8c4a0872345c5d70d15) (ReplayFast.packedGroup 6 0x21144248e691ebe393c18185ff04a20324169409d9e5a02743cc8b99072a0b245ba81171a9a282208bcb750f2e392c5cc8629130e2e5c24a87f71fee045a04ecf2d1732199c04e8b7505931e5c72587991df618a41648b95172e1fdc16582bb041e16d42a18fde813b199c5cc82e3013a29cc1638a09172e003c0df8685122902763348f2d0f2e392c3cf86950f323bec5698b990c520b8c04e8a09172e1fdc16582bb041e16d43088987092a4352164c7971c961e6477d8d57172d02761108667112e224c31482e102860b244c38495172e177c3fb914d0e7617fc16882cf01920f4404e42e385c618b44168b1516363cb43cc8efb19ee0b2c15d820f180e2c62425cea1033d20b6171882d10963cb43d187131cda283c6318f0383422632736cf2d0f461c4c1668e4f0f3618842e385df1cda19a40da4e6da192283267bcf2d0f2e392c3fb8b18905b2f241858cf705c618b44168b11161e2bec07a864712d520b679687990ec620b46c8d0e7174520b63cb8e4b059a18b43fb8b850c5a0b343cb8e4b0fee42ac2e387a30e261e643b18b09036a0b0c53b8b8f16f22e7427385611fd218ec4164cf785c62c54425c2cd0b4b2e6467b8e4e85c72b645698abd0b8e0b8c2d28abd13c20b1479690570f3e13146c98d9109b21a5483e8acb1096292473490b29097212c73485d71d0e393c7c182cb18b916964f082c515b2171c2d28acc85c70c2c5e482e28f4f04ec7fa80af032a22da171cad915a6171c3d38629157a39a417186c69cd3177c56b4e47884e138c7234e51893e447a723cf23093e42ba722c4e50a8138fe04584ed02d90d76278835c9c671a1c732440b821e13ac2054e178d0a3c8267bc5df172d1e9e3d390568b4b135c82b41b584fa2ab208bc7990e8a1ce45ba8b810992108464781b51eda045c07a83270b4a1f8242ac1bf208621547a64b71959a12544ac47358e6a31ba2d2c4ed0b492d863fb8b9694db2dec5878a6d04f62ab23d3cacd09922b3a08bc79b0f32338c08b87290f4e2dc45e58b608fc31f8467b8b989c1f1ffc6f2c395173136fe66a82ac9b67012c44247438e8612d26d5c427033d2d8e26684d916c528062658a009b2727842698ad09b2327842668ace9b1f363c26c84d316c9363e50384d11401230e22f842d08561cde0f481e3005d0e563ff85bf172d070e05380b70385045e08b873716cd01160b8804504890e4e1c9838f872a0e441c78d8e872b383c1ca8d9080230044461838f072a31a21c9cd931c2e0e4c7084da5a0a615026a1c6490f321d8c80780f70a86109c30f43cf821e37941e7804b2119326638b8c989a7b413c08784eb1f8207a40f18ce51a41348e78f8140800b00146d94d21800a44da45dc00511753426002913a99fb00148994437800a10da66dc005222d335e0028e50993700146df43ad800a0eb242ac00510a9206e002881a98ff00146904175800a05d20cfc005033d31f600290928d5f00143574c61800a3c0a12bc00504ad309e0028c2698bb00147c74c57800a3de260fc0051fcd2aae0028c5c954f001466d4901800a2a9a083c005020d234e0028900908300144204755800a1d52455c00511550676002819c8d3f001434f401d800a00720e6c005039922b60029084914f00147a443c3800a0f0a450c0051c65226e0028c7c912b00147db488f800a3d5a446c0051cd122260028e6c8177001405d402f800a00ba442c0051c7d21860028e46908f09f441dc2c503420bba41ac2c51ec520b60f48f8d081a426c89247ff8b82171c5d147f39ffa27b41638a568fc3173c2e38a788fab3a1c03d47a7899213545b147378b9a17045b54701835a261a36dc669066a1b6c306860f2012143a37bc5d70739013626a83351a121834307900900991b6e7d98ff88b4b022c206816f06ea43c2289c5c71e490a061bb8daa835f02fc0b981ae845b034420b41178b9217345cc40b380860252058cb7d052a2e6a057c1e900ad028619a8b0e80b71c5c8434059843613b40458059062e0c847d84059800a2a9c01782b91555015e002903b1fe6086c21b4055867a3bc201ac00502161cda008cd2318c9001601a8011056a004425b80050022045c277888f00b6015c31b8fe28043174c7b4401f89de234a009c6851e21004669e80350fc2001402c88470c5a00443f984951c8a1e643cd87390026223c34288a7003e1ffc2738673045a175c2ea88a1111233ac44a401f806a1a1424a86211f86135c4468fab09b61c0433980211059004e3f080110fe612540028059108e140c26784a71c8a1e843ad805700aa335c277851303320a0486640118fc20014008888f0b4a20d4116849b016602c40508013114e106c142801f107609e444284e906860f24046810f21d202ba2d2c1eb0fc2001444a801100b2211c44786db0f321d8c31688a70b5e171c72f8cfd0a86169444d4011800a0164423862d006a1a142718673045a3f642eb8895114222142a38010854b0e3c1ca8da4845b16f40028059108e18b441a88a704f21b1c2ef88a080b31f84116805b00ae109c31f8483205212242778c1f00ae00d402c82a4845b00d402c80570fe60a9424a8035059608b427786f68e6b13bc7a64021816600842eb83848def0abc37b46ab83f60392315c2f50ce5149e31490488503015c02a828b11f500d689e862b006a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ec6478b3c9c9b134c7b64a458c5a190c3d187130f3e1a5472689cb1a8e2912533c5c50b7e299a7f3c6871d9537d62018df4979303d45e44bc388062f0a7c1cfff1a293c9616282c313ad2eb65ec895e942b3c9450a4a37858a351a4dac9fd035a28f2401ca37136a200c5a3413d804604f2132c54f175909861308264813b190404e48458c32211202bd06700ad02be83380ae809b123402647d589da1f520c2c4a3030939d624f8e7498af136c62b41b3818e06ca5f3d04f17cd3b0e3428ec2885b413c2164e1b89c240b21bec02b06f9350e2a88d429acf019c6b34d03833a2a9a159c4cf1a05026615980989c2b18dc87c4ce78b9a339a615c5bf1855210630e884084df168c1374c5d8ba6418a62bc66d1f050afe15f8c56987f173461f41b382ee06ca621c5c7188503b615f80ec95ff0afc62e4549a212171c2df8afe86530ca42a4855c923b26e42e08a37136a200c48e4a3793ee24e40d68a369c27384c70a83671c353f967f28495092225aa7f2c96f093a2c3a7f1c92d058e250a7e2ca5b058e27c24eec9dd14ca0b1c4fd49dd85860b144ee4fb7803602240248df29f1f06846314ce583d233927bcc61f0f5e113c5ae4f63884e3c8c7128109033d2dfe4bd8b3716fe27f27afca83051a04246d54ee5892212744d34a2797d2134c5134e4d859a393471e89dd1dca25420e6ca8303993d3620d83c093c7278c26b84c913c9278e57284cd13c522067f28f4c86c300ac1b088809eaf42f45f24f4da1ba2fa2726caad0bf639327a4c1bf09ce2adc074816c83e70adc14681e303e52f265f88c8f179230320f9cc7d03e53cee4df915f12e9268e4d184d712713a3e2ef8e4c984313246104be7821e19ec0f78e8e9473247c81e890a909705d44254a25944a133c26b8a38944b2f9c2698a249e4b131c50b4f219e4228a42698bea9e43133c26b8a3c932f24e426c89969b23258c1668974984b0aec80682de95d30af415d8135184a02ea09ec2bb057a086409e80ba823f10cc08f813d01e524566c88ae88b6b16d448a8bc295c304fc8534add95ba2b8426a8ae695bb13442678adc910310c44404f11806a0a320cac195032212124f3c9e715ce134c4f145058cd2141276fd0831dbe2d4a771cee30519288e05a821f14453b8e78f8dae90c345444304a2385b20aea1caca23072a2f92747c1e7110910b6275810f1516116c216888c94d739b453585c314ed39b62e285d116d539662eb8f909437396450d84cb1465396626c84cd177d326e2a7863b084e127c712911f0682326a727c0d11dfd38ae16687f69c3338645d185c514f138662df85cb14ed376e05a82d911b1279e26b89e69b2313245784d519a12414c0b84d259a4a40842648a989a870cfc7d24d3d895e044a684c043008e05c267bc02f183e233a637c88508b12a162e585c915092ca659485d114cd2f164e585c512a52d8e5b18bc509aa2f9a5d9cc6f17d613445d94c6f899e4562610c4d5177d30761f382010be527b629f90b4936f27e40d081a7136d275688089ed1e7227525d7c88d0aa222aa5d6c5512235072605380b703912d8e26784d1175d2c2e6708770940b17346104a01805a006c0f8491589aa2f92425c4290c3d212616d82dd01750f0e00d83c28d4b044435247018e022e2a422c61d0b1e121a416ce1908b51e86712849f069e447a39dcdb121321cd60908d088db7174472c46a5821200ba132c63d04c6099474745b589a2133c5d6441d84a21a921dbc4370d5d0e5651184d7146d0a264f084d9159508ae1628d4c83e731fc77141178862067a04ec09d0c52045c1448ba2822f3cb43cf8773022e1f8404e862906062b5c53b85af183a09e41ca85db1e76397c0f9854304550c0e3cb8e4b0f323bec60389110fed0be6074811285c7221402a42c996c6280450241179e5a1e643b1809d1b220b24796879f0f321d8c04e82e30c42171c08b872905f2175c2898a0d1a9a134c5bc8b8f0d0a3e4217cd0e716d61364506411785c60b8404e8f2d0f3e1a542e3811705921dcc3cc866905f2175c2898a0d114a16bc7b48b8f072a0c0c27481e91316107427784f1170a10a442543038bae3da42e38b79161640e419385d71ed22e3c5bc8bb1170a3b2c217830316162e3c253898b1c4210740d182f505fe19dc6ed430389be22942eb83030bfe13bc1fb8ea1079202240cf4395876e434c5ce42f9813a3cb42e382c90f421d6c3cc876321ce28345b582f9072a2e3c4c5849b03463f121cac2e309c63efc342823d05760b2c63784ef1c8d0be63cc876316f23fa42b042c99e5a1e643b1809d1b220b2479687990ec6027417186210b8e1ca4262839521ce2e3c2da84c70bae022c17c8b848b6b2e3c2688b6a872b171c0df8685122a16d41ca8b788b6b131426484d5170a2dac09d8e2a85930b24275809d0c521b6c24485b5084e11641938ceb1aa11b6e04e86671a860b222dac2c905c6027479686670f321d8c3428395a01e34f2169c40116d10b267968799013a0b24168c7631b210b267968799013a0b8c16486ef05c602747968799059216bc25381e900c2353a167c5df206d0b2633486670c52139c0df8685122a0b2470b827304960fdc2a0848916f240e419384231fd10b2633381bf0d0a245482182cb05b20b5c637873509de1224344801d16f21b6c5b5411795b2) (ReplayFast.packedGroup 6 0x12740da80d30c5a081c32287a30e2610941618a6c840f00b47f281b581a618b401684890c4206d4103841f049a10d432287990f36109c72e840b208e1314164845908fe08cc2828fa11329102e2e285c3128d0c0e2df8bc4849b107c10381b501a618b40168943125a3f8c2e284891cba41244b64207836a034c316802d0912081c32287990f2e1d8c725842708160c0c1268ef0860710d43168bcd0606411a21ac2c5058624a2181c6450f361e64310899719d60c9c5ec82c985923e842668992859324d45e58930840f0c0c0dac0d30c5a00b42448641093a126c10381b5086a394472e8a6b06161fcc23f82c91e6110d631686450f3212243108e5d14e22d94161800f1f42281a0dac207005a126c24e80d30c5a12245898e5d14ae219473686450f321e5c77d8e4b03690d26772898c860718b44ba8645060625ea159c96f091a25ca126c3270f060aca119c937092e24ba103c02d093a02720dacc9b1aae2c5a0abce2b134d01d62e19056805b190415b802d00ea2b144b286490f321e8c39c871302ae294413b87cd10760b2c4f48a6f15d60a347fa80f5191e2bd20abc02d00ea259456286490f461c4c0ab89e9107609f45834157805a01d432487990e72216432082b7051a29bc07a8aeb191e1e9c57a4075805a190415b862d0c861e8c389807512f2055c4a882770f9a0b2c7fc88d905760af412f87171bf9055e016807512f2190415b8157127a0b1431686430f461c4c0da89ca82af1ff431686430f321ce453789a5051a07ac0f180f51e2226fc6478fb3135e2664270813b086a0e042614075805a01d406989dd148a00b403a80d313ba18b4321879910f61b2c32082b7051a011c75980f5026203a40898207069227ec4dc8b4b09a6055a103c02d00ea034c4ee862d0c861e6432082b7051a011c75980e9022629944fd876316a63b7c47f8e4d064e39445a540d38c820adc0f586410b5e3c6468a40758c820adc0698a6f00ea18b432187a30e2600b47fc828d1d6603d438b813b050608cc161820704ee12aa119ca930c8e2a7a103c7cd1fae0ba2069c1eb00ea18b432187a30e26034c0da802d0c820adc03a80d3083e081c119890d0c5a0a343d380f50c8e305a119c62d0c861e8c3898233036a30ba119c62d0c861e643b1856106620272103c62d0c861e8c38981b517f5034e32082b7005a18b43218a6f00ea1e7c37480d3185e09f410640d38cd2199c31686430f321d8c32082b701a60a3407a855f0c224012069c02d0c5a190c03a879f0dd219044668bfb03d209f471c81f317e901d6316802d0c820adc03a80d282a3174c19f876a81a70a3475980f5021e04ec59a8647168101d60168641056e01d40f58b5b10f62d4c2e38a6f166a415c26487a7168101d6016807503d62d4a03ac6690cce00b431686430f32190415b8a6f0eb22cd2016c02d00ea255c0a8896680eb00b40698075046619243d18713049a09dc41d8206849b27444238a5280eb034c0168641056e08cc32487990f461bd43899103050601d412682c304ee23a43e6424d904e294c3aa827d0036018467a4075a20619243d1871314de01d416187cd06f23db41658ff5122901d603a8a4e8467034c0168a471f5a2b1a103c15113d5034e0f580d3005a15241268b0102a309f485d40d3805a0de40f58ac2805b00b40698441040e3a3c31686430f461c4c3cc86f5127e254c5e282771e7205444e34207840e25ea069c7811d1e1e0401680d30c820adc2208fff0c5a190c3cf87730c820adc4ea8faf10ee3eb44154151858e0544119482b9056326a4eac62d0c861e8c38981c713aa3eb480449d593aa274c4fa8403080921d60d18a5e8f0321d401684410f0218b4321879f0dd2351c4ef82770419268e2a78fde90ff23e47e3882090eb00b422087810c5a27f45338e4d169a2dfc32082b71ff920fe0d089b4840f3eb44a1402d90ea3a3c43a80d30c5a190c3d187130c820adc220802d203220fc43f402d850619042d68e0104ee20fc55987551bd600b4103487581a618b4321879f0ee6190415b844110ea3ebc43b8fad0c820adc415887f8eaa00ac00d811690ef0a0c2d68a6304f2380243ac641056e21fc3aa802b0036018468a81170b5911060f580d2883f19041854349893e326c2d68e2081a718b4321879b0c820adc31080d3168e0d2443b841f1b8624e44ba89a32191107e51b862d0c861e7c3b987990e7227dc5988b5510ea03e47e184d71f5e110459e8b51083e0d547d5863b051a04fc84d83ac90ef21dc0694a379d1e28dc5204bc9934e08ac49f4b47968e3a3c5e4834901a618b432187990e7219045f882b7051a03d464781bd18192f2665280d2968f18b4321879f0ee60d245aa8faf16a218b432187990e7221d432082b7051a3fa408581f290ef190415b849f10ed034e32082b701a6071c1a488030b5e3762159cf3b1381034e320830b01a60d241594b2583c63c42159c641056e3a3c31686430f321ce45e4828c81a7003c32082b714de18b4321834916aa2d1c59882b301a62c92159cb470c82022c2eb82b308423f9c59e40d38c5a190c3cf8695059d0176783805d0076034a807c1fb20e13ffe0f3828d1ffe429a804ca5f03463c6465f4fff83de0be27fecf23093e00ec6884ff99dee080c15d468b8846234c3454fe994de2cc41468eb301ea)) (q (ReplayFast.packedGroup 6 0xd9447b4011855e026c30d86531d4e1ea417984270d620a2c541863b0b3a0e144d18fdf0d6a052c11081e919ca17cc2cd847119b60ea48948c9118e234740198cad1a92355412e801102fa074a0a5c61b02073f4c84f409b884e1ac41458a83013607bc0f580951346052c2b583410c3e2234070821302060c1433790071ab611cc0d941038d62026c0f581ef012a268c213814b0ad6084c5418341111a038430f8573082610e414582e10c561144188847b08f2040a109c0fd0ece35520a5c09b03d607bc04a89a3084e1ac41458a83056a0b8422f86710cde2b24182888d0596038480f8489082610e40a58cdd08e211a4081414b81fa1d9c779882a81371ac414582b5055e052c28f82130442078c0f482d9064e33041a78ce511a60c4c20980fd050211442358fe107ea0f342398d53061e32446658eff0146050404d430f9a3a211c18743cd88262a0c17a8f7f01be0672140d03f06221d9c04e8b9b17122e941408b6e85b3407c47b846f1ab60c742ac42138a3e109c2048a01203e23dc23786a11ab5052e541863b029607466608ec704ad052e14584270c761ad43588a83056a117c33783051fbe150c0e8804303d22f3420980df091232446388ccb02961ae466e8363033907461458525084e117c7ef8323055e19bc1828ef70c763a642bb86b1056a07c411082d91dfe3b64209853f1a9235546828cf119be35042d883cd0bf6074410942d9882619bc18286710492037c13482d911360d8c66e809d17362e944528c43174d1ac654182b5109a07bc0f385670d6124360fd893a87bb3d2c09383dc909b0ad42d746b9941203dc50846b588ba187c0258d188d6316b420cca87022e00ba0d9c43905160b8420c846b0826040e6488c711996052c01981030d621ad435c86d9023632ac0d98ca6883340fc1888485083239c2351c2b50b590f764268c8a87b735646398dac86132ae41ee81271956328c64b8ca1195e31641ed830887bb15e463d8c93190a321c1ee830986121c7c35148f78b56104c66e809d15b622946f78ba0813732ec6a0809b1959209e413895491e3353c474cd2b06da352246cce8520ca105a212c425152e124c4aa48cd80560d42006c46f0019231e27688c705fe3a1a22dc87b069634c4763810f1b66116a452cba716de10045c9487b89d613b41a548778ea632b2430d0a71446418242cc98d12fe10044c24847995a0a4c66f482b974a29ec5b78a11174e09e403b85df1b19209e4a888f112a508c604e8a7b17362dbc508862304610ff61fe89bb07fe26523d9c7b319411ff63b38e228ff33bd47a283008f6743bc651478180960d3a3b5c34109851d9e64e88f68eb316bc68a43fd87fa100c4cd443b887622923aac2f905811d0669d8d108c5b02744c7457b927e24e44a0892b126618b42bd4307856a1a0c183404980920d4239cce790f651ba611d82c08dab011c74c861f075a15440f84699939a272c4c589a5137e18a42bd4407880e0d42323c68505b23bba321c02b0036044a30dc0a5016a0712308c7d1003a17622fcc235228517166328c6b06ce319a2e0ccf906ce33ea2d8cd4119e216c46aa455f87ca14ea2a4c61d0c362182293c0dd1f51141e2ef8bd68a0b174c7c844f58aaa155c261c6a5051912ae26b80f906623b043e4449b89ae132451a42238c46088a24bc28d008e3a2a248c58f055512361c98b6a88ff19cc2b785a888b33a9c66944418c4a1c0c3b383310aba18443a0441f97c21334514440b98421a62181c4d109961364516408d96060d0c27485d3151637cc0218d2103ca023405380d107163afa0d2c1a5164213344f742c993e2133459642b38ec63bec3c18a810a0d0a2626684cb142d094e5918335165d0936159849b092a2cba119ca27099e135c51d420780e201b480a41f3885e38ea0abc4d702ad06d623f8e508353136c1aa8fab09ee04fc73f853b1ece1212050c32f0141069626c84cb13e5066e7ab90bd099230020abc4c913e5034e1a1852480eb350c446402d805a01d40698965093a2b5a069c0750c5a034c4bc86450f2e1e8c725871302ae26940cd893d058a135c68b81a91559066e03a80d3005a055c4d2848d0c5a25e432287a30e261e5c72587f90ff6050c1668d170e660f7c0cd8aad1656031412981770da9066e06980750ffa18b44bc86450f2e392c32082c312a207a44e590ab03e627120abc62d00ea034c4bc86450f461c4c3cb8e4b0ff21fec320830b127a0b140ab850318c6345c3998aad033606941ef825309ea13340d4c9cb0bf2415a0abc979127a18b432287a30e2626e463140d381a600b424e80750c5a055c32287a30e263e3c506415780ea2c62069c02d092a127403a841f16f101d601680d300ea055c4ae849112b1055e069807512ae00b424481571cba256c2e1841f12560b14293415781a601d44ab802d0912258c20f892b058a18a42e08ceb1e620c9c2668bac80eb034c016849d16e2055c016849d01a612240d48abd1cba27841448acb058a01d20d4c02d093612740698ad11ca20c9c0d48ad282af00b424e80d3083e2dc2069c62d01a606d41198157040e19143cc87971c9609342e28e2b1791093631686450f3210d44948949060635320abc233036a034c316802d040e19143cb8e4b001e055c24884250586171482384c9037a260a119c02d092a) (ReplayFast.packedGroup 6 0x1f4470b8a8305ae1844004828b048e2ada070c28b1c6a2ada06fc009056a3b4c06f8ec30dde21346a740df80123b4c54182b5082606fc27386850a760f942d780df08f611d420b80d1156e3d24085819f19c23e7206fc2b5055e02745cd8b7d052a34aa004c00905e206e4070800905fa0ad406f81031cae175c7c884a68207002408182f10295037e00480e1020606bc35882fd05f60ad472281d30bae3e4406f41d382060384145804b1bf6101a0d7c3b30761040e07086b100120bf454182b5020601d46a180210a0a3dc47d28433094e3c4c30c854f04ca30a41e08f9d04ce3362081c00905e206bc070800905fa0bec15a810303a60a2c7898a0121d20f04272853d09ee3a5a0e9c0091506047606e877703a5040e070800905e20bf417d82af1e263c7c08e83c1057a1c5c0fa81030406121208ec00901ba0472101c7cf0636051c1f4863b224e0e2a0e9c285016a340a0d9c455178d038607081eb00120bc407081e70e790386070800905fa06cc1a584510ce6090c20441b380120bc40d7800905e21ac407081b303a6337423784651d321cf20e9c009055e09cc15a809d173628445b78a7b0c461b6a0d9c00901c20bc40d984130fa2070611c82ba81c3002417880e10373079c0f5873c8367149c00440e180120bc40708409035f08d415d40e180121ac417882b5055e038447882bb041e08d411841038a8214e427f809081c3002417882af01ba34e415d82bd04be1c5c4478484812b16146ad40338c76044c63f8d3d01ce1614243400d8c763ab485240098d62003414582b5012a0abc7fc82b500660bfc17986b1001a0a2c15780e102063da472b85210a6216f478f8f671a3a34146488cdf1a9232b44238d5304a203240be80e307a20024346806b10ae3cac42f410385fe186c2538f910bae040a070c2b500661ac4006828b055e37ec07084388353012c203411986263a8a070c28b1bf60ad417f82f3055e34746488d4f0dde395c78f84251ece32b4423812912ce25947d6896880671ac4006828b056a00cc04ac81f004206ca019c00d05160ad404a83050d0a00cc87484a700960cf40d781e301da0ad404a83050d0a0034145803321d2129c0d781a9055e3fe4541804b001a0cf40f1802f0516038435882af05c234746568d05192235246658847198a1d4c4ac8967080604620d7c095060a1a1415a8033001a0a2c874814b8096052a0d4c095060a1a1415a8033094e003414590e9067a012c0a581e301da0ad404a83050d0a0034145803321d2012c15786b10cda347c0a5824904060884187414b846e0aea019c2b5012a0c14342803281bf1bbc6a740958d6200341458a83056a0abc17a80951e4613947b48e5708723c7c77c80df029614f4234846b0e7e095c66e414b8822103c0ce40df89ca3c8c2a0853b077213fc27b814104ba23ec1d4409585ea00341458a83056a025487484a708a2012c7c88e8703e20ef41d983ab1e3e1cfc0ed80df1b56356c07e83f50339025615a8033801a0a2c6fd814a801b02540f381ef0d62003401981b903820a2c7918a83002206a40d7852b1f7e15cc2b482131ab633720d7c21306223dec47841a98a621ce420b857307c611ec109409585160034791834b0d6200cc15a82af012a10e4478852b1f7e074c2ec4095801a00cc0e082af0a62236438b902e80670abc12781e703d600cc38b90a68067093c0f582e1051600340f780951506079c00884730352084c16c82811ab61bf40708cad08f232446388ccb061200cc0d74281801a093c0f581ef012a2a0c0f3801108e606a41458685060a084c06f8eb11e46337475b828103390b6629c8b0b062106a60068685060a093c0f582b505160abc77b81ef012a2a0c0f3801108e60b2c8538717035212243e8851d0ae615a46ad80fd1aa636dc24e82d9104e0c244a08fad127d0b666a98db705b1127616c8309127906a6541800d0d0a0c1412781ef03ce07ac008847305160abc6798eb11e4606a410982c1028200ac75b8f9d08f730ec6a744739506093c0f781e700221a8a1eec3dd0f65093e157800d0d0a0c141458f2315060ad41a5884d08f6078c0f48439049e23a466e8d4f08de11c42328d5b1cfe0c7429285590d32163466d82b90b61093e42682b5001a1a1418282af05163c8c77b84390a06393c24e851d0752149423384730e2e354c30f8355064631c466580bf02ee341466f8cbb1a82093c02884ac87533c8c1d4449d9c9e0abc15a828b001a3c8c3428305109a10e40d485190e2e0fdc7918d4f18ee0fe4249849d17fa2fcc6218bfe8a331f8c6798f2308721494837857b082e034428c843301e60ae478d85b10d3114660a08c7688f7003434283051e3e3ac423d85d91f7e1f4428c86468a4b21dc648447b801a1a1415781a91d66376c69144798ea6324221cc62d013a32445be80f914210ea62bd8309a296324216cc3091995097612e8c7707f1097624e825c850302dc27e8eee84bb124c63b8a2a83671bbc2538d4e801b0ad400684a702971bbc3588d4e8137079c008c54f08310036358828b01360bfc75387a90022052c109800d0ae60d04339836508a20c42006d01f001a33720a5c011055e026c30d86531d4e1ea417f86b105160ad40a581e903660c9c1a783130502114433981d3847a427a0d9d01f001a23da0a5c4091402))) (q (q (ReplayFast.packedGroup 6 0xcac144811288b710cc890407180e201b412444598c7a36c424b80eb1a0e3d42228c331065e2c7a060c0c116c510fe16a82a6810f13b404388ee8877043c2a542b38bbe1fdc28382b30f75035e06b8eec88731ddc73d4435843202ea17ec10905f910ae0648e7c884b109426384cd1479109660284d31465009e015802685af394416b9090883f0024016432b86062852144c4c7051101562158054822f13241954027804e045a207ca830f4d10262668742880f0b844db43cf885a0f3a02cc07100b102be26a8ce6803f02bc00f8ff487eb17846ef426d824209b21f4c5cb0b9229621f2c55f0a810f362e88bbe878316fc5e943bd8bbe1e2a1ddc4771e6d0ece26d9068860b0c142e585c914950e7e26c839e876318ec55543ab9b7e0af21a4c3491dca12545bd43a98f5e0c421c5cc1f19f90e162c290de86a71ebc1a94355858a3b42183cabb16be2aec18341ab858606aa17fc5cb05fd0cb685380b51c910c6e160900d1a450c4674c8fa6861f078c0f48cfc860f09e4534430594a617445714301860228d42658a1c860313642668bc081a7078c261408d81a6023217fc2790d8d0bf60888daa85f713b4892425f8b96097a17ac5c119fd0bce00e8e9285e33e0c70941b387fe2f0a058c1b301610b8e1fe885885b3044417186a485af150c7f542c9922e3aac7d542b5865a0cc450c42038212044401787af040503066188c3d0181099e0d6826685670fdc1594295883e135c2648a3285030a0426b84cd15190a16200889c8503275c26489d884d7439460284c917d5099e0d089da835306a413381ad147d099e4be81a913fd099658e8adb2262284210fc94109a626f205ac0b5043e40320c8c717116e064415e425f858645aa12ecfd31849093e22a8212848b138c461423987fe4002118c9cd0bbe273a0c3c1871281084e32180488407044463741c98392334a0fac0b91e3609aa0e9c0b91b8d07162188f6a83832fdc65841b98b92171c5b341b3836606e45f941bf89362f8c2668a2a82af055c16441b9865a0cc45e741b3865e0cc45da41af9e4a3f120d4c1a303422d3a0c3c9bd034e25f208ec6810cc1044e2698bb681c310d47f140df936e25da066c3bb09ae132449a40099e320022009c31d0905004623382aa80130044066800900260594121904300263ef41318855050a03740678689156e3d24231846b0da9033606681eb1506004406f80cd0012431c592802b003610c40cf85a881bf00440048a6f01c10336007801080673ad463f40118022002425b804500120a3400480111506011c01081e70066044c074835510c100ce3b58e50804312dc3ac40118012037c0088a83111218dc0c3906a8023002406f80110c6e41ca008c00901be18dc83586830d2e366400885a30352175c765828d211242640f4811d083200cc2aa8e9700420c1c22c80cd1eb906a631b906b0b461a0c34b8ee2823b01b408e8ff0829701b4039809f015a3d3208ec073013e02b42ca83c0819b03341e040e18b5e0382010cf131d060f02008c009002215f445f863f00421a0c34b90cf1a7a125c15585870ff10086008863f117e15f4209800900420c7408e814b0ee2129c69e84971d21052e0048413002215f445f8021023a18fc69e84970921047631f831d084e42440848e99075a1bf4851807100e634c42d781fd0b1a3d4423888f1087500862098011004215f42d6811d001216b407e87fc8043004445f857d00123d7c08980230041004600480df0d0618dc6cc906b002211940a5819d8b52061e2b3861e82971a0c6cc8637012a41aa008c0df0d06002431b906b0d2e104c0a5830706023a9c30d82cb030e07140088895013e0a340238bc7213234f40898c7f0a86159c01580e9090e0b042778385041e40ac246819d072633a45b6419d95b22b4c2ef843e82971a0c34b828d008e044c0748338823b33740d9831081c3129c3778e2081bf00241468009010218ec06f84a70dde03842a780471a79037e004828d008e3d7c040c5ad1a2901160f587588043129c39d40119ede0a32004c00915060ad41578045002206fc3428ca51ed2008472b85af029602043bb811d01be1a24234846b19ba0ef48448036829702743ea8b9a81bf1a140df84ed0a8214ec06e84ff1a050206022800900223da45418e1705162adc04083b90d1213f40ce4011808a002454182b5055e037c72182ff00220d0c25386ef0ae2353a008c5d309da2f9c253828b03de079c0b580110e2e06ba06fc009008a0ad40a580df094e3d0c2138d3f118e08dc1e38009008a13b431582ba81bf052c02280091da60a2c46381a8808b2a0c00480df008a0bec0f5852703723b0c34484e702ca118c23581c1156e342412241c1820a042c0ddcc1f0c3d06e60078008835f16b41328574808b037c17d8009035e21ec1a58f99021e01120d7c00901be052c0b282f103821c820a5c0091e820ad425386ef01c316bc6a740df81be00240a584e70d0a05947ec80e10ad23b0c344846308d6187a0a5c00901be040e0f5800e81bf002406f887b0696330422d849f0826043c7638a830812012c12b8c271b5611bc23580fd07ea040c17981bb15d1040e0048a831a8a0f3457440df80120ad415780df1e82129c0df84e70d0a040c29e846d08d216bc66e862d05161492081ccf3056a002406f8f41094e) (ReplayFast.packedGroup 6 0x436616810d17a217340cc8263841e30b40048b59186e30d461c827d0b06301a0cccc2d021a2f44160813102763054652846717f2108461b850f1869043661685a7021a01ec273891b03d2022c4a7826920f240340f18263033109a60048b59186e09f415c826904fe0a1c24a410d986e30b40048b5912363fd415d82bd182a083c23e8137026a04345fc84c9091a2ad40f48219033112362e3827d0c460b0c72d410d89ce246c24f810c88fb086c03d44798cd61c4c21141d58b7e18c427881d488cf0c9c7288296884720ec4e4438f8b7e07521a4c47d090a10cc7b3405b89be016c70342d18346134c28b41dd8c6a441208ec5cb0aa502be00486868083157c0578ba71e5a1e8c38981dd00820b4408e834883330074345411d823a283c27381eb0596047450782cd15b20aec0ec82bd026e22a467b8d090332186a1a4c2d1015e2e9c79687a30e261f340f58a7885a302bc5d38b991e5a0b443cc404183ba02bc5d38f2d0f3218a408e8a0f0cce19a41618a7903d62e6404e898d071e2dec1a49039064e1d3c2118e57011614d429180411ada1fbc5c3438f8f320b6e3b182d683bb0b840578ba71e5a1e643b1811d141e2e4434381dd0cce0b0c53c8cb303d62db45cc804d16f613ac087868f1f9d07760578ba71e5a1e640ee8b910f461c4c0f5861b035a26320eec0af05c21a1c5c8811d141e2e6424687d516d904760578ba700122c6c16281dd1722134c08e905683bb04740578ba700122c6c162905709ae13345bd81b5170d062e62b8afe823b04743ff8b98823b02bc5d3800916363cb43d18713058a07ac781861a815f04745078009163602bc0c58b90823b3b5c0048b1b015e2e4408e8a0f0317062c28f8b990c461ffc1aa411d8c6e02bc5c88b7b099e002458d811d09da147c45482db058629e40f4808b03ba3e347d882b1068b426c59242db815e2e444c68009163606b4267818b0a3e2e6431187ff0f610476004851f17322db42e6898d0316188c58d811d106a283a08ec0af1722263458d81ad16da134428f8b990b9a104c31188a9044e29e476b874f069618dc0ee82b1164a04746e68e1121360b7416d90a1112a0e3a0eec98d015e2e4476b8b7b091e2c6c0d6818b15b2103c3188b87037b13c422240af8abe128c34080af1dce2b62057c0af141e0b14340828f131a068446284ef1c8e02bc50782c5031626340d082eb0e16147c5cc8b7b045617343f085c116d902be340851f17321f540574129894a0f3a057c0090a3e2e645b684e70c6e38540de84b716f61d3c1a58b8708161084158898d03222e8c1a283771fde02bc0948dbc8317062c56c82cd0abd062e16582b1023b0474250811d091218e4154898d01322c6c25b846d08ce2e440d68b7b057a04c423c8b871fe6125a08ec63905520a9c4c680991636147c08e86610cc62e4433781ad05760af40ee818b0e422dec2478dd5038e42847fa8501170e13c470f4721a12243dc2c383190ab11c1688290ec8abf002458d451f8a3e002458d855f15b23c640c681eb14f20a0c13b8d151bce168c0fd8b9e8abf147c454826d83ce07bc2af826c8a3f22a415886370e421c14336851f0a9e330c0f38a8704ad1c8615885a30a3f2b645cf81fb00122c6c0f5851f1e3229e41418277199d1c161588ad90c62002458d82cd0c6e263432e90f50d8a12245bd8b91035a133c22284f1170e10bc38281eb14f21d9c6dd47058a9e187a36dc2b1096d1b562f387f71aae0b2c3bc82a70eca3d3a363c78722b91ae62e785528aab15545aa827914c11ad613b8aa08d6307b40f2802e80a7014c03583d51e191a9600482b68d47120c242842f1d51101e4fc840703462d22350c9b5034620fc5a6469995061aba039c06d00e60f12095c12b1995143e2a38e530e8e1d7428744c1a0da439a0b6c6251ec1010626f90bf02763fcc16084c102da010402c87b683a334c40e846898c6e198a329c4af038a223231ec63d0ca6250a342c8fb0d0a237c0968c948d0b31d463c465384fa09dc4a946478c8e09f413c8a5a8c8f2a5413b8b368c87258416689728c7b09e413b897a8c5b090c14143b9877215020d5c2770355186e79c891314f118668098aa48bf702e439845f1921a24aa2e8cd1b190604a464f453d82e214f40b745c18d02395a2d8c0171199167615d8263184916568508cd28afb174c72a457ba1fe068c0d08b12823b18e408e4575802e3e322b9c28d008e079c136c26d19ad15a62d4865e8abf153c31e855f0cda1b8c12b8cc28abf168c32f455584ee3b6a1f5c3eb0a01152e7fd8795057509b630e85510c7e09b4017453f8e0a3702293c527208114f60c189208a4f3b3464745218c7e2bb20d9c1b308022d9a1f4c3e91651146631c86810cbd144624f8e5c88e718e4239450598a64172265c5cb0bc2132a27bc5cb0997400c2a944b189e214443958cb4895b178475d449d8aea012c66b449b89e22e0224ac0fd18723832248c4d91dd512363118a0488f31084258446f8c7211bc239c6810be111be81380ad015218e42508697084e1404331866f0c3e33b488c90f688d731f40f18cfc88c31da480d8c2a85130a2454784d713b50b5628987be81330b5404c4345a1360e22086c0550d3e0d14086846088833e1c1a7845c86573c543fb43038b8e1102089c30302250a26267909c8227)) (q (ReplayFast.packedGroup 6 0x1e5c725879f0d2a140c4498897141213645cb85df0fee444c5e985ff03020f44128842a82f33fd415d8b81041e43ec5cb401d858a282400e85a4822f177c020401d8c52191416588991fea007415d8b81022e2dd424f90911c4a394418c81e10d3d007616586770c5219143cf86950f323bec00e8a732166010200ec2bb041e0af409a81371fea2e042738899043608645cb8e6116ce175c045801d05e6309c1e440eb8a261c0a06cc525053e3472058c5310b29020e013828d0d4a2a0c2d78567115502061ca808306fe2122013c28b004d01163e682c30b3e1c2a013c03b0162009c6d780eb0eb242a40404027808a07640238a83004e130a067c5eb0a9502c602281d91506011c78880278076009c0404045807600dc541800905760b040748045016230941388759111242a419f40b195062ebc3ac403780120354141804500120a0c2fd8f3f15061a94233846b01b2033c2fc82bb05820a8414f81eb051618b4058803702f239bc0158d4b20ee0f1427485b082f307a40f1828b150610dc0bd830f225a05e2058c009050608845418f3f0bf61a9423580cf0bf207ac2d780d905760a7c1478467051614fc06a852503d2078c15082c104e60b8c7da8479048a02c40a083b7076502c629f8525005644b41c180b108fa0f6c1528d9a88fb266c1e0899888f32a0c660825681630d2c0588d2a88d7212455344678bf63cfc06e8f97114e1432230ccf50cb63412134c5a304d10fe63b68fae87bf179c8078c331a2d0f662308a0307f10f5e1ec83d707be38ba1ecce2d07b238c2230c9411422124c51544238c5e430a1a8c02915c101d603a8350877f26e46548802872b3a24767843683db177c27685d703d90e4e201838e86e31284344424386e23fd20a8c3f702a10906406859c846b1394822420980122cbc5f58395151e11841df82b103d62f940f186391182007c1708423048617ec11a824104120b1451082bb0a1a3c444248f9721361ebc77683931755082613e85c717aa1b943858209187a3c9a230c00908c109be661826f00963dea230cbeb072a2a3c0f58be5165e2b9c31882cd1e2e2fa2211cbeb04fa0efc15884079e3233d21dfc395151e2fa45f681eb17ca44544294395872a0024597439597d60e54573837317d10e561ca8beb003e0e2e158838a872b0e542e58bea872b2fb4161801f20ad0e2e13d82c305c208841418c4d02190df62ee827d0c010d361618277059a430a011c02300521cd219fc02d18720c1c70141018e321adc08042b38bde14e214bc3e30f190526004814885133c64668426b82820af2130c9a1034e24ca119c6230b8e1e4a0f6c5470116389c1fb846083370ac470040e58c660b342f090c2803f007c11080e482f31abc7554139870200d2060c0fd1c45007e00481790182039409c8a7d003e34d209cc0c101ca175c719817881830304072c00f02f103060cd84c502f203047ad840f011604e431c82b103c6095c5928381081903065d98179018216d42ea81ed15ba08cc6618b6303f63fdc072423382f208cc18c81c484670d345ae80851c3507b606085b5098a05e47ad863902760b041be821b03da0e2a060cbb3046618e42628f5b02f20ac406086391d92011c2354233881e05e20cdcd2504d605e469a81eb0336022c2eb84c51102389c1fb8c4282f33c841308179052e0e5420f8f931426131411982b31f2a1bdc1448f2105ff130435c42b382f2279c68b8297072a08cc3df85131e410a5e14b8a130ba61314159839d1f250ace7908261098a0acc5f78f5b0fa613bc75082ff0036223217fc2ff098a2fbc50985d305661f4c2778ea10ce63d6c0f5888d07020efa17fcbef142605e44f384071e420b2c318833f068e2bfc17f8288880f3c840bc89e70c620acc3fb8232856705e44f387bd0f36412a14bcf9502f2279c16686310cd23c8413e90c304c3177c119417984c23e4c0bc82611f26199414b83950c52397c2a38232852f2fbc2a7891682f33c845128179046509867908407219e3e5413e8297072a18e450984c505620acc32f8e010cda09847cb8f331c4e08ca203c2b1052e3c841ca82b308b23b22159c639144a18bc2a286650466144c3df86d4852f13145f78a130ba60e747908297064e0ac415943278c72153c2f442b39e423e5413e8a250bc2388c6408e00852f131450985d30ce60e747ca86390b46195432b8a250f860b2c38282a6850b18e4158856884d318d432e426383863cd445d8f5501e506ae350910681bf101c06f41038b7e4042057c103148602bc5fc84d70c4a00245ac82c5186e09f461a85bf08f102be05781eb035502be13484e90356175c0048b59185a30dc2e380af160a0b3431882b3186902be61680af186e171c13181b502063df479140af835609a40578e5884d330d40d581eb186e177c5e88c2d0a8e30fc5d041ef8b920a120d5cc37156a00245ac81ab0e1e1a5461c90b2835700245ac82770206108c521410d8b961ed44888e5a820704340078103185a0434004891b0d0e1f540d58327052e079e275810f118506ae61b810d1846040c61680090d0e1f545e884010ed230d2081c10d0205066609b86e9129d043608681eb00122d640868c3703de246c55a85cb0332083c0f381ab05960b344808b050aa2233a0cccc3700122d6415d82cb0f9a1c3c34a8c390239) (ReplayFast.packedGroup 6 0x127c0278e5d1e4633cc3708e7480f3008c0da8f230196030a027c04f036a175c7918e51093e109c03c831507460dbc75782b280f3008c06581b51e4601e404780c389fe418445b408f809e39441da849f01963c8c2138539029201f60e1811880f3013c2eb84e3078a146c271804f0bae0f1406581b51c4a394424f80231cea158c66a900b009e0154037404f840e008c0278f6f00f211541859095090a062403e8fab202622da03ec04f0196071a03cc04f019639440e3404f80460adc103808f0196008c213804f00f2115466084570616425403e80d51f56030a06ac1d30e0e065420b88a11f9a44d2061c0c319e609aa061c2b309fe09aa03ec0cb0046077a03cc04f0196008c72881de809f081c04780cb0046311c03c90951ca2013c00e8d8f061a107c2e68264809f42547288d730196008c1108413009e374a03cc08f1ae6081c06580230442374417e8dd307220c34027c04f1b9e0dac03c8dd5049e3732027cdd3018601941858dcd197e01f41b6869b1baa1eb4238846901aa1c1c6da8dd71b92372c027841c86170c4c84542fd8616104c06580231ca2330467982fc861b107c5b7430b9f56104a08cc4850232120217ec141116d023e0658023040e023c383823b0575081e0118afa83cf18c412240cb821e079a02fce8d00be032c0b841e78012008c275867d0615077e20f8186818b0c341ea835e80e739647ec8e1480df3b3c0174061818a3412011c06103d618fc21383a903ce0024213863f03d6018401183a91ca2071c84885431e3216ac0378cca80c307a40ef807300c20a2c29040618c7e018472c807303be048415685d709d2148431583aa80e701842eb84e9084e35a431f8e991b563a7404f80730de2081a030c4271ad218fc0f58023069e018422f8109075a17b4145875880df061c401891d102901862138d690c7e19c40308109075a01bc19c807080c3137427584271ad207ac3d081df0046018434c82a1006e4152030c009038e01840368e4f1dfe1abc7548121124a1624292809907fa35220efc4271ad207ac17e84e90f02109c31f81eb21220bf427484eb09ba11bc27181df0b0e3c6414680090546071c4228ea9082a3374292809888df011c084869885fb109c237845f15060bf2237c42703d641ec0048d69069e175c74383ab040e0bf21d5c0231e461a1a150c63f0242116c15c82ac83bf0c740ef81fd0ab1008e01184970ad64242011c0230cfa128431f82b108de0a82011c497094218fc213866f09d6137434b865d21221ebc188863f0b12161c1c280231df20eaa24bc4a121ee19bc77341a9802e012c83e867b0281061e0d48186891f0a2c247412b9a9e04ac656448f886607f4290448d8562009a1b0c63b06c111f60528f3c85a3126420182d088f31c5c875848488d710bc72444678ae23222215c30f171a123c5bb42d388060b4a214c0e7223612ba1edc97504fa27021e1d0d71a010ede020827911c50ece074815d1b5d0e6614683c301a50e560048ea487170b147ac883a8707109c852437d835609e4133c2671252250c0d3894c84cf099c43a89d284c309844b74377807e00ec80f41e7a09e079a006c63705624224213800d0b51083638686e704190d3613b81ad041a1a4c79c43198c463a7a128c4030b8e420483f41cb8bbe04720cdc27d04a1045e2df837c8133262c1a68945022e02644ac800904e625aa04cc11700820d344a28279063204743c3876321ce007404c89890b464314141819a81330d344a28041023a1e4438987871df60c64811820f0132072c4b5434d801201044b5833f83d62c9c00e4319931e00244b5804104fa0f02187c49909260822179c4a5084e417c1cc84e31d7a3de42b28e1485c71d8c2b042a58ae6153c45542a1884e3a64101428585760af414681d91ff604fc02383b684e718c41a64023802e008a125c2c30495004e218801284a31724302424b8b963f72122c5bf0a0d079624984aa83c32a0c57441b98a9e17540f28907083106ce3ea8e43003903b625184fd20ca44ba067c2a70552075c06780ec83032f9c537857102f70a2c083c67d0cde43d204ec63905623b9c764810b00233d4c0088f76803b05ec00e8ad3013a0b345cd8107171606048608ed514121f0476b875b16ea43644c34181803a0104569827d020e2e2c0c08a09058a2a245cb418189de1c6c24d4107803a02745cd8ad3059a01040838a0903022dd467184d716e616f411a81b88303007456982cd008222643e18f631729041e00e809d17363b5c5ba801d013a2e6c3408ad30082041c5398373172d041e56982cd0c620b8472b840f172e2d9c5c0915f06ee1eec46e8745041e425c7dd401d803a1b6c08341798d020ac42398519051a04c622c8284820f007417080411716041c158870107160a34539827d03d2078c07a817914120b14489870b0d961fac09882bd06720b2c5cb8c4d224505e6158828d01ea18e444c8ed7006a261c5ba909b091e149c5c08c7f0f550076170804117361884314801d0c8a2e2c34381070f461e6c38087131bca185c13e90c914e6092c5048fc10365041e5c58899003e131c26984d1170228245b3813b08523c046598f9b1a7e0e041608fd1020d007631481791bca3cc400e817b80122c520bcc0410c5219143cb8e4b02f605e41658b6082f7199402086290c8a)))) (q (q (q (ReplayFast.packedGroup 6 0x1a4303860d0c4e18bc3188155010a022400f80c30bbe040a061c0390036207447a88571f8e0c9c369885b1209015e26f801b0072175c8228ea1097a0e0403f806300d6015c313862f0c6219d40aa80850112007c2d9881d11ea069c76e8fc6811341f442540858072006c03182c510123b2402386ae80ff006c031806b00d2208447c891f058a134c3eb86b11215015e26f84bd0072006c2eb9045009e207447a8fc70da61d7c45182d10ff5013e1c084df00d601a42df85b711ba177c77d82cb0f0e2bfc83e80390036175c82280890012019402783c9068e3f22027c3f7039227b430182e71af100e600d8823009e00e426984d711fa06d446a40398012220c493801b10460b14033806500d2015c421824b0df61b4401c405780ae248a03cc27d20a1015e004888300d601a400d8823058a1f5c0f5890e809f006c41180091106019c03288eb099a0b1401c89270012220c033806b00ca01a436786c90df23b141258fbb1086235406a804f11f900e60ac81a11009006e01c86f30eea006c035806900f2249a01cc01b0072210c004888300ca01a408c40398036019c0328069025a04ec49180391ac2359c49383ed0bbe35ba01cc01b001204b449180c30ef61efc01c888300c6021403f805709de13e427d87330176217c10c850c825b006c475812d0e921dec49180c3803601ac03480c2826b022c031813b04fe38fc6b38cc9036e0dfc21a412d8072006c004806700d63eec02788d48073006c09688430072217c031813511d6138409d903b03d2066410d843700de3e243d54135803623f40048883100a04b4421806700d61f1427887450eae032c86c88d4824f0b0c0328069024d04b6004801b11060b0c47e806500d2201413b8f8b0e161bd408cc24b124d00e6004801b110623f4166811911d600e4421914909e500e600d800911060b3408c88eb051e103a00dc0090072006a093c5cb0be90466033806b0f8a3ca4584401b8036003a06bc06500d2247c1258878812f16dc43c40878b721824335403d8bc2055201ac2b11ac5006e08c803d003600d404b83eb010d025e033806500d2028c05b81351ac238fc45682bc810f00f408c801b006a13b41e3806700ca01a40438d611ad638fc0b7821907da3edc6b78059012e0b7c33b8d64812f40c48508d12810f006c659803d0286025c003806500d2021c15c90791b1235f449081450cb235c46ae85091b0d021e7c28087014a02e40f04087826e00f408c801b078e035c043868a81af00d465983c700ca0e8c63080d705f6426c3258c70806b0f1c035806500d241646c18d6704320ae478e8d951b4e39dc01a401b823204e401e8065003615e408c806700d601a46c18d670572365409690a102e235d426284eb0292368c09387df0fda1f943f487fb05ca170c10e414980ce01ac03280690cee369c1f38d9f0a1621c445988d711ea0b942e186d6825b00f4032806b1ace01a46c182b91b2a04d408c815c824f01ac0328127025a357c2368da08037052400d415d80ca01ac0348d831e8e14046d380358cee368a00dc03d1ace01ac03280691b0604dc10c821b00c600d4032806b00c6006c0e28175063e055407e8d9d040a35ea0a4c119027331b41c44119807a018c09d8d6700ce01a40328d6104360464270813b097e18dc2f441198272386a087c2490a7a0a2c592403d8dd204ec01e40d580ce01ac3e2403d8116043c2778ed7023203540a4891f11ca2344376803c8293019c03580651dc201f4393890311c1046603388b311ea23e43e388d6821f043c033806b00d2046447a88f911ae16dc3be874b1f763b5c10441198116035408c88e100fa239208cc06b00d213c411d8df6821f022c11d813b06460e1c1c480b9064240c461240d580d622f445c87cb027622c201ec891110e228c03e8040807300e401e868109ce3dfa01ec6811f82139c77480d5199244e473f803d227239fc6c0868100ca01a40fb90e10fc635fc6c2853706ce17f444340d5847a19fa01ec4bb097233ba01cc68100120354251867f021e16f41e7815d0bb20f3c0a484e70d0209a401c87cf0232057c0b8803d209a089208cc16b02de00f41d382248073058401c815f0231058607e806b00ca15e46cb8da11b4e10f40e0415f89ce1a040af8cb707ca08b20a4c14906950466033806b1971035672180d4821f0464087867f0d0205241a580d58faa03520a4c56d0d890466087867f0b7a139c02e8119029205840ae816700d6019403485c518d2317c1f086bf082d059e03580651cfe31a20aec06500d2218c417888b110e0b0c13b8fd502d90526273805d00ce019462d811909ce042c34084a302910466273805d0cfe1a0425184e702ce06240ae8541074a04620b3c4e702ce0ee20c4c06700ca316a0a4cf751b490466035806518d10356035806500d220e4439890b120a092c73185b6818716dc493408f89a61344407407d80d601940348ee1202e16da03cc5b71245013620f8629009a173c84885431cbd0136110855b083e18fc02682af191a10fa026c22100f20b0c126804d06f22772026c41f00f20b0c12685cf01ee150c48b864100f20b0c12686490f321d8c34388ff1966094c0268b3708862c7a026c04d17622c8203cc01f0b9e415a027ce51093e3c8c0658023084e01e402785391ede01f2027c0790046) (ReplayFast.packedGroup 6 0x9c04640458c4a135c12f403d939e16fc4e64039866a0b8c3c3819a805716bc01b8e0a8037273c4e6802b1386006c4ce803583da01ea015ca6f17ce10b40f580090d4a15c422583070506246424a401b846227344e789c30a8e002e61f898e800f0144105400180161e6438a802b0036000445c85cd00d60194451832f07360ffc48f40018056001c000401b80560004003891f0002006c170864100ca01a479687990d961bd4125883d0bae00d447a86871f8e399440e40358002006c170802d00ce01a4796879900ca1bd4125883d0e8a1d8c01585c700d600d440e813511c23eec16b88ca806b00ac2e3800100360b840168f2d0f3208ac16d88ca8057000400d82e10056241479687990dea035c0f5883c8057000434e802b0002006c170802d006a0554033806b12163cb43cc8745123200e44728fbb1346234201cc063103500d603580690b75006e004801a8057000403580690fea3cb200dc87d00d601a400587991df6025a005cf2d0001001e7968fcb20790006005800900d601a443e80010de61dd404b40018012002c003800110520b1c03280690b9609e4117400b8016000400382c50072019c03287db0342006c4128c630e161b2c7e3815902a620dc26684d701ea20cc6d488308037000400580390562006c25b883680370004005803905621f6c00381a1058a018c033806b1f8e1b243688ec50e221f14175883305960a143ce400b800e0b14033806500d209dc005801b045e19940ac86d10e223ce2005c00b000e06843ee827700ca01a440082cd0b96011200dc6f90e1e3ce2005c007058a000401c801b0012018c033806500d218e4005827b04960a0c37c870f05d20b2c1588dc505520a9c1428cd48017001c162803900360194034827704521bec36886db10fd001e004801b10160004403806500d209dc0038809059a00ac3328044800f002c004801b101600044038277000e2044312803900d6019403482b110420a0c0938d8b1bfe37c400f823f2089002e004801b1016001c40886250002201c262800a8057006c004880b0002201c00388110c4a002e0938820800f006c410801b000e205c004880b0002201c13b82c300ca01a412586f90e1e3e2c3ec40078012006c4058001100e09dc01c806500d21a0427184a51dce20241668b5700890006005800700720024033806b006a000443888d7099a00f4104802b0d9a1b2437f8ec5096612d435484ef0c1e185431b84a1004612044288115053100ae0058001000e00d446b84cd001221c4162806700ca00ac0ac403d91ae002443882c500ce01ac0328421081200ae0d087f0800300e43408035000e019c0358069007a1df43a580550002013c2668fbb00560b1436b87d70b7e242a015c0390d0200240158868809f001c004806b00d221b446d82c50fae131426c8e8711610006003803500721a0401e877d0e960154397877f0da61dec004804f10da2394000857d1161013e003803500721a0401e877d0e9601543ba800900ce01ac2668fbb096a182c015886911a20b142df8792807b00e4340800700ce01ac034803d00aa16dc2dd804f02aa09a447284a51f76234202ac06700d623842668fbb0966232c27780231c8d013e0358069009d00f603580691d8a07ac01e804f8b6e28e201ec007001221e44708905058a1334119891e806b002c00d806b00d2205c01a87490ef620742db8820806b00e434080070036204c033806b1f762044015c4e300e5002e003801b00ce01ac00588130f8a1d243bd801b03d6206481e881c8017001c004806700d6002c162886d0f8a1d243bd8879001240f40f588728017134c003800900ce01ac032800b10da1f143a686d302b2068c3ef400b89a6001c033806b00d23f1c3648ec50f8a07ac46d87d711c1001e1108039003600ac01a803d009e001c40e88b911ea0b1426c85c90d02136c8228fd90d5a05e4311807910ad001e03580690b7e16dc2ef8efb0d8d00062df800b000e0004033806b00ca01a416284d9073e05b47f687d702b605641ff81a102020cea027c08f00aa16fc03e804f101d015640e88b91f8e3ee43d2403d806a00ac48f803d117a00e402a801b00d601a441088f9058a136426d87d71fb2242a02ac68111f100f600d808f007a2084027c06b00d20b147e386cf0da61dec043403d8b8622f201ac02b001221e4433887d0012006c01c807d030a21c2015c039001201ac03484df0bae4114015887110f221f42df85b70bbe3bec3c38d2d10c500ae217803909be175c822806b00d2013c015803d0c0e1834317863102aa021401a80551ad2007c42b8d2f10b900d6027802b007a18c43178155010a189c30686070072137c2eb904500c601ac034807f0112007c69780c2805700e4004806300ce01940148017005604fc15f818f116e020401a403d809e13bc01c84df1d0e175c822800900c601ac0348057003e015403f907d00de2bfc25c82b907e63e6c6fc808900790156250805480af006c035806900ae208447c891f10fe01fc16281a70da61f5c3af890b02a2145202bc06b00d2015c38e85b680af207447a82c5034e040a027c03909be006c2eb90451d4212f41c0807f00ae0354027881d11ea0b140d384d302073f1c36486d30da2392c3af87110cf243cc28a40d589be00e42eb90451d4212f41c0807f00c6)) (q (ReplayFast.packedGroup 6 0x153c2b78ab119ba30741ad4019802a0044158802500563c6400280190b5a337428e892515062eba00cc025002a0044158802b1e3200142d58cdd0a6214a4021804b003207640ed8021122e3ed418d404b802200940158f19002a001415885ab19ba14a4298804303e23424500863f05920cb41884043802200ac0128f19002a001415885ab19ba1f4428e89250a62078c2eb823d048e33cc1648fb51cdd00fe2cd859705462112015cf1900220054002802b08f5009600882b10012005400280251e320a2c112847b07ee010c0e3804b007e061c2d781eb04ce10140d5404ba03e1bba021c025002a00140088f19044a0ac4209847b001216bc2b78e32807f00540028cc71bba37847b983671bc5009600882b1002a00142538023212200242538f41038e3c6414590e9082633747a585670049004600a800500123c648158741002202c465f40218a5e1f447bf8e288023004402580111e320082008c28d007e011c00a80051e321d04815863f00860044209814b068a1032008c63f0021010e152814b082500fe01f8015000a3c648158009008601340f58f0b06fa33d2026c00900860a3400a80051e3240ac1788f9719ea0024209837d0b52052c1cc845880873c6402587590086170400280151e3240ac14687410a5e1d6431c851905e604c2025cf19002a00148158741051a1f442b782f080873c64021403f802a001478c87412056029405c803f08fa1f4481a8417002a001478c8741205614bc2be80439dc611cc3ac403f8172029400a80051e3240ac20d80b9014a00540028f190e8240ac3e89035082e00540028f190e8240ac2978e43013a1d62012c18704ce013440140158c7e00542b5861f002a2a0c42040159912012c00a84271eed00560118c88800b005431f803f000a009405a90a706a203c409b861f0ad6348a002c00515060c4c02181db2121010e014801900ea4512002c313150618fc0418ec903b600143dc403f862618fc01f80a706ca078c0118025008642a42ba403f8c7e00fc05b82dd1c8204f410d8024807f0c4c0388a83007e18fc004805705760b0403d828d03d6078c14f804b04ae16c407881370882187c1d482630912150c2c485250016370c6658c9101ee24e44df89c107b605340a783bc80f70c4c013807195060ac476481eb164a034c10940579506086405d863f0436009402181eb06c60ea2021ca8300ae07ac2ba40259506095a00ac015063e233a00acf19008601ec012801500fa029c1b2846508d202542c6829d053e0ac41478027195a354c6a483d100e101f603d82b101060094541884907e20fbc1e5807b053e0a7400a82b1051e3524656802700e3337c0008d53192235540bf80e304b61a3406380c919960bdc682406d9fb61202021c07b002a010c015c2b10105009631f802508e21194156802b06ca02e436f4025802a01ec1588043004a0d8c2d64025804a0d92021cf1911e1005603d82b11f3a3dcc0428087004a00ac00a80ab04023cdc23b8121211e2464865802f0a8634140f4800921b60c1c2aa8d330c7900ae2388d5b0b1e3cda012c5890b160eea00ac07d07c6106c0158f9d00fa0f8c042808700e219b43388015017613fc29d88bb05790056012801500da3d6c0f88c5d082d00ae03e83e300562a0c05d402b80f63e7403e800907c6021404380710152048c79b81ff0b1e164c0fe8419093a11d414580430056065c0408fa280570ac47b9800911761a1431e802b1c1a19dc702407187c640d403880bb02463cdc0ff858f03d21062043c009010e02ac7cb408780120a0c00480851f3a01f4043908f08ee3cdc1008286810f3e742ab858f1e6e04840f4802e810b01f41f18a8310910206085907502d213b4296407f8832153c0f8407d81ba036c0688f731f3a01ec147807d00fe00a400b843302420a5c48c8f370596123c0f882a10442008c124901d0bae036464883091b360ad4499407f813e3e7403d80810d5e119404f82b105162ebc03f408180f607a404f8baf0516028c05282b10c7e01fc2328e9b03521844253407f81b603447b9901f0b5e0c246a783d91f6a1bba03ec09f1f3a01ec0ff858f0dc6106448b829d0516036c06880a3057a05044278fb5082501ee78c8d1500f601f42d48365015a09b203ecd150b12162c23b8f5080f7345431f85ad0b5e153c2c580ef1506223203cc34300d501ce383824080df17e415d406b894a447a034c3f91be9019e03381a303422cea033c971034e26aa032c6b51685018e13c827d14b9015e0f4888480ab1184680401b8b96069c7b2801a80a308f411b4045826e116a01ec2831889006e38586168017273c01e89c3139a08c42a3801b0016267200dc9cf007a270c4e6823105fe25542e3862303da2504289801b0e060b14004897c803727344e7803d138608c417f895503da25042eb85c70cd2131400d8e871f7e25f426b84cd04fa29fc4d489b3059607a40c5401b843e006c00f403d846200244be803d12d207ac1398954807b273c01e89cd046200244be827d06b202bc2a78045133a07ac4aa82c3212226a431284d509ed013e027900e808b0024022404f8ede1dcc77d87bf1aad01164be804503d60b0c4aa404592fa07ac4aa89cf04fa27341b98969008a006c12189a913661894264810c808b08c44be81eb12aa273c4a080451352) (ReplayFast.packedGroup 6 0x6b416682e1008209f4176870f0e12144c7258b09081e2e1202dc04115a2016c03882e1058a27840f5840f003a2b5c567910f03da2b2a038cad1013206b4038804100ae01ec56686250e521c2c489407b813201c402d804100ea27840f58025003901d676b804c80e3016c00f80cb1b25016e0208a4904f62b4404c91410e1e1a54734811c80af38640f58e0e807f016c00e87ff00ae2b545c6805b003a002458b8071007e0b3431183550196282a01fc2cd0c4618c402b804d14ea0b0c2e7835506ba282c01f8b8280e3007c02b8ad500122c5c166805b003a188c5c6863100e229d43ff83551416103c04c8b83035a10ac0de40718c46173c4c8405b809a015c44f863700b619bc03884a1084e401c87b882d068210a40dd407180ae2b540268683162e0b34020801f16ee18943da81eb14e9016e004804d0082015c56a8631171a2c5c166805b1dfa0b4c1228b9c80b7015c58b80410132015c5bb8625003e2b54166804d0c6e18c45c68039035a10ac22284ef09e22e0c85b805b141607bc5b440578012020c3dd807500e2010402b807b00fe02160f5801c810701c40208057063200740f5807480af15dc3b38041000a015c333808306b2013c13e8abc810728341628b1880f7001456b90ab1631015e0028085008200e4026805709da01ec1ce87e71631015e02680390cfe021402080570fce002458c8b111626443c58640578826010401c804d216e1a0c0418057010e2e3c8868b6a8107013401c90b70aee1d9c07e80831c39021e0428117008102162bb876701fa010401c804d15ae01ec565867f15a2104c8878401159e387485b80838cae38da03fc5bf0c4603aa03dc04100ea07ac0f6801c80eb010403a807b04f60b0c17080710aee03f43b3807e810319fc007407f89ee0a0c62a407b808201d43e182cd000a292203ac00914ae01042f08005157a04743c487650a9a2c62038c0710cca010400486ab059a013c58c4071898a00e402680050ce61a0400f8ed71b2500e6020804d0cda01d403885a900723a52038c075000a0024026863500f601c430e858500fa196c0c8848280fb2a0c14684f518fa011c028875480e301c400480751632001456b82cd009a18d430f801d0c462a0c2de842716f22abc2178b850992264453b81e903c60ec203dc04d0c6a19b432e80398d8a128404c801f00ea007403880090cda16f458c8b8f16f2009401c8a0d03662daa03ac071001200140c686710cda01347ec8b1915ae29dc13985db12121d9a038c009000a0634338866d0b7a01342ef8071003a3f641db835900f6168c03a407b962e2b541b98a7480eb19b413486350a9e356c85640718982177c00280090b7a01348ae86b9157a295c318804f0bae012c58b8b0d0eba18d4167878316260bcc0504057961a1004589402d80120014016404d800a107c0048b1d008201341618a7b067e2e92026c00515b601040048b1d04fa2a245d2404b8ef21ef47978c068087457c2ef88ae807f1284628402b8cae19646a74021800a2cdc587802b1666008459c803f1662151402186810bc230fc58f84e51d0e0a4452d4043841200fc0218b30807f2afc0158b330c662c3c59b803f163e17241ff83f5095a1e3c277875b009608242788b2d0e3627c4168896e809700ac5998abf03f600fc58f802b16662c3c59b83f50f121d9437f8abf0c6617241ff84ad09de17840108b390afe160430983570946333414d403f8ba6008459c8abf00562ccc5878b37046a2cd4034820880431904010402b804200ac598803f0412010e59a8abf0c622c3c59b84030a8e0e4c2ef876903aa30ac2778451165a0dd40f9403f8d0200ac5988b35166e2c3c2a385df187e2c7c2728e8705fe296a015cb0f166e008c1048403003e168c55f886b0c622cd42df838f03aa13bc59681b90e360a0c32381af0a09008e2d186c48043107c59c401997be177c5f0400180021a9a00ac0010d19004614087cd02ad001600282b101060042002c015002218fc002828d0216033c0eb8a831dea161c20c40058c7e00540028011051a00640f580230b5607a42c38d3c80330a3400a8a831552011c0eb807f1de900565418521000a00445d785ae800b004431c8005051a07ac02381e3002a0aac0738a83005e2abc2d44015800a078c146804700222a0c2a5858719ad00160048283000a005400e801100120a3c1468047046e07c47a981cf051216a402083b70aee37c409982550dba1bac108821721ce1d8c3c381ca802b2a0c1364011802200140208009002a00641db83c1163100660088009000a005402081eb003a171c01040158022190401b8005008209f478c8d04802300140208009002a004400c827d1639006600a8f19002200dc6824011800a002431c82b10a323b2432f8019008e04144c081e318fe1abc00880c0802b00ac0028015142100ae0028041013200240a18015163a09f416281a1041a0bba00ac2b10a320052012c5c70c4609f41c5402190a62c6200cc283076e380200ac00500120ac404c81c70af63762008c767000b00442468f19005600940088015000a002400c80210fa233747c081eb0a9e0a0c17a863d008619cc299803e808714ac01fc72307b9008600c80111e320ac400a8005004216bc0028015004a3c6400c8011005618fc66e851d007e0f9c0fa85f28043))) (q (q (ReplayFast.packedGroup 6 0xc13e88b50bbe2f7c1288c02805b007476b800a800f1a0474385c700862ef2000c01d00160e342e6800109a213540038ed7003222d2003c01d0016102c0948c048003002c00e8ed70b9a00b445a8001066a0062000c00304fa1734166863106560ffc7358bd720b61e1c3c487910bca178c3b187150dce1c4c19483970742001c176837b02ee02fc3928000805b17341c6800b003a156c4738be1066a305c4d8804f182618d41a98aaf164a000c78c84931a56196c69340258b9e171c550401d805a00d400e8025001600dc5f184eb087500de0128c0f006a2a8c00e8bc10b9a188c26a8009168a0f4c4794035804a303c00e8bc1006a2f8c19a800b03d2173447681e3006e335c2a1855d00721d840578e4b0eea444460c403982ea31f4022403780122be43188025181e00745e0803517c60cd48688c190f061d8472587f7183500d6065800a804b07ac60d8aa3003a23b40058c19001e177c01280351d722d141e9827b0846430c05786070f6a326c19b40359836306457c8aa306e600245a2402580160b2c012800f001600dc70b4025800a434200ecc1b0016007460781eb0ba6003c0b28b451832177c55190b30f0a392c8af800515f1007600580351831006e19880028023304c1b98c10801b0b343e18c0c801700b40028009001a28d45a286a50016068478c8cbf0c320a32006c00d00120014001801b002228bc5788b3d135a2f6c0d0849301f204bc7848c6280230034001801d002203344cf8223135d00460068009000600444f9802103ca2d02008c003001a001400889e513c62b940d083310926111a008c00d0012000c1668025035a06845168a1f0d02124c01c84c507f63a1c140801104ee083201cc01d060628ca012c2cd0006003400e82eb0e161d8c0128a1f0f9228c2012c01d059a0bac3878695118a13bc0068003007a124c1878025098a00e489785c107ee2f8471e8280807b007416688c509de0034004803d098a007c01c912f0d02128c7b984111a363c3c29d403d801a007416682eb0e1a1b0c09780f9004b00945f0400d807a0024141804b080e010400d8009007a012c14184a106ee00340e3804d00ce32f2006c4a11ca20034791404d801227644f98a2d069a24d2020c03d00120a0c020804b80c60192020cd050076041a01fc9710c7a257c4a5820d203100f600480050006006c00e803d135a25c449a895f0c460b344d885c704fa0d5424889ab0b82264a01ecf19007a006c5418009007e1b140e3403f800a00fc2508e950cde0dc43268107084e43dc2b18383024a0444370833d033e1cb201fc4a1025500f6541801b007a19c42eb8e14807b00f401f8453032500fe0f1803d05161a5c337864b040500f600d803d03d2078c44284a108ba0a3432881d0807b07a40f18885007a12847c3403d85b2195472c401b83d6006a01cc3fb1752136450f401b805a002400d803d0602286c01c81a4807b006c0048005000600b401e803f154643445a28239178100f61418aa1177e28cc57b8b430d6a00f403b82cd0082264201fc01b00120a0c001801d00c600e452e83e913e62c8403b83ff09220c940498c4080730024031801b05060014001801d007200fc16689e5149a2b7c1828077092201060598c40807f3c9c3e1870f0d2a2a147358bba8073000c2d180230826438c704401b80120a0c016801b00722d0c0ab8b4500c600fa01cc02d003600e48588511037d00e600d80090082018c01c4041884a01e414a4039803a006c0048283000a00e4020807913c60a041b980e51821010677e801e8073168c0118e01051600e200dc0090506000c016801d003629745a18b4500c6172c01f80210c4a132c82e8b3f0806008c59d403f9cba3c64230401b80120a0c002802d00360104183803f0d4a3132020c5d300120a0c020804b15422a343e1834319862a72025c04b1dfa2f82025c2770f6a1f0c6298c4d0b46196c72e8bdc8083001477e8e668037174c0048005005a189401f8041059a2bdc4f28a4d003608d457740418c4a01044ec8aa122162dca020c6252216264201fcaa3183643443da403d879a2a8201cc01f0d22044a00ec0391466007401c8a2f001227cc5938a3080730014004801d058a2cf45608b410c62012c5a1401d83d6007416382c50012297200ec9d9058600244f94003809a007425b8005009a18dc00e84a3007a1a0401c803f0866000c16582bd0ce611e404883af046a028c0c18d390a71000e1458009000a013400e84a31e3202640c885d100061a1201fc009000a013431b801d09461b1430f819109020e1400990fc807b007401c867f009900760028009008200f458c803f003a2af4318804b8bbe012c3ae90e6807f00e4026803f0b46153c483803d10ca026a01ec03d00ae281c162805b008209f45448b8e80af010401e805b00e2015c03a82cd132229c40f5801d00f62e3a03ac075003d01c602686230c4a00740c08208807b016c1668057009a02640d68071007a01fc76b801f0f6207ac671407f807a016c04c81ad059a01c417587091c961c2c020915f141a134c18c8084807b016c1708099035a0b3403882eb0e12392c02b804122be003c0e38041035a0b845068a7709a644c413d803c80e30b84038800f0fe501c602d82c503d600740388a0d008201ee16a915e80e307ac00e805b0132) (ReplayFast.packedGroup 6 0x1cdc446804501463b6402883090a4a06ac06f82670be203842f0804c801b001c145803b1a29000600e8a83001a18dc18e80010e6e223400e828b000e1b14004800504ba003c79a801d000e1b140078043003e3c6400280090322149466580e1077d000600e800d0516001c3628043003e18dc78c80050012064421980f3000204dc0e3801107de074c1b184810a4a332c68e848901be06ac32180390961004600e800d0c6e00a418e8a83002e2aac145811f000a00240c8843301e6000400386c506ca00bc2a784810912007400480070d8a00140c8843301e604dc0e380010086007c78c85251996098440189b90842006c7f7400d803a001c004800515060a3402386370d120c746ad81db0045001e00e80070cb60a34023864f00aa2a0c00480051e32004c00880190c3e162427a8025001a0be43e8912b116d004600e80130b46001c32d828d0c9e01540088655001200140c68a8318fa187c0198673007e309415d82711ab61682009c01d000e196c14686551506004c01b847f0067011c0b18032806f0074003864f0339004e00380130b51006630e844d1a79004e00e865b051a011c32786550ade159c339861f089234f2003c009000a0644003400b88d622da003c01d0032194400980431e322a0c233800b0ce200dc003803d08661cdc040801d0032194478c804308ce002c01b8007007a009c0098a8308661cdc025403d802601b201bc01d0ce2006432880130cae002400280370082139401e912b057a11e423582968083104c679851b116e11ac2404037803a19fc73284128017007400c828b0ca2004c32b8f190012001454186730ade18b42d48385150e187c013873700160fdc01b80ed008201243ea8555078636444b189c103ce26fa024c7511aa101060138a87009500de0048005007a104c89582bd078e34a2005c01d1506006432880130cae19cc2b785a9070a2a1c39b861f0086119c78c8041225e007400480190086007c3288f190ade16a41c2861f004e2a1c31685bd05162a0c00780450092071c107800b0d0a32f402780e11cb6099a00cc05b006e00741468019150616a4740863509ea119a01bc05b00b20a3402380091e322a0c00890251a2233d468580371a1a18f40f185a90b0a106202dcf19001207ac2b882830022409431e8cf480b3002402bc00500e601ba008c01d001200140088ed700d6071a02ac45508cd002e00e80090cb60a2c1c2841903d2002a028cf071995013e0e3862310063112026c4cb04f2312421c8c4a80973acc02480b51a51010e021801c809300a475a81d9201a34a2022d00d1a520b02021c04b0942001431b80490706109c0228313008639ca022c04b008a43dc33785a921e9012e25080050c6e01241c1842706c20d8c02590f70cde1e3487a404b8c6e0124213810902220732024c0450c6e128480f8dfb03a101162508045020e15c480f40458c6e12840028427022204241c186fd0c3d010e05b86e115f9010623a8463000d00fe6848050807b1c1c0e9841a80070ccc00140398806000a01bc369000500d62458002805f12a42804001827e0002016c13b0001009e2178000804b153c03e4019862e0062011c02f051a34540748f05116d00862c883d507ad00760048005004e2bea00cc44f00910046004828d07662a92005c6850c79001e1128002800300240008007167e004459d8b43000a2b0400180691681001e0018001001225c40088b3b09320074003800b04d2077478c802a80170044003800b003217540074019803a001c00580050012000443789710022000c5a18b3b080600642508e4304dd00662a785a30c6a19b43378659120e330c329805f1932343c2ca8a908023007425180090002002c003801d0d022d0c001801909ce14dc277801107fe390c5904019803a1a0400584e7000e00141fb801109de006429d8d770c6e0d247218d388033128c00e4011803a001c011800100122cfc0048001168600145608633071e2d02003c00900022d0c001800900022cf400e800700160ffc2018b2116761a043ea4007801200045a1800900022cf4001802d00420cc4003400da056000a003c7691681000600e800b1dae00040038005001a2a6c13b800300160b8400e8bdb0022139c141805d007e124c02a40118002001c0028af1001a2a6c80c870f0d2a000c600911d181900360018001000e30340008005000e2bc41668631003a002c00680351772302c1ff8244801b0004003800515e20b343188c01080609146054007800e007400581eb004606040068631059a000c0088aa11532100c1228a9e8023002c00e8181001a0b341708005000e008c00f81eb00960e542a785a30c6a0b0c13990190bb61c2c2cc8ef7189e44fa006c005003a001c0118aef15ee07ac52685cb15ca007c312822712bd001e0028007001a00440f58a4c802300140068af715e6178413e85cb06b22bd2006c007001a00440f58a9c80230044006c2cd0f86003455082730bce305a006c1eb000f00140008af1001a3022000c00500022bd45938af68003000401280071542010c54f4007803a002c76b8273203200643858763042a000a000c00b003a0b840008007177e239c27685d7011600d40f48199182e0f7c6098aaf033e016408740358bae13b4822400780020074005803509ce001a01ac5c7005a)) (q (ReplayFast.packedGroup 3 0x50c65680e302e6046c35d86bd0d66018436c80ff01f606c40188003006a34ac0158cb31f3d0036004800514aa2a92000c01d000e002c78c8009000a34541458c910d8a18dc0c880010146029c05e87070d4622dc68e8659005a0964659802f090e152446485f708260084656817d01c60a4c00a400b803a18dc00e800d000e1b1478c800500120644000818d0016121c0c788b7028e015c0e38ccb192234dc0d58061001e32b408d86c10d7a1c7c6a080c503f205cc029400f9b7237a46f68173023609d435e805280170074004800d000e0a3436281c702f6007c78c8005032200040c68a830a9210cc21880270016) (ReplayFast.packedGroup 1 0x900ae3c640028009000e063466f801d000e002c78c8009000a34541458c910d8a18dc0c88ed7000200346658525003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29624 : (runProg 6 (evenMask 217) (s29624,get4 s29624 0) p29624).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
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
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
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
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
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
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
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
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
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
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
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
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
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
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h28 h52 h63 h64 h76 h82 h84 h90 h93 h94 h100 h107 h117 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29624 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4039 u76 76) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z961,(R Z4991 u100 100),Z961,Z961⟩,⟨Z2044,Z5817,Z2044,Z2044⟩,⟨(R (R Z2900 u52 52) u64 64),(R (R Z7695 u28 28) u52 52),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z288,Z4461,Z288,Z288⟩,⟨(R Z1229 u84 84),Z5261,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2238 107),(R (R Z6738 u4 4) u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z464 u26 26),Z4675,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R Z1654 u94 94),(R Z5496 u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2451 u127 127),(R Z6835 u4 4),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3601⟩,⟨⟨(R u7 Z725 7),(R (R Z4839 u76 76) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1902,(R Z5681 u100 100),Z1902,Z1902⟩,⟨(R Z2638 u52 52),Z6975,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4111 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,Z5014,Z1076,Z1076⟩,⟨(R u57 Z2089 57),Z5841,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7764 u28 28) u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4498 u100 100) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1374,(R Z5289 u120 120),Z1374,Z1374⟩,⟨(R u107 Z2271 107),(R Z6756 u4 4),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3378⟩,⟨⟨(R u107 Z535 107),(R (R Z4712 u117 117) u120 120),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1703 65),Z5600,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2487,(R Z6856 u4 4),Z2487,Z2487⟩,Z3656⟩,⟨⟨Z770,(R Z4861 u76 76),Z770,Z770⟩,⟨Z1950,(R Z5700 u100 100),Z1950,Z1950⟩,⟨Z2665,Z7023,Z2665,Z2665⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4245,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1114 82),(R Z5044 u120 120),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2159,Z6057,Z2159,Z2159⟩,Z3071⟩,⟨⟨(R u7 Z337 7),Z4564,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5435,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2345 u125 125),(R Z6785 u4 4),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3430⟩,⟨⟨Z647,(R Z4749 u76 76),Z647,Z647⟩,⟨Z1746,(R Z5628 u117 117),Z1746,Z1746⟩,⟨Z2506,(R (R Z6872 u4 4) u52 52),Z2506,Z2506⟩,Z3715⟩,⟨⟨Z804,(R (R Z4891 u76 76) u120 120),Z804,Z804⟩,⟨Z1972,Z5730,Z1972,Z1972⟩,⟨(R u62 Z2777 62),(R Z7285 u52 52),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3885⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4422 u100 100),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1161 71),Z5241,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2188 u122 122),(R Z6720 u4 4),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R Z3120 u122 122)⟩,⟨⟨Z387,(R Z4635 u117 117),Z387,Z387⟩,⟨Z1606,Z5457,Z1606,Z1606⟩,⟨(R u126 Z2384 126),(R Z6817 u4 4),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3503⟩,⟨⟨Z683,(R Z4806 u76 76),Z683,Z683⟩,⟨(R u107 Z1805 107),(R Z5653 u100 100),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2586 u18 18) u52 52),Z6920,(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,Z3775⟩,⟨⟨(R u65 Z856 65),(R Z4954 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2007 71),(R Z5765 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 Z2830 63),Z7470,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R (R Z4002 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4063,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52),(R Z4996 u100 100),(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52)⟩,⟨Z2052,Z5823,Z2052,Z2052⟩,⟨(R u57 Z2935 57),(R Z7725 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z292,(R Z4474 u100 100),Z292,Z292⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5265 u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2242,(R Z6742 u4 4),Z2242,Z2242⟩,Z3319⟩,⟨⟨(R u90 Z476 90),(R Z4682 u120 120),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u1 Z1663 1),(R Z5504 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,(R (R Z6839 u4 4) u28 28),Z2461,Z2461⟩,Z3614⟩,⟨⟨(R u71 Z740 71),(R (R Z4844 u76 76) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1922 u117 117),(R Z5685 u100 100),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2647,Z6979,Z2647,Z2647⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4203,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1097 u18 18),(R Z5018 u120 120),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u121 Z2115 121),(R Z5850 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7808,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4504 u100 100) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1390 u89 89),(R Z5295 u120 120),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2295,(R Z6760 u4 4),Z2295,Z2295⟩,Z3385⟩,⟨⟨Z550,(R Z4734 u76 76),Z550,Z550⟩,⟨Z1715,(R Z5605 u120 120),Z1715,Z1715⟩,⟨Z2491,(R Z6860 u4 4),Z2491,Z2491⟩,Z3672⟩,⟨⟨Z775,(R Z4866 u76 76),Z775,Z775⟩,⟨Z1955,Z5709,Z1955,Z1955⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7027,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4323 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1126 u94 94),(R Z5210 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2163,Z6405,Z2163,Z2163⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u7 Z344 7),(R Z4573 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1521 u26 26) u29 29),Z5441,(R (R Z1521 u26 26) u29 29),(R (R Z1521 u26 26) u29 29)⟩,⟨(R u62 Z2354 62),(R Z6790 u4 4),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3451⟩,⟨⟨Z657,(R Z4774 u76 76),Z657,Z657⟩,⟨Z1758,Z5633,Z1758,Z1758⟩,⟨(R u57 Z2515 57),(R (R Z6876 u4 4) u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3738⟩,⟨⟨Z808,(R Z4896 u76 76),Z808,Z808⟩,⟨Z1976,(R Z5735 u120 120),Z1976,Z1976⟩,⟨(R u62 Z2786 62),(R Z7434 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4431,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),Z5245,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2220 107),(R Z6725 u4 4),(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u65 Z418 65),Z4642,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5467,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2391 126),(R Z6823 u4 4),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3512⟩,⟨⟨(R Z699 u94 94),(R Z4811 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1820,(R Z5658 u100 100),Z1820,Z1820⟩,⟨(R u82 Z2593 82),Z6928,(R u82 Z2593 82),(R u82 Z2593 82)⟩,Z3782⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z4962 u117 117),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u71 Z2016 71),(R Z5770 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 Z2839 63),(R Z7586 u52 52),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4011 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4083,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1044 u29 29),(R Z5000 u100 100),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2071,(R Z5828 u117 117),Z2071,Z2071⟩,⟨(R u57 Z2945 57),(R Z7743 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z296,(R Z4487 u100 100),Z296,Z296⟩,⟨Z1355,Z5271,Z1355,Z1355⟩,⟨Z2256,(R (R Z6746 u4 4) u52 52),Z2256,Z2256⟩,Z3328⟩,⟨⟨(R u90 Z486 90),(R Z4695 u117 117),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u1 Z1675 1),(R Z5590 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2475 u64 64),(R (R Z6844 u4 4) u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3618⟩,⟨⟨(R u71 Z748 71),(R Z4849 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1928,(R (R Z5690 u100 100) u120 120),Z1928,Z1928⟩,⟨Z2656,(R Z6995 u28 28),Z2656,Z2656⟩,Z3832⟩⟩,⟨⟨⟨Z35,Z4215,Z35,Z35⟩,⟨(R Z1101 u18 18),(R Z5032 u117 117),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5858 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7831,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z328 71),Z4523,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u90 Z1424 90),Z5301,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2318 u61 61),(R Z6764 u4 4),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3412⟩,⟨⟨Z599,(R Z4740 u76 76),Z599,Z599⟩,⟨Z1726,Z5611,Z1726,Z1726⟩,⟨Z2498,(R Z6864 u4 4),Z2498,Z2498⟩,Z3689⟩,⟨⟨Z780,(R (R Z4880 u76 76) u120 120),Z780,Z780⟩,⟨Z1961,(R Z5713 u117 117),Z1961,Z1961⟩,⟨Z2735,Z7158,Z2735,Z2735⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4343,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5218 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2173,Z6513,Z2173,Z2173⟩,Z3106⟩,⟨⟨(R u71 Z364 71),(R Z4579 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u63 Z1572 63),(R Z5447 u100 100),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u62 Z2362 62),(R (R Z6808 u4 4) u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3456⟩,⟨⟨Z667,(R (R Z4780 u76 76) u117 117),Z667,Z667⟩,⟨(R Z1762 u100 100),Z5638,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2541 121),(R Z6880 u4 4),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3756⟩,⟨⟨(R u1 Z823 1),Z4922,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1986 7),Z5745,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2792 62),(R Z7447 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z3959 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4443,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5251 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2224 107),(R (R Z6729 u4 4) u52 52),(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z431 65),Z4654,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1637,Z5482,Z1637,Z1637⟩,⟨(R u63 Z2404 63),(R (R Z6827 u4 4) u52 52),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3525⟩,⟨⟨(R Z704 u94 94),(R Z4830 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1843 u4 4) u52 52),(R Z5664 u100 100),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨(R u82 Z2602 82),Z6934,(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3787⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z4981,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u71 Z2022 71),(R Z5776 u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7633 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4023 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4099,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1051 93),Z5006,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z2080 u120 120),(R Z5833 u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2955 121),(R (R Z7757 u28 28) u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4492 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1364 u28 28),Z5285,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2260,(R Z6752 u4 4),Z2260,Z2260⟩,Z3341⟩,⟨⟨Z514,Z4703,Z514,Z514⟩,⟨(R u65 Z1695 65),(R (R Z5594 u100 100) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2481,(R Z6849 u4 4),Z2481,Z2481⟩,Z3637⟩,⟨⟨Z758,(R (R Z4855 u76 76) u117 117),Z758,Z758⟩,⟨Z1946,(R (R Z5695 u100 100) u120 120),Z1946,Z1946⟩,⟨Z2661,Z7012,Z2661,Z2661⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4231,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1106,Z5037,Z1106,Z1106⟩,⟨Z2136,(R (R Z5869 u117 117) u120 120),Z2136,Z2136⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z332 71),(R Z4539 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u93 Z1487 93),(R Z5308 u117 117),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2336,(R Z6773 u4 4),Z2336,Z2336⟩,Z3422⟩,⟨⟨Z632,(R Z4745 u76 76),Z632,Z632⟩,⟨Z1734,Z5615,Z1734,Z1734⟩,⟨Z2502,(R Z6868 u4 4),Z2502,Z2502⟩,Z3708⟩,⟨⟨Z794,(R (R Z4885 u76 76) u117 117),Z794,Z794⟩,⟨Z1966,Z5726,Z1966,Z1966⟩,⟨(R Z2744 u61 61),(R Z7225 u52 52),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4356 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),Z5236,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2183 u122 122),(R Z6714 u4 4),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3116⟩,⟨⟨(R u71 Z368 71),Z4626,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u93 Z1582 93),(R (R Z5451 u100 100) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u62 Z2368 62),(R Z6813 u4 4),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3471⟩,⟨⟨Z676,(R (R Z4801 u76 76) u100 100),Z676,Z676⟩,⟨Z1771,Z5645,Z1771,Z1771⟩,⟨(R Z2556 u117 117),Z6895,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3760⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z4929,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u7 Z1993 7),Z5761,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z7451 u28 28) u52 52),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z3975 u76 76)⟩⟩,⟨⟨⟨Z268,(R Z4455 u117 117),Z268,Z268⟩,⟨(R u20 Z1195 20),(R (R Z5255 u100 100) u120 120),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u107 Z2232 107),(R Z6733 u4 4),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z453,(R Z4663 u120 120),Z453,Z453⟩,⟨Z1642,Z5486,Z1642,Z1642⟩,⟨Z2429,(R Z6831 u4 4),Z2429,Z2429⟩,Z3531⟩,⟨⟨(R u7 Z716 7),(R (R Z4834 u76 76) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1894,(R (R Z5668 u100 100) u117 117),Z1894,Z1894⟩,⟨Z2632,Z6945,Z2632,Z2632⟩,Z3805⟩,⟨⟨(R u20 Z924 20),Z4986,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2035,Z5781,Z2035,Z2035⟩,⟨Z2882,Z7677,Z2882,Z2882⟩,(R (R Z4033 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4042 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z964 u84 84),(R Z4992 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2047,(R Z5819 u117 117),Z2047,Z2047⟩,⟨(R Z2902 u64 64),(R Z7696 u28 28),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z289,Z4463,Z289,Z289⟩,⟨(R (R Z1230 u84 84) u120 120),Z5262,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u107 Z2239 107),(R Z6739 u4 4),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z465 u26 26),(R Z4678 u117 117),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R Z1655 u94 94),Z5497,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2454,(R Z6836 u4 4),Z2454,Z2454⟩,Z3602⟩,⟨⟨(R u71 Z733 71),(R (R Z4841 u76 76) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1919,(R Z5682 u100 100),Z1919,Z1919⟩,⟨Z2640,Z6976,Z2640,Z2640⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4115,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1078,Z5015,Z1078,Z1078⟩,⟨(R u57 Z2091 57),Z5845,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7768 u28 28) u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4499 u100 100) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1375,Z5290,Z1375,Z1375⟩,⟨(R u107 Z2274 107),(R Z6757 u4 4),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3380⟩,⟨⟨(R u107 Z538 107),(R Z4715 u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u65 Z1704 65),Z5601,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2488,(R Z6857 u4 4),Z2488,Z2488⟩,Z3658⟩,⟨⟨Z771,(R Z4862 u76 76),Z771,Z771⟩,⟨Z1951,(R (R (R Z5702 u100 100) u117 117) u120 120),Z1951,Z1951⟩,⟨Z2694,Z7024,Z2694,Z2694⟩,Z3864⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4247,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1115 82),Z5049,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2160,Z6289,Z2160,Z2160⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u7 Z338 7),Z4566,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 Z1515 62),Z5437,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2346 u125 125),(R Z6786 u4 4),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3434⟩,⟨⟨Z652,(R Z4771 u76 76),Z652,Z652⟩,⟨Z1755,(R Z5629 u120 120),Z1755,Z1755⟩,⟨Z2507,(R Z6873 u4 4),Z2507,Z2507⟩,Z3733⟩,⟨⟨(R Z805 u76 76),(R Z4892 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1973,Z5732,Z1973,Z1973⟩,⟨(R u62 Z2780 62),Z7337,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3886⟩⟩,⟨⟨⟨Z194,(R Z4423 u100 100),Z194,Z194⟩,⟨(R u71 Z1163 71),Z5242,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2216 107),(R (R Z6721 u4 4) u28 28),(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R Z3121 u122 122)⟩,⟨⟨(R u1 Z389 1),(R Z4638 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1608,(R Z5461 u120 120),Z1608,Z1608⟩,⟨(R u126 Z2386 126),(R Z6818 u4 4),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3508⟩,⟨⟨Z685,(R Z4807 u76 76),Z685,Z685⟩,⟨(R u107 Z1808 107),(R Z5655 u100 100),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2587,(R Z6922 u28 28),Z2587,Z2587⟩,Z3776⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z4956,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u71 Z2010 71),Z5766,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u63 Z2833 63),Z7479,(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R Z4006 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4071,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),(R Z4997 u100 100),(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52)⟩,⟨Z2053,(R Z5824 u117 117),Z2053,Z2053⟩,⟨(R u57 Z2936 57),(R Z7730 u52 52),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z293,(R Z4475 u100 100),Z293,Z293⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5266,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2253,(R Z6743 u4 4),Z2253,Z2253⟩,Z3321⟩,⟨⟨(R u90 Z483 90),(R Z4683 u120 120),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u1 Z1669 1),(R Z5506 u120 120),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2463,(R (R Z6840 u4 4) u28 28),Z2463,Z2463⟩,Z3615⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4845 u76 76) u100 100) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1923 u117 117),(R Z5687 u100 100),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2649,(R Z6982 u28 28),Z2649,Z2649⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4204,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1098 u18 18),Z5019,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u121 Z2117 121),(R Z5853 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),Z7818,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4505 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1391 u89 89),Z5296,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2297,(R Z6761 u4 4),Z2297,Z2297⟩,Z3386⟩,⟨⟨Z553,(R Z4736 u76 76),Z553,Z553⟩,⟨Z1720,Z5606,Z1720,Z1720⟩,⟨Z2493,(R (R Z6861 u4 4) u52 52),Z2493,Z2493⟩,Z3674⟩,⟨⟨Z776,(R Z4876 u76 76),Z776,Z776⟩,⟨Z1956,Z5710,Z1956,Z1956⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z7029 u52 52),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3874⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4324 u100 100),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1129,Z5211,Z1129,Z1129⟩,⟨Z2164,Z6445,Z2164,Z2164⟩,Z3102⟩,⟨⟨(R u71 Z361 71),(R Z4575 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1553,(R Z5443 u100 100),Z1553,Z1553⟩,⟨(R u62 Z2356 62),(R (R Z6791 u4 4) u52 52),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3452⟩,⟨⟨Z663,(R Z4776 u76 76),Z663,Z663⟩,⟨(R Z1759 u100 100),(R Z5634 u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z2516 57),(R Z6877 u4 4),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3739⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4898 u76 76) u117 117) u120 120),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1977,Z5736,Z1977,Z1977⟩,⟨(R u62 Z2787 62),(R Z7444 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4432,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5247 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2221 107),(R Z6726 u4 4),(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z422 65),Z4643,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5469 u117 117),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 Z2393 126),(R Z6824 u4 4),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3519⟩,⟨⟨(R Z701 u94 94),(R (R Z4826 u76 76) u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1823,(R (R Z5659 u100 100) u117 117),Z1823,Z1823⟩,⟨(R u82 Z2596 82),Z6929,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3783⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z4963 u120 120),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u71 Z2018 71),(R Z5771 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 Z2840 63),(R (R Z7595 u28 28) u52 52),(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R Z4018 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4091,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1046,Z5002,Z1046,Z1046⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5829 u120 120),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u57 Z2946 57),(R (R Z7746 u28 28) u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z297,(R Z4489 u100 100),Z297,Z297⟩,⟨Z1358,(R Z5273 u117 117),Z1358,Z1358⟩,⟨Z2257,(R Z6747 u4 4),Z2257,Z2257⟩,Z3333⟩,⟨⟨(R Z488 u76 76),(R Z4698 u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1689 65),(R Z5591 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2477 u64 64),(R (R Z6845 u4 4) u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3619⟩,⟨⟨(R u71 Z749 71),(R Z4851 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1931,(R Z5691 u100 100),Z1931,Z1931⟩,⟨Z2658,(R Z6996 u28 28),Z2658,Z2658⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4223,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1102 u18 18),(R Z5033 u120 120),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5860 u120 120),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3033 57),Z7833,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4527,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1427,(R Z5304 u120 120),Z1427,Z1427⟩,⟨(R Z2319 u61 61),(R (R Z6769 u4 4) u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3413⟩,⟨⟨Z621,(R Z4741 u76 76),Z621,Z621⟩,⟨Z1727,Z5612,Z1727,Z1727⟩,⟨Z2499,(R Z6865 u4 4),Z2499,Z2499⟩,Z3691⟩,⟨⟨Z782,(R Z4881 u76 76),Z782,Z782⟩,⟨Z1962,(R Z5714 u120 120),Z1962,Z1962⟩,⟨(R Z2740 u61 61),(R Z7165 u52 52),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4346,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5219 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2175,(R Z6525 u52 52),Z2175,Z2175⟩,Z3107⟩,⟨⟨(R u71 Z365 71),Z4582,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1574 u29 29),(R Z5448 u100 100),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u62 Z2364 62),(R Z6810 u4 4),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3458⟩,⟨⟨Z673,(R (R Z4781 u76 76) u120 120),Z673,Z673⟩,⟨Z1763,(R Z5639 u117 117),Z1763,Z1763⟩,⟨(R u121 Z2542 121),(R (R Z6881 u4 4) u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3757⟩,⟨⟨(R u1 Z825 1),Z4924,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1987 7),(R (R Z5747 u117 117) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2815 126),(R Z7448 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z3963 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4447,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,(R Z5252 u100 100),Z1182,Z1182⟩,⟨(R u107 Z2225 107),(R Z6730 u4 4),(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R Z436 u89 89),Z4655,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1638,Z5483,Z1638,Z1638⟩,⟨(R u63 Z2415 63),(R Z6828 u4 4),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3527⟩,⟨⟨(R u7 Z710 7),(R Z4831 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1844 u4 4) u52 52),(R Z5665 u100 100),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R u82 Z2605 82),(R Z6936 u28 28),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3789⟩,⟨⟨Z917,Z4983,Z917,Z917⟩,⟨(R u71 Z2023 71),Z5777,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z7650 u28 28) u52 52),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4103,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1054 93),(R Z5009 u120 120),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5835 u120 120),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u121 Z2956 121),(R (R Z7761 u28 28) u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4494 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1365 u28 28),Z5286,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2261,(R Z6753 u4 4),Z2261,Z2261⟩,Z3372⟩,⟨⟨(R Z515 u43 43),Z4704,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u65 Z1698 65),(R (R Z5595 u100 100) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2482,(R Z6852 u4 4),Z2482,Z2482⟩,Z3644⟩,⟨⟨Z761,(R (R Z4856 u76 76) u120 120),Z761,Z761⟩,⟨Z1947,(R Z5696 u100 100),Z1947,Z1947⟩,⟨Z2662,(R Z7014 u52 52),Z2662,Z2662⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4235,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z1108 82),(R Z5038 u117 117),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2145,(R Z5957 u4 4),Z2145,Z2145⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u71 Z333 71),(R Z4542 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z5310 u120 120),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2339,(R (R Z6777 u4 4) u52 52),Z2339,Z2339⟩,Z3424⟩,⟨⟨(R u93 Z635 93),(R Z4746 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1736,Z5625,Z1736,Z1736⟩,⟨Z2503,(R Z6869 u4 4),Z2503,Z2503⟩,Z3710⟩,⟨⟨Z798,(R (R Z4886 u76 76) u120 120),Z798,Z798⟩,⟨Z1968,Z5727,Z1968,Z1968⟩,⟨(R Z2745 u61 61),(R Z7238 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4358 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),Z5237,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2185 u122 122),(R Z6715 u4 4),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3117⟩,⟨⟨(R u71 Z369 71),Z4627,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u93 Z1590 93),(R Z5452 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 Z2377 126),(R Z6814 u4 4),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3472⟩,⟨⟨Z677,(R Z4802 u76 76),Z677,Z677⟩,⟨(R Z1787 u43 43),(R (R Z5647 u117 117) u120 120),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2560,Z6896,Z2560,Z2560⟩,Z3762⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z4930,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u7 Z1995 7),Z5762,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2825,Z7457,Z2825,Z2825⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨Z269,(R Z4456 u117 117),Z269,Z269⟩,⟨Z1197,(R Z5256 u100 100),Z1197,Z1197⟩,⟨(R u107 Z2235 107),(R Z6735 u4 4),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z461 u26 26),Z4666,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1649,Z5488,Z1649,Z1649⟩,⟨Z2431,(R Z6832 u4 4),Z2431,Z2431⟩,Z3533⟩,⟨⟨(R u7 Z719 7),(R (R Z4835 u76 76) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1897,(R (R Z5669 u100 100) u120 120),Z1897,Z1897⟩,⟨Z2633,Z6965,Z2633,Z2633⟩,Z3806⟩,⟨⟨(R u20 Z926 20),(R Z4987 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2036,(R (R Z5783 u117 117) u120 120),Z2036,Z2036⟩,⟨Z2888,Z7678,Z2888,Z2888⟩,(R (R Z4035 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4043 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R Z4994 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2048,(R Z5820 u120 120),Z2048,Z2048⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7703 u52 52),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z290,(R Z4470 u100 100),Z290,Z290⟩,⟨(R (R Z1231 u84 84) u120 120),Z5263,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 Z2240 107),(R Z6740 u4 4),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u90 Z472 90),(R Z4679 u117 117),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1656 u94 94),Z5501,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2455,(R (R Z6837 u4 4) u52 52),Z2455,Z2455⟩,Z3611⟩,⟨⟨(R u71 Z736 71),(R (R Z4842 u76 76) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1920 u117 117),(R (R Z5683 u100 100) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2642,Z6977,Z2642,Z2642⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4195,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1079,Z5016,Z1079,Z1079⟩,⟨(R u57 Z2100 57),(R (R Z5847 u117 117) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7772,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4500 u100 100) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1388 u89 89),Z5292,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2280,(R Z6758 u4 4),Z2280,Z2280⟩,Z3382⟩,⟨⟨(R Z540 u76 76),(R Z4722 u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1706,Z5602,Z1706,Z1706⟩,⟨Z2489,(R Z6858 u4 4),Z2489,Z2489⟩,Z3663⟩,⟨⟨Z772,(R (R Z4864 u76 76) u117 117),Z772,Z772⟩,⟨Z1953,(R (R Z5703 u100 100) u117 117),Z1953,Z1953⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z7025 u52 52),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4321 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1118,(R (R Z5051 u117 117) u120 120),Z1118,Z1118⟩,⟨Z2161,Z6305,Z2161,Z2161⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u7 Z342 7),Z4570,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 Z1516 62),(R Z5439 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2348,(R Z6788 u4 4),Z2348,Z2348⟩,Z3439⟩,⟨⟨Z653,(R (R Z4772 u76 76) u100 100),Z653,Z653⟩,⟨Z1756,Z5630,Z1756,Z1756⟩,⟨(R u57 Z2509 57),(R Z6874 u4 4),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3735⟩,⟨⟨(R Z806 u76 76),(R (R Z4894 u76 76) u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1974,Z5733,Z1974,Z1974⟩,⟨(R u62 Z2781 62),(R Z7343 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4424 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5243 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2217 107),(R Z6723 u4 4),(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u1 Z398 1),(R Z4639 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1609,Z5465,Z1609,Z1609⟩,⟨(R u126 Z2388 126),(R (R Z6819 u4 4) u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3509⟩,⟨⟨Z687,(R (R Z4809 u76 76) u117 117),Z687,Z687⟩,⟨(R Z1814 u100 100),(R Z5656 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2589,Z6923,Z2589,Z2589⟩,Z3778⟩,⟨⟨(R u82 Z897 82),Z4958,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u71 Z2012 71),Z5768,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 Z2834 63),(R Z7481 u52 52),(R u63 Z2834 63),(R u63 Z2834 63)⟩,(R Z4007 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4074 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R u20 (R (R Z996 u4 4) u18 18) 20) u28 28) u52 52),(R (R Z4998 u100 100) u117 117),(R (R (R u20 (R (R Z996 u4 4) u18 18) 20) u28 28) u52 52),(R (R (R u20 (R (R Z996 u4 4) u18 18) 20) u28 28) u52 52)⟩,⟨Z2054,(R Z5825 u120 120),Z2054,Z2054⟩,⟨(R u57 Z2939 57),(R Z7732 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z294,(R Z4482 u100 100),Z294,Z294⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5269,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2254,(R Z6744 u4 4),Z2254,Z2254⟩,Z3322⟩,⟨⟨Z484,(R Z4684 u120 120),Z484,Z484⟩,⟨(R u1 Z1672 1),(R Z5587 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2467,(R (R Z6841 u4 4) u28 28),Z2467,Z2467⟩,Z3616⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4846 u76 76) u100 100) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1924,(R Z5688 u100 100),Z1924,Z1924⟩,⟨Z2651,Z6991,Z2651,Z2651⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4206 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1099 u18 18),Z5029,(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u121 Z2119 121),Z5855,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3022 57),Z7820,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4506 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1393 u89 89),(R Z5299 u117 117),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2310,(R (R Z6762 u4 4) u52 52),Z2310,Z2310⟩,Z3388⟩,⟨⟨Z559,(R Z4738 u76 76),Z559,Z559⟩,⟨Z1723,Z5609,Z1723,Z1723⟩,⟨Z2495,(R Z6862 u4 4),Z2495,Z2495⟩,Z3675⟩,⟨⟨Z777,(R Z4877 u76 76),Z777,Z777⟩,⟨Z1957,Z5711,Z1957,Z1957⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7146,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z3875⟩⟩,⟨⟨⟨Z88,Z4330,Z88,Z88⟩,⟨(R u7 Z1132 7),Z5214,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2166,(R Z6493 u28 28),Z2166,Z2166⟩,Z3104⟩,⟨⟨(R u71 Z362 71),(R Z4576 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u63 Z1560 63),(R Z5444 u100 100),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u62 Z2358 62),(R Z6806 u4 4),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3454⟩,⟨⟨Z664,(R Z4777 u76 76),Z664,Z664⟩,⟨(R Z1760 u100 100),(R Z5635 u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2518 57),(R Z6878 u4 4),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3741⟩,⟨⟨(R Z810 u76 76),(R (R Z4899 u76 76) u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u7 Z1981 7),(R Z5739 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2789 62),(R Z7445 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3951⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4439,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5248 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2222 107),(R Z6727 u4 4),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z424 65),Z4644,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5471,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2394 126),(R Z6825 u4 4),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3521⟩,⟨⟨(R Z702 u94 94),(R Z4827 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1829,(R (R Z5660 u100 100) u120 120),Z1829,Z1829⟩,⟨Z2598,(R Z6930 u52 52),Z2598,Z2598⟩,Z3784⟩,⟨⟨(R u82 Z909 82),(R Z4979 u100 100),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u71 Z2019 71),Z5772,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2848,(R Z7621 u52 52),Z2848,Z2848⟩,(R Z4019 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4094,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1047 u29 29),Z5004,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z2078 u100 100),Z5830,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2947 57),(R (R Z7752 u28 28) u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z298,(R Z4490 u100 100),Z298,Z298⟩,⟨Z1361,(R Z5274 u120 120),Z1361,Z1361⟩,⟨Z2258,(R Z6749 u4 4),Z2258,Z2258⟩,Z3335⟩,⟨⟨Z493,(R Z4699 u120 120),Z493,Z493⟩,⟨(R u65 Z1692 65),(R Z5592 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2478 u64 64),(R (R (R Z6846 u4 4) u28 28) u52 52),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3620⟩,⟨⟨(R u71 Z751 71),(R Z4852 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1937,(R Z5693 u100 100),Z1937,Z1937⟩,⟨Z2659,Z7003,Z2659,Z2659⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4226,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z1103 82),Z5034,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u121 Z2126 121),(R Z5864 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3046 121),Z7834,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4530,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1433 90),Z5305,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2320 u61 61),(R Z6771 u4 4),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3415⟩,⟨⟨(R u93 Z628 93),(R Z4743 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1729,(R Z5613 u117 117),Z1729,Z1729⟩,⟨Z2500,(R Z6866 u4 4),Z2500,Z2500⟩,Z3696⟩,⟨⟨Z783,(R Z4883 u76 76),Z783,Z783⟩,⟨Z1963,Z5715,Z1963,Z1963⟩,⟨(R Z2741 u61 61),(R Z7192 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4351,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),Z5220,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2177,Z6529,Z2177,Z2177⟩,Z3114⟩,⟨⟨(R u71 Z366 71),Z4583,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u93 Z1580 93),(R Z5449 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u62 Z2365 62),(R Z6811 u4 4),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3469⟩,⟨⟨Z674,(R Z4782 u76 76),Z674,Z674⟩,⟨(R Z1764 u100 100),(R Z5640 u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2547 121),(R (R Z6883 u4 4) u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3758⟩,⟨⟨(R u1 Z827 1),(R Z4925 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1990 7),(R Z5748 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2816 126),(R Z7449 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3967⟩⟩,⟨⟨⟨Z247,Z4448,Z247,Z247⟩,⟨(R u20 Z1189 20),(R Z5253 u100 100),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u107 Z2226 107),(R Z6731 u4 4),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u63 Z3230 63)⟩,⟨⟨Z440,(R Z4659 u117 117),Z440,Z440⟩,⟨Z1639,(R Z5484 u117 117),Z1639,Z1639⟩,⟨(R Z2423 u43 43),(R (R Z6829 u4 4) u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3528⟩,⟨⟨(R u7 Z713 7),(R Z4832 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1871,(R Z5666 u100 100),Z1871,Z1871⟩,⟨(R Z2607 u122 122),Z6940,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3801⟩,⟨⟨(R u20 Z919 20),Z4984,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z2024,(R Z5779 u117 117),Z2024,Z2024⟩,⟨(R (R Z2876 u120 120) u127 127),Z7674,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4107 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1060 93),Z5010,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5839 u117 117),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u121 Z2961 121),(R Z7762 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4495 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1372,Z5287,Z1372,Z1372⟩,⟨Z2262,(R (R Z6754 u4 4) u28 28),Z2262,Z2262⟩,Z3373⟩,⟨⟨(R Z519 u43 43),(R (R Z4710 u117 117) u120 120),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1700 65),(R Z5596 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2485,(R (R Z6854 u4 4) u52 52),Z2485,Z2485⟩,Z3645⟩,⟨⟨Z764,(R Z4857 u76 76),Z764,Z764⟩,⟨Z1948,(R (R Z5698 u100 100) u117 117),Z1948,Z1948⟩,⟨Z2663,Z7016,Z2663,Z2663⟩,Z3861⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4239 u117 117),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1109 82),(R Z5039 u120 120),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2151,(R Z5961 u4 4),Z2151,Z2151⟩,(R u121 Z3059 121)⟩,⟨⟨Z334,(R Z4543 u120 120),Z334,Z334⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z5431 u100 100),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2342 u125 125),(R Z6782 u4 4),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3425⟩,⟨⟨(R u93 Z637 93),(R (R Z4747 u76 76) u117 117),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1743,Z5626,Z1743,Z1743⟩,⟨Z2504,(R Z6870 u4 4),Z2504,Z2504⟩,Z3712⟩,⟨⟨Z799,(R Z4887 u76 76),Z799,Z799⟩,⟨Z1969,(R Z5728 u117 117),Z1969,Z1969⟩,⟨Z2772,Z7266,Z2772,Z2772⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4359 u120 120),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),Z5239,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2186 u122 122),(R Z6716 u4 4),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R Z3118 u122 122)⟩,⟨⟨(R u71 Z370 71),Z4631,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u93 Z1591 93),Z5454,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u126 Z2380 126),(R Z6815 u4 4),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3500⟩,⟨⟨Z679,(R Z4803 u76 76),Z679,Z679⟩,⟨(R Z1790 u43 43),(R Z5648 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2581 u52 52),Z6905,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3763⟩,⟨⟨(R u65 Z849 65),(R Z4933 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1996 7),Z5763,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2826,Z7464,Z2826,Z2826⟩,(R Z3991 u76 76)⟩⟩,⟨⟨⟨Z270,(R Z4459 u120 120),Z270,Z270⟩,⟨(R u20 Z1200 20),Z5258,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u107 Z2236 107),(R Z6736 u4 4),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z462,Z4667,Z462,Z462⟩,⟨Z1650,(R Z5490 u117 117),Z1650,Z1650⟩,⟨(R u107 Z2432 107),(R Z6833 u4 4),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3534⟩,⟨⟨(R u7 Z722 7),(R Z4836 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1898,(R Z5670 u100 100),Z1898,Z1898⟩,⟨(R Z2634 u52 52),(R Z6972 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3808⟩,⟨⟨Z943,(R Z4988 u120 120),Z943,Z943⟩,⟨Z2041,(R Z5784 u117 117),Z2041,Z2041⟩,⟨Z2894,(R Z7688 u28 28),Z2894,Z2894⟩,(R (R Z4036 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4055,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z967 u84 84),(R Z4995 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2050,Z5821,Z2050,Z2050⟩,⟨(R u57 Z2933 57),Z7719,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z291,(R Z4471 u100 100),Z291,Z291⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5264 u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u107 Z2241 107),(R Z6741 u4 4),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z473,(R Z4680 u117 117),Z473,Z473⟩,⟨(R Z1658 u94 94),(R (R Z5503 u117 117) u120 120),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2458,(R Z6838 u4 4),Z2458,Z2458⟩,Z3613⟩,⟨⟨(R u71 Z739 71),(R (R Z4843 u76 76) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1921 u117 117),(R (R Z5684 u100 100) u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2643,Z6978,Z2643,Z2643⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4196,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1084,(R Z5017 u117 117),Z1084,Z1084⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5848 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3018,Z7804,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4502 u100 100) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1389 u89 89),(R Z5294 u117 117),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6759 u4 4),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3384⟩,⟨⟨Z547,(R Z4723 u120 120),Z547,Z547⟩,⟨Z1712,(R Z5604 u117 117),Z1712,Z1712⟩,⟨Z2490,(R Z6859 u4 4),Z2490,Z2490⟩,Z3671⟩,⟨⟨Z774,(R (R Z4865 u76 76) u120 120),Z774,Z774⟩,⟨Z1954,(R (R Z5705 u100 100) u120 120),Z1954,Z1954⟩,⟨(R (R Z2714 u84 84) u120 120),Z7026,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4322 u100 100),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1121 82),Z5209,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2162,(R Z6309 u28 28),Z2162,Z2162⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u7 Z343 7),Z4571,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 Z1520 62),(R Z5440 u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2351 62),(R Z6789 u4 4),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3445⟩,⟨⟨Z654,(R Z4773 u76 76),Z654,Z654⟩,⟨Z1757,Z5632,Z1757,Z1757⟩,⟨(R u57 Z2512 57),(R Z6875 u4 4),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3737⟩,⟨⟨(R Z807 u76 76),(R (R Z4895 u76 76) u120 120),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1975,(R Z5734 u117 117),Z1975,Z1975⟩,⟨(R u62 Z2783 62),Z7387,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3915⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4427,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5244 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2219 107),(R Z6724 u4 4),(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u65 Z415 65),(R Z4640 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1614,Z5466,Z1614,Z1614⟩,⟨(R u126 Z2390 126),(R Z6822 u4 4),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3510⟩,⟨⟨Z689,(R (R Z4810 u76 76) u120 120),Z689,Z689⟩,⟨Z1819,(R Z5657 u100 100),Z1819,Z1819⟩,⟨(R u82 Z2590 82),Z6926,(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3780⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z4959,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u71 Z2013 71),Z5769,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 Z2836 63),(R Z7578 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4079,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R (R Z4999 u100 100) u120 120),Z1023,Z1023⟩,⟨Z2058,Z5826,Z2058,Z2058⟩,⟨(R u57 Z2940 57),(R Z7742 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z295,(R Z4486 u100 100),Z295,Z295⟩,⟨Z1341,Z5270,Z1341,Z1341⟩,⟨Z2255,(R Z6745 u4 4),Z2255,Z2255⟩,Z3323⟩,⟨⟨(R u90 Z485 90),Z4687,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u1 Z1674 1),(R Z5588 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2472,(R (R Z6843 u4 4) u28 28),Z2472,Z2472⟩,Z3617⟩,⟨⟨(R u71 Z746 71),(R (R Z4847 u76 76) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1925,(R (R Z5689 u100 100) u117 117),Z1925,Z1925⟩,⟨Z2655,(R Z6993 u28 28),Z2655,Z2655⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4207 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1100,Z5030,Z1100,Z1100⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5857 u117 117) u120 120),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7822,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z327 71),Z4514,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u90 Z1421 90),(R Z5300 u120 120),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2316 u61 61),(R Z6763 u4 4),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3390⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R (R Z4739 u76 76) u100 100),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨Z1724,Z5610,Z1724,Z1724⟩,⟨Z2497,(R Z6863 u4 4),Z2497,Z2497⟩,Z3677⟩,⟨⟨Z779,(R (R Z4879 u76 76) u117 117),Z779,Z779⟩,⟨Z1960,Z5712,Z1960,Z1960⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z7147,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4342,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),Z5216,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2171,Z6497,Z2171,Z2171⟩,Z3105⟩,⟨⟨(R u71 Z363 71),(R Z4578 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u63 Z1571 63),(R Z5446 u100 100),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u62 Z2360 62),(R Z6807 u4 4),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3455⟩,⟨⟨Z665,(R Z4778 u76 76),Z665,Z665⟩,⟨(R Z1761 u100 100),Z5636,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2535 121),(R (R Z6879 u4 4) u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3754⟩,⟨⟨Z811,(R (R Z4901 u76 76) u120 120),Z811,Z811⟩,⟨(R u7 Z1984 7),Z5741,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2790 62),(R Z7446 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4440,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5250 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2223 107),(R Z6728 u4 4),(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u65 Z428 65),Z4650,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5481,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2401,(R Z6826 u4 4),Z2401,Z2401⟩,Z3524⟩,⟨⟨(R Z703 u94 94),(R Z4828 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1839 u52 52),(R Z5661 u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u82 Z2599 82),Z6931,(R u82 Z2599 82),(R u82 Z2599 82)⟩,Z3786⟩,⟨⟨(R u90 (R u82 Z910 82) 90),Z4980,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u71 Z2021 71),(R Z5775 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7625 u52 52),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4095,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1049 u29 29),Z5005,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z5832 u117 117) u120 120),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7754 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4491 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1363 u28 28),Z5275,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2259,(R Z6751 u4 4),Z2259,Z2259⟩,Z3337⟩,⟨⟨Z496,Z4702,Z496,Z496⟩,⟨(R u65 Z1694 65),(R Z5593 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2480 u64 64),(R (R Z6847 u4 4) u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3633⟩,⟨⟨Z754,(R Z4853 u76 76),Z754,Z754⟩,⟨Z1945,(R (R Z5694 u100 100) u117 117),Z1945,Z1945⟩,⟨Z2660,Z7010,Z2660,Z2660⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4227,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,Z5036,Z1105,Z1105⟩,⟨(R u121 Z2128 121),(R Z5866 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7848 u52 52),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4535,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5307 u117 117) u120 120),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2334,(R Z6772 u4 4),Z2334,Z2334⟩,Z3417⟩,⟨⟨(R u93 Z631 93),(R Z4744 u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1732,(R Z5614 u120 120),Z1732,Z1732⟩,⟨Z2501,(R (R Z6867 u4 4) u52 52),Z2501,Z2501⟩,Z3707⟩,⟨⟨Z788,(R Z4884 u76 76),Z788,Z788⟩,⟨Z1965,Z5725,Z1965,Z1965⟩,⟨(R Z2743 u61 61),(R Z7200 u52 52),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4355 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5235 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2180,(R Z6713 u4 4),Z2180,Z2180⟩,Z3115⟩,⟨⟨(R u71 Z367 71),Z4623,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u93 Z1581 93),(R (R Z5450 u100 100) u117 117),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u62 Z2367 62),(R Z6812 u4 4),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3470⟩,⟨⟨Z675,(R Z4800 u76 76),Z675,Z675⟩,⟨Z1765,Z5641,Z1765,Z1765⟩,⟨(R u121 Z2548 121),Z6893,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3759⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z4927,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u7 Z1992 7),(R Z5750 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2818 126),(R Z7450 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨Z267,Z4451,Z267,Z267⟩,⟨(R u20 Z1193 20),(R (R Z5254 u100 100) u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u107 Z2230 107),(R Z6732 u4 4),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u63 Z3231 63)⟩,⟨⟨Z444,(R Z4662 u120 120),Z444,Z444⟩,⟨Z1640,(R Z5485 u120 120),Z1640,Z1640⟩,⟨(R u107 Z2428 107),(R Z6830 u4 4),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3530⟩,⟨⟨(R u7 Z714 7),(R Z4833 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1879,(R Z5667 u100 100),Z1879,Z1879⟩,⟨Z2613,Z6942,Z2613,Z2613⟩,Z3803⟩,⟨⟨(R u20 Z922 20),Z4985,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2030,(R Z5780 u120 120),Z2030,Z2030⟩,⟨(R (R Z2877 u117 117) u127 127),Z7675,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4031 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4110 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1072 u117 117),Z5013,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2083,(R Z5840 u120 120),Z2083,Z2083⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z7763 u28 28),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4496 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1373,(R Z5288 u117 117),Z1373,Z1373⟩,⟨(R u107 Z2269 107),(R Z6755 u4 4),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3375⟩,⟨⟨(R u107 Z532 107),(R (R Z4711 u117 117) u120 120),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u65 Z1701 65),Z5598,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2486,(R Z6855 u4 4),Z2486,Z2486⟩,Z3651⟩,⟨⟨Z765,(R Z4860 u76 76),Z765,Z765⟩,⟨Z1949,(R (R Z5699 u100 100) u120 120),Z1949,Z1949⟩,⟨Z2664,Z7022,Z2664,Z2664⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4244 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1112,Z5040,Z1112,Z1112⟩,⟨Z2157,(R Z6005 u4 4),Z2157,Z2157⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u7 Z336 7),Z4562,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5433,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2344 u125 125),(R (R Z6783 u4 4) u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3427⟩,⟨⟨(R u93 Z644 93),(R (R Z4748 u76 76) u120 120),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1744,Z5627,Z1744,Z1744⟩,⟨Z2505,(R Z6871 u4 4),Z2505,Z2505⟩,Z3713⟩,⟨⟨Z800,(R (R Z4890 u76 76) u117 117),Z800,Z800⟩,⟨Z1971,(R Z5729 u120 120),Z1971,Z1971⟩,⟨(R u62 Z2774 62),(R Z7270 u52 52),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4363,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u71 Z1158 71),Z5240,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2187 u122 122),(R Z6719 u4 4),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R Z3119 u122 122)⟩,⟨⟨Z386,(R Z4633 u117 117),Z386,Z386⟩,⟨(R Z1604 u127 127),Z5456,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2382 126),(R (R Z6816 u4 4) u52 52),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3501⟩,⟨⟨Z680,(R Z4805 u76 76),Z680,Z680⟩,⟨(R Z1791 u43 43),(R Z5650 u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2582 u18 18) u52 52),Z6911,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,Z3764⟩,⟨⟨(R u65 Z853 65),(R Z4934 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1997 7),(R Z5764 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 Z2827 63),(R Z7466 u52 52),(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z3999 u76 76)⟩⟩,⟨⟨⟨Z287,(R Z4460 u120 120),Z287,Z287⟩,⟨Z1202,Z5260,Z1202,Z1202⟩,⟨(R u107 Z2237 107),(R Z6737 u4 4),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z463 u26 26),Z4674,(R Z463 u26 26),(R Z463 u26 26)⟩,⟨Z1651,(R Z5495 u117 117),Z1651,Z1651⟩,⟨(R u107 Z2434 107),(R Z6834 u4 4),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3575⟩,⟨⟨(R u7 Z723 7),(R (R Z4838 u76 76) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1899,(R Z5680 u100 100),Z1899,Z1899⟩,⟨(R Z2635 u52 52),Z6974,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3809⟩,⟨⟨Z958,Z4989,Z958,Z958⟩,⟨Z2042,(R Z5786 u120 120),Z2042,Z2042⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7691 u28 28),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,(R (R Z4038 u76 76) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29624 ok29624)
