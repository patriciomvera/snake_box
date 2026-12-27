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
private def s37803 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162463) (lf 90117) (lf 90117)) (node (lf 15369347235) (lf 1008911876090232856) (lf 15369347235) (lf 15369347235)) (node (lf 130306155323595) (lf 1026940568519524424) (lf 130306155323595) (lf 130306155323595)) (node (lf 135805324288167) (lf 1071984264596013076) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112711552835717) (lf 126452897726475) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468967) (lf 8486367050803601473564) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 8412724223781565628506) (lf 1728595) (lf 1728595)) (node (lf 62129856716849) (lf 8781559990880253329434) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10537312403) (lf 100064618741814) (lf 10537312403) (lf 10537312403)) (node (lf 4094009373) (lf 1116987273641525292) (lf 4094009373) (lf 4094009373)) (node (lf 66526963769369) (lf 6125012663782550487052) (lf 66526963769369) (lf 66526963769369)) (node (lf 210014103650366) (lf 8191237165519779430438) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 121506572181645) (lf 1117012563684425818) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681079912863791333380) (lf 1008906379203444790) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332689952801) (lf 5903633724897170210836) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309867) (lf 936856486981271620) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335431) (lf 3539301) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 981896874993221656) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707800064226900869260) (lf 1117019159478976584) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136355080093924) (lf 828759098526138390) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1302673) (lf 123151744958475) (lf 1302673) (lf 1302673)) (node (lf 62126769446959) (lf 8412634117704157593628) (lf 62126769446959) (lf 62126769446959)) (node (lf 102762974726248130400632852) (lf 9150612004428334268512) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16510632146) (lf 882806692772347936) (lf 16510632146) (lf 16510632146))) (node (node (lf 10671546515) (lf 105560632983563) (lf 10671546515) (lf 10671546515)) (node (lf 1581121) (lf 8412697176895033917484) (lf 1581121) (lf 1581121)) (node (lf 122610245066955) (lf 7969714092754625363980) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227913) (lf 828759099868315690) (lf 3227913) (lf 3227913))) (node (node (lf 6375858207) (lf 126450951569419) (lf 6375858207) (lf 6375858207)) (node (lf 1468216364308684866) (lf 1116998268757803072) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 123709890961569) (lf 7453178241490100633620) (lf 123709890961569) (lf 123709890961569)) (node (lf 3408193) (lf 999917876880851032) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1155205) (lf 3408241) (lf 1155205) (lf 1155205)) (node (lf 11745452195) (lf 1117012562409111576) (lf 11745452195) (lf 11745452195)) (node (lf 14027448519) (lf 9150566957436944203852) (lf 14027448519) (lf 14027448519)) (node (lf 7315742765) (lf 7453367393773962166294) (lf 7315742765) (lf 7315742765))) (node (node (lf 3288473613) (lf 954848891969896476) (lf 3288473613) (lf 3288473613)) (node (lf 1515669) (lf 8486511165991677591580) (lf 1515669) (lf 1515669)) (node (lf 990910679573102740) (lf 101165808132128) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2023607) (lf 7674737335355692335136) (lf 2023607) (lf 2023607))) (node (node (lf 85232590831888008332066826) (lf 9060565064) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197695649) (lf 1116987273641852972) (lf 141300197695649) (lf 141300197695649)) (node (lf 6241820749) (lf 828759097855049740) (lf 6241820749) (lf 6241820749)) (node (lf 3195157) (lf 909828291610361904) (lf 3195157) (lf 3195157))) (node (node (lf 35736342732825) (lf 954848888546885656) (lf 35736342732825) (lf 35736342732825)) (node (lf 5436416069) (lf 981890278997311552) (lf 5436416069) (lf 5436416069)) (node (lf 6778806307) (lf 1044926382947483668) (lf 6778806307) (lf 6778806307)) (node (lf 3457353) (lf 7969930296323065118788) (lf 3457353) (lf 3457353)))) (node (node (node (lf 352267) (lf 3391869) (lf 352267) (lf 352267)) (node (lf 15906218155) (lf 7822194192156302082076) (lf 15906218155) (lf 15906218155)) (node (lf 62127843418185) (lf 981901274516242516) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211023) (lf 828750302701420570) (lf 7584211023) (lf 7584211023))) (node (node (lf 1543675923) (lf 954857684640038923) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974287310998) (lf 7822284272944942678060) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 16577519767) (lf 7010429357724455305228) (lf 16577519767) (lf 16577519767)) (node (lf 1153058410315186360) (lf 7969786164642314584102) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 33537319477261) (lf 1035944469373550603) (lf 33537319477261) (lf 33537319477261)) (node (lf 13624729795) (lf 7822338321638029361206) (lf 13624729795) (lf 13624729795)) (node (lf 6376087631) (lf 7674728317161321299980) (lf 6376087631) (lf 6376087631)) (node (lf 3473693) (lf 8191246178216592326704) (lf 3473693) (lf 3473693))) (node (node (lf 123708011454609) (lf 94565516541976) (lf 123708011454609) (lf 123708011454609)) (node (lf 981897982156300426) (lf 954875276826345544) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15369789637) (lf 7305793440084505690132) (lf 15369789637) (lf 15369789637)) (node (lf 3342673) (lf 8781650087062056714310) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 155659) (lf 3342687) (lf 155659) (lf 155659)) (node (lf 15369347205) (lf 105560632983576) (lf 15369347205) (lf 15369347205)) (node (lf 112713566560397) (lf 1117012562409111624) (lf 112713566560397) (lf 112713566560397)) (node (lf 127008828350631) (lf 7231844335302459260950) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7527046280383705464964) (lf 100064618266648) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 918820090991411228) (lf 12819243183) (lf 12819243183)) (node (lf 1745107) (lf 8486529214475047567450) (lf 1745107) (lf 1745107)) (node (lf 1657386792527724592) (lf 828753601639006240) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 117108525670533) (lf 105557948629003) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362592311) (lf 8412634126500250615852) (lf 4362592311) (lf 4362592311)) (node (lf 15101272277) (lf 7010456379322219577356) (lf 15101272277) (lf 15101272277)) (node (lf 141303889002688) (lf 7969885243834116915238) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 990878240020267148) (lf 123154362925152) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182403) (lf 9150620988537844842550) (lf 125908377182403) (lf 125908377182403)) (node (lf 12986944728738600517664) (lf 828744804740546580) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3440941) (lf 1071964475802632260) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597579) (lf 3457383) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 112157702848536) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 8043735291414593568844) (lf 1695823) (lf 1695823)) (node (lf 16644907238) (lf 7674638250666331865110) (lf 16644907238) (lf 16644907238))) (node (node (lf 1433739) (lf 9060565016) (lf 1433739) (lf 1433739)) (node (lf 62126769446957) (lf 8265096193911231774748) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510599237843) (lf 1117015860944175200) (lf 121510599237843) (lf 121510599237843)) (node (lf 2023543) (lf 972878685319921696) (lf 2023543) (lf 2023543))) (node (node (lf 18143619768341) (lf 112159514787912) (lf 18143619768341) (lf 18143619768341)) (node (lf 1441187619047702576) (lf 9150566939844758159404) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 999920078253867210) (lf 7305658327697637818380) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195149) (lf 127555698245674) (lf 3195149) (lf 3195149))) (node (node (lf 14966595743) (lf 1117019160754192486) (lf 14966595743) (lf 14966595743)) (node (lf 1468229558850871362) (lf 8412634137495366893632) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 141302345441441) (lf 828750302298767380) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522881) (lf 7674728344649111994430) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1613957) (lf 3539313) (lf 1613957) (lf 1613957)) (node (lf 26941055131661) (lf 123152819290136) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 1008918474234003532) (lf 14966972619) (lf 14966972619)) (node (lf 7315693645) (lf 1044942875756363798) (lf 7315693645) (lf 7315693645))) (node (node (lf 663569) (lf 1008892084880637963) (lf 663569) (lf 663569)) (node (lf 11437512784544503578662) (lf 1026906484464451612) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967054535) (lf 101166881873968) (lf 14967054535) (lf 14967054535)) (node (lf 1693419988264583256) (lf 1044946174962384928) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 120407060603027) (lf 9329049672) (lf 120407060603027) (lf 120407060603027)) (node (lf 1153027620231119008) (lf 864791191127326774) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 14832853205) (lf 7674638245168773726220) (lf 14832853205) (lf 14832853205)) (node (lf 3211543) (lf 1071957878195994672) (lf 3211543) (lf 3211543))) (node (node (lf 35736342700049) (lf 1035913683047514136) (lf 35736342700049) (lf 35736342700049)) (node (lf 1663051) (lf 8486511185782886891584) (lf 1663051) (lf 1663051)) (node (lf 15369789603) (lf 7231916391796985692180) (lf 15369789603) (lf 15369789603)) (node (lf 3244363) (lf 1044953873959813188) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1400971) (lf 3506557) (lf 1400971) (lf 1400971)) (node (lf 130304007577741) (lf 774704905331245084) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192721) (lf 1008922871877861460) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449960527) (lf 7453250302382673575962) (lf 7449960527) (lf 7449960527))) (node (node (lf 10403094675) (lf 1035922479140667403) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 8486367059599694495788) (lf 16711622839) (lf 16711622839)) (node (lf 1108004269683425430) (lf 7674512144379207122956) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 892989) (lf 891813892429758502) (lf 892989) (lf 892989))) (node (node (lf 85835946946058649289785356) (lf 116555749425163) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15235375299) (lf 8043735279319965663286) (lf 15235375299) (lf 15235375299)) (node (lf 123710025195727) (lf 7674737324360576057356) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211553) (lf 7969930285327948841008) (lf 3211553) (lf 3211553))) (node (node (lf 8265006124671624773776) (lf 918834384642424856) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 44535388921925) (lf 1035940071326974024) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676933) (lf 8191237155624174780436) (lf 15906676933) (lf 15906676933)) (node (lf 3473749) (lf 1044949476315889738) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548883) (lf 3490145) (lf 548883) (lf 548883)) (node (lf 3154436131) (lf 119852807815192) (lf 3154436131) (lf 3154436131)) (node (lf 130306155323589) (lf 123152819290184) (lf 130306155323589) (lf 130306155323589)) (node (lf 135805189808295) (lf 828753600967917590) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 253969) (lf 9060286488) (lf 253969) (lf 253969)) (node (lf 16040452267) (lf 1026906483658915868) (lf 16040452267) (lf 16040452267)) (node (lf 1794259) (lf 1035947768177016922) (lf 1794259) (lf 1794259)) (node (lf 974947) (lf 1044926383752790048) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 981890277923356683) (lf 1237015) (lf 1237015)) (node (lf 12953575607) (lf 9150503889449974857772) (lf 12953575607) (lf 12953575607)) (node (lf 136354476007636) (lf 7969687071156861091852) (lf 136354476007636) (lf 136354476007636)) (node (lf 3252619) (lf 7969903258232626429990) (lf 3252619) (lf 3252619))) (node (node (lf 2214846487) (lf 1035953265466703883) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182341) (lf 918839882200711232) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025212121) (lf 7453160227091591118868) (lf 123710025212121) (lf 123710025212121)) (node (lf 3424567) (lf 999907981276201030) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3457387) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 19864616998) (lf 1026937269984591896) (lf 19864616998) (lf 19864616998)) (node (lf 7449747535) (lf 954875278302806092) (lf 7449747535) (lf 7449747535)) (node (lf 13355938164705535475754) (lf 855785094336987158) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1695879) (lf 7516389387) (lf 1695879) (lf 1695879)) (node (lf 106114751783085) (lf 954848890426392604) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510599237829) (lf 1117018059967381604) (lf 121510599237829) (lf 121510599237829)) (node (lf 974951) (lf 7305766425083811184672) (lf 974951) (lf 974951))) (node (node (lf 48930482233367) (lf 123154362794056) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691389105) (lf 9150593961442522431532) (lf 106115691389105) (lf 106115691389105)) (node (lf 1810525) (lf 8781397853597086302220) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 8191264189316566958122) (lf 3326221) (lf 3326221))) (node (node (lf 12819095703) (lf 136347495776267) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177349128326) (lf 8043735284817523802176) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9445746397716005191840) (lf 1044923084412551188) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3227973) (lf 1044953873557159998) (lf 3227973) (lf 3227973)))) (node (node (node (lf 204805) (lf 3424633) (lf 204805) (lf 204805)) (node (lf 11068532859376786292748) (lf 1117018059967332376) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040845519) (lf 9150621000632472748108) (lf 16040845519) (lf 16040845519)) (node (lf 15906676909) (lf 1044943975268007958) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715085) (lf 85769423388683) (lf 10805715085) (lf 10805715085)) (node (lf 135802505339063) (lf 819749695013699628) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564253847) (lf 1071953476190060592) (lf 14564253847) (lf 14564253847)) (node (lf 136905775456473) (lf 1044957170078826528) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8043492070650799079562) (lf 981896874993221643) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4765294659) (lf 954863182198407222) (lf 4765294659) (lf 4765294659)) (node (lf 15101305037) (lf 882806691430170636) (lf 15101305037) (lf 15101305037)) (node (lf 3326231) (lf 7305793455477668479024) (lf 3326231) (lf 3326231))) (node (node (lf 87046200935750735069642768) (lf 864785690750451736) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 99739700883462732043010058) (lf 8486529200181396406336) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1876069) (lf 1044931880505704468) (lf 1876069) (lf 1876069)) (node (lf 3391821) (lf 7969903275824812474438) (lf 3391821) (lf 3391821)))) (node (node (node (lf 80999653353768227677749252) (lf 3408255) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 8264961085922410414108) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573325) (lf 1026937270790029396) (lf 123709085573325) (lf 123709085573325)) (node (lf 110620845065368920025317422) (lf 936849887898239002) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161240211) (lf 100064618414134) (lf 14161240211) (lf 14161240211)) (node (lf 12819194011) (lf 918828887084433452) (lf 12819194011) (lf 12819194011)) (node (lf 53332287332425) (lf 8781316788803793485836) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105565) (lf 999900283486847014) (lf 2105565) (lf 2105565))) (node (node (lf 85837127663780156267462668) (lf 1026940568519524363) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 55530236715075) (lf 9150539923744552026166) (lf 55530236715075) (lf 55530236715075)) (node (lf 14967070927) (lf 7969903243938975268876) (lf 14967070927) (lf 14967070927)) (node (lf 3211559) (lf 8781623053369664536624) (lf 3211559) (lf 3211559))) (node (node (lf 2886000675) (lf 1026920777309929496) (lf 2886000675) (lf 2886000675)) (node (lf 100344827939109294114947140) (lf 981901273039798344) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13208400242012121219110) (lf 8191246162823429537812) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3277145) (lf 8191327260602071187536) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 1204357) (lf 1204357)) (node (lf 6912663591) (lf 7114129432) (lf 6912663591) (lf 6912663591)) (node (lf 121509793800333) (lf 125351842578504) (lf 121509793800333) (lf 121509793800333)) (node (lf 9076843046387410583718) (lf 7969741119849947774998) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 647199) (lf 119855827861528) (lf 647199) (lf 647199)) (node (lf 8781505959783715651750) (lf 1116978477548503068) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569875) (lf 1117012562409242714) (lf 14698569875) (lf 14698569875)) (node (lf 679987) (lf 7305703374689027883040) (lf 679987) (lf 679987))) (node (node (lf 1252017190694215698) (lf 1026926277485690944) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 106115691372703) (lf 954857686116761644) (lf 106115691372703) (lf 106115691372703)) (node (lf 12765570287955625001034) (lf 6272613637970259607564) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3514795) (lf 8191327237512327004198) (lf 3514795) (lf 3514795))) (node (node (lf 4228112411) (lf 125353386180708) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276495052932) (lf 1026926274868215872) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 123710025179297) (lf 1044917586854330388) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244351) (lf 972891881070067792) (lf 3244351) (lf 3244351)))) (node (node (node (lf 565253) (lf 3285391) (lf 565253) (lf 565253)) (node (lf 10994736874783114616842) (lf 1008926169741606936) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 6375989319) (lf 8412697194487219961932) (lf 6375989319) (lf 6375989319)) (node (lf 1941613) (lf 972878684648833046) (lf 1941613) (lf 1941613))) (node (node (lf 7600842271574581133446) (lf 819740897712504843) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318457409680) (lf 981870487788011548) (lf 97318457409680) (lf 97318457409680)) (node (lf 990910679573217476) (lf 136347495825514) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2040055) (lf 7674728328156437577760) (lf 2040055) (lf 2040055))) (node (node (lf 5972893717) (lf 125353654517832) (lf 5972893717) (lf 5972893717)) (node (lf 141300197744817) (lf 1035922479812231212) (lf 141300197744817) (lf 141300197744817)) (node (lf 6241869853) (lf 7453250294686092181516) (lf 6241869853) (lf 6241869853)) (node (lf 3260687) (lf 1044957170749915178) (lf 3260687) (lf 3260687))) (node (node (lf 1318945) (lf 819740897712504856) (lf 1318945) (lf 1318945)) (node (lf 48933703852103) (lf 954868681635692608) (lf 48933703852103) (lf 48933703852103)) (node (lf 1859683) (lf 7305658332095684329492) (lf 1859683) (lf 1859683)) (node (lf 3211591) (lf 1044943978355015748) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1188989885655154692) (lf 3539321) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 11879686315) (lf 136347495776280) (lf 11879686315) (lf 11879686315)) (node (lf 53331750412361) (lf 8265123246295321624660) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856929895) (lf 1044953870872805398) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14027071633) (lf 864785690750451723) (lf 14027071633) (lf 14027071633)) (node (lf 105015642742935) (lf 819749697698054188) (lf 105015642742935) (lf 105015642742935)) (node (lf 14161600663) (lf 6124985642184786214924) (lf 14161600663) (lf 14161600663)) (node (lf 141303956185273) (lf 7453250308979743342630) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15944730714125) (lf 112157300195339) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 1035927976699035702) (lf 13356277955) (lf 13356277955)) (node (lf 14832738461) (lf 127555697999884) (lf 14832738461) (lf 14832738461)) (node (lf 3326235) (lf 1044942877501194288) (lf 3326235) (lf 3326235))) (node (node (lf 123708011454623) (lf 981879282806915096) (lf 123708011454623) (lf 123708011454623)) (node (lf 120410416455883) (lf 9150620994035402981440) (lf 120410416455883) (lf 120410416455883)) (node (lf 130307766132963) (lf 936849887495585812) (lf 130307766132963) (lf 130307766132963)) (node (lf 3178833) (lf 8191291226307494019142) (lf 3178833) (lf 3178833)))) (node (node (node (lf 112710479126669) (lf 3539327) (lf 112710479126669) (lf 112710479126669)) (node (lf 3154468903) (lf 7822284264148849655836) (lf 3154468903) (lf 3154468903)) (node (lf 114912791199888) (lf 9150621005030519259220) (lf 114912791199888) (lf 114912791199888)) (node (lf 16040706222) (lf 7674728324857902694426) (lf 16040706222) (lf 16040706222))) (node (node (lf 46731190542357) (lf 1008906378532012043) (lf 46731190542357) (lf 46731190542357)) (node (lf 1392794) (lf 1026915279751938092) (lf 1392794) (lf 1392794)) (node (lf 48933972287513) (lf 7231799293808627335180) (lf 48933972287513) (lf 48933972287513)) (node (lf 7449862207) (lf 1044939578295173158) (lf 7449862207) (lf 7449862207))) (node (node (lf 121506572230805) (lf 119854284357643) (lf 121506572230805) (lf 121506572230805)) (node (lf 55531042054213) (lf 981884781439172662) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690051161) (lf 7969930265536739541004) (lf 53332690051161) (lf 53332690051161)) (node (lf 3424553) (lf 891817192172601406) (lf 3424553) (lf 3424553))) (node (node (lf 11476983971) (lf 105557948629016) (lf 11476983971) (lf 11476983971)) (node (lf 100344827939107644646129676) (lf 116555346772040) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 135805726957799) (lf 1044949472692011028) (lf 135805726957799) (lf 135805726957799)) (node (lf 3440987) (lf 1044957173836922968) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 155653) (lf 3244383) (lf 155653) (lf 155653)) (node (lf 1876131) (lf 1026926274868150296) (lf 1876131) (lf 1876131)) (node (lf 114912724082829) (lf 1035947767908483144) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108608413863) (lf 6125039690877872898070) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112711552966797) (lf 85770966892568) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449600047) (lf 864776897476165660) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 1008926170412744794) (lf 6107603027) (lf 6107603027)) (node (lf 1657386792662171728) (lf 1044949473094664218) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 117108525670547) (lf 100063074762763) (lf 117108525670547) (lf 117108525670547)) (node (lf 1423172670715166748) (lf 7822338316140471222316) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 66526426767385) (lf 6272586616372495335436) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249018081) (lf 1044942876830105638) (lf 17249018081) (lf 17249018081))) (node (node (lf 720662262378037388) (lf 1035951068658057312) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 97926681115941660810297348) (lf 1026920777712959542) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332555800609) (lf 6124994653782087483412) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326251) (lf 972885284000301124) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597575) (lf 3359079) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 1008918473160097816) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854109071898132620) (lf 7517061192) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136355080093924) (lf 7231916392896497319958) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1433745) (lf 125353386082328) (lf 1433745) (lf 1433745)) (node (lf 4362477613) (lf 918820093407363100) (lf 4362477613) (lf 4362477613)) (node (lf 102762974708232082422267924) (lf 9150621011627589025888) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 991349) (lf 891813892027105312) (lf 991349) (lf 991349))) (node (node (lf 12282159251) (lf 1116998268757737483) (lf 12282159251) (lf 12282159251)) (node (lf 35738356260913) (lf 8486484153190006341676) (lf 35738356260913) (lf 35738356260913)) (node (lf 122610245066907) (lf 8781370831999322030092) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260681) (lf 7305703380186586021930) (lf 3260681) (lf 3260681))) (node (node (lf 10805829787) (lf 126452897808486) (lf 10805829787) (lf 10805829787)) (node (lf 12027736546106405347394) (lf 7822338327135587500096) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 123709890896033) (lf 7969687075554907602964) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440961) (lf 127557845844056) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221601413) (lf 3441009) (lf 13221601413) (lf 13221601413)) (node (lf 783720904639398026) (lf 1026943867054456856) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966989007) (lf 8412724216084984234060) (lf 14966989007) (lf 14966989007)) (node (lf 7584194661) (lf 7674728322658879438870) (lf 7584194661) (lf 7584194661))) (node (node (lf 5435957261) (lf 954848888546885643) (lf 5435957261) (lf 5435957261)) (node (lf 1507476) (lf 1008892085552283676) (lf 1507476) (lf 1507476)) (node (lf 14967054547) (lf 792724801734443046) (lf 14967054547) (lf 14967054547)) (node (lf 2039929) (lf 7969885240535582031904) (lf 2039929) (lf 2039929))) (node (node (lf 10404368998033136959498) (lf 7114129419) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 141300197630113) (lf 864791188845625398) (lf 141300197630113) (lf 141300197630113)) (node (lf 6241820701) (lf 7231916387398939181068) (lf 6241820701) (lf 6241820701)) (node (lf 3227925) (lf 936849889374634032) (lf 3227925) (lf 3227925))) (node (node (lf 53328528777241) (lf 981870486713761816) (lf 53328528777241) (lf 53328528777241)) (node (lf 5973286981) (lf 981890279399964736) (lf 5973286981) (lf 5973286981)) (node (lf 7181492323) (lf 8781397857995132813332) (lf 7181492323) (lf 7181492323)) (node (lf 3490121) (lf 8191291225207982391364) (lf 3490121) (lf 3490121)))) (node (node (node (lf 614411) (lf 3416479) (lf 614411) (lf 614411)) (node (lf 130303739125901) (lf 8043555121041219354652) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192781) (lf 9150566961834990714964) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584210991) (lf 7305631313796454940698) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812111379) (lf 981879282806915083) (lf 1812111379) (lf 1812111379)) (node (lf 1107986675685179542) (lf 8043645201829859950636) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1108007568621060294) (lf 7231790286609372577804) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1153058410315055288) (lf 1044931881713664038) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 51129505521677) (lf 116555346771979) (lf 51129505521677) (lf 51129505521677)) (node (lf 14161600707) (lf 8043699250522946633782) (lf 14161600707) (lf 14161600707)) (node (lf 6376087583) (lf 7969876222341210996748) (lf 6376087583) (lf 6376087583)) (node (lf 3490077) (lf 1044943977012838448) (lf 3490077) (lf 3490077))) (node (node (lf 864779649745649808) (lf 1116987273641295896) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 981896882577490058) (lf 981896874993221704) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 130307766132933) (lf 7453367392674450538516) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375445) (lf 1071984267951456326) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286731) (lf 3375457) (lf 286731) (lf 286731)) (node (lf 1876101) (lf 1116998268757737496) (lf 1876101) (lf 1876101)) (node (lf 121509793849485) (lf 1026943867054456904) (lf 121509793849485) (lf 121509793849485)) (node (lf 135805726941383) (lf 7305631311597431685142) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7527046286980976582794) (lf 100059182202891) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040468655) (lf 954848888547246108) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 1026940568922259546) (lf 14698586323) (lf 14698586323)) (node (lf 974965) (lf 7231871362397781671968) (lf 974965) (lf 974965))) (node (node (lf 14295474325) (lf 105562444988480) (lf 14295474325) (lf 14295474325)) (node (lf 4228309039) (lf 8486421102795223040044) (lf 4228309039) (lf 4228309039)) (node (lf 16711885013) (lf 7231817308207136849932) (lf 16711885013) (lf 16711885013)) (node (lf 3195139) (lf 8191246172719034187814) (lf 3195139) (lf 3195139))) (node (node (lf 990879889489035404) (lf 123152819290123) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125908377247941) (lf 100063075188790) (lf 125908377247941) (lf 125908377247941)) (node (lf 12986944728738600452128) (lf 7010438369321756573716) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3457325) (lf 909835988728627270) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3359083) (lf 1335443) (lf 1335443)) (node (lf 1035927981531652230) (lf 1117004865827602456) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465227) (lf 8265096220299510841420) (lf 5436465227) (lf 5436465227)) (node (lf 16644907236) (lf 7969786155846221561878) (lf 16644907236) (lf 16644907236))) (node (node (lf 1695883) (lf 7113736203) (lf 1695883) (lf 1695883)) (node (lf 7583834161) (lf 8412670146501176623132) (lf 7583834161) (lf 7583834161)) (node (lf 119311307530437) (lf 1035953265735155812) (lf 119311307530437) (lf 119311307530437)) (node (lf 991351) (lf 999900283084193824) (lf 991351) (lf 991351))) (node (node (lf 1677910037) (lf 116557292929096) (lf 1677910037) (lf 1677910037)) (node (lf 1441187619047702560) (lf 8412724198492798189612) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 999920078253867162) (lf 7453232280287582666764) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244301) (lf 7969876238833885413418) (lf 3244301) (lf 3244301))) (node (node (lf 10671579287) (lf 9060614250) (lf 10671579287) (lf 10671579287)) (node (lf 13893165251) (lf 918839884214009920) (lf 13893165251) (lf 13893165251)) (node (lf 141302345375905) (lf 7231844334202947633172) (lf 141302345375905) (lf 141302345375905)) (node (lf 3547567) (lf 7969876249829001691198) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (node (lf 33538124898317) (lf 1117015860944044056) (lf 33538124898317) (lf 33538124898317)) (node (lf 16040714443) (lf 9150593979034708475980) (lf 16040714443) (lf 16040714443)) (node (lf 7315693613) (lf 7674737329858134196246) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288604689) (lf 1026906483658555403) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578646) (lf 9150620974244193681436) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16577716441) (lf 855780694075883568) (lf 16577716441) (lf 16577716441)) (node (lf 206716307144792) (lf 1044949473497317408) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 14698127515) (lf 136348502523976) (lf 14698127515) (lf 14698127515)) (node (lf 1153027620231053472) (lf 864791191529979958) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 14832853197) (lf 8191147079233580695564) (lf 14832853197) (lf 14832853197)) (node (lf 3227927) (lf 7305766433879904206896) (lf 3227927) (lf 3227927))) (node (node (lf 53328528744465) (lf 85769020735512) (lf 53328528744465) (lf 53328528744465)) (node (lf 58829174317131) (lf 1008911876761583680) (lf 58829174317131) (lf 58829174317131)) (node (lf 15504007363) (lf 7453277320681902964756) (lf 15504007363) (lf 15504007363)) (node (lf 3260747) (lf 1044957172494745668) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1663115) (lf 3539325) (lf 1663115) (lf 1663115)) (node (lf 15906218125) (lf 819740898920677404) (lf 15906218125) (lf 15906218125)) (node (lf 101553310987325458780586000) (lf 1008922872280514644) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449960495) (lf 828759098794573850) (lf 7449960495) (lf 7449960495))) (node (node (lf 14161191059) (lf 94565113888779) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184567) (lf 864785693569187884) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108007568620961942) (lf 7969660049559096819724) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 761917) (lf 909828290939273254) (lf 761917) (lf 761917))) (node (node (lf 85837127537679366701088780) (lf 1117009263874179083) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8338874188302428700867) (lf 8265096208204882935862) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025195679) (lf 7969885229540465754124) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244321) (lf 1044949474571059248) (lf 3244321) (lf 3244321))) (node (node (lf 1008911880453079184) (lf 954863182198259736) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535388921869) (lf 112157300195400) (lf 44535388921869) (lf 44535388921869)) (node (lf 1062977070778040516) (lf 1044942875622146068) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3490133) (lf 1044953874362466378) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 9518817198302440800260) (lf 3514795) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 3691307043) (lf 123151745351704) (lf 3691307043) (lf 3691307043)) (node (lf 114912724033677) (lf 1117015860944044104) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076870068535266394310) (lf 7231871356900223533078) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 647185) (lf 112155286503435) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 1035913683047874588) (lf 12819226791) (lf 12819226791)) (node (lf 1728707) (lf 1035947768579670106) (lf 1728707) (lf 1728707)) (node (lf 974931) (lf 7305676353091263610912) (lf 974931) (lf 974931))) (node (node (lf 30238247673875) (lf 1008911878707740736) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953575599) (lf 8043735273822407524396) (lf 12953575599) (lf 12953575599)) (node (lf 1794139) (lf 8191048000041778364428) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 1044946175365038118) (lf 3318163) (lf 3318163))) (node (node (lf 4228128799) (lf 125353386131556) (lf 4228128799) (lf 4228128799)) (node (lf 1026937276964839618) (lf 954868679756546112) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 123710025212113) (lf 7674521155976508391444) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244349) (lf 127556637884486) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1089541) (lf 3506539) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 116555346771992) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 954875278705459276) (lf 5302214727) (lf 5302214727)) (node (lf 13355938164705535279146) (lf 882806692101259286) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1433759) (lf 136348502523928) (lf 1433759) (lf 1433759)) (node (lf 106114751766673) (lf 9150539909450900865052) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510599237781) (lf 1117018059967430756) (lf 121510599237781) (lf 121510599237781)) (node (lf 974903) (lf 7969849211738563002400) (lf 974903) (lf 974903))) (node (node (lf 5972893719) (lf 123151745351691) (lf 5972893719) (lf 5972893719)) (node (lf 106115691389089) (lf 1026915280154820652) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510321755) (lf 828755799320117260) (lf 6510321755) (lf 6510321755)) (node (lf 3162383) (lf 8781559999676346351658) (lf 3162383) (lf 3162383))) (node (node (lf 14966579351) (lf 136348502524016) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453701) (lf 8265096213702441074752) (lf 44535120453701) (lf 44535120453701)) (node (lf 9445746397716005126304) (lf 6494001592850987663380) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3260741) (lf 7674737355146901635140) (lf 3260741) (lf 3260741)))) (node (node (node (lf 598021) (lf 3449251) (lf 598021) (lf 598021)) (node (lf 90673421238059478307651596) (lf 126450951569432) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8781650092566125297862) (lf 112157703094348) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906480301) (lf 7969903249436533407766) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456909) (lf 1116978478555529244) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 7527091331768779194412) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577667223) (lf 5534689831825006821388) (lf 16577667223) (lf 16577667223)) (node (lf 136905775456441) (lf 1071984265401319456) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1286173) (lf 1008918473160097803) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 981884780365283382) (lf 5033730115) (lf 5033730115)) (node (lf 15101304989) (lf 891813890684928012) (lf 15101304989) (lf 15101304989)) (node (lf 3195163) (lf 7674728336952530599984) (lf 3195163) (lf 3195163))) (node (node (lf 87046201075363972919787536) (lf 94562832187416) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 99740291179273090748661770) (lf 1026926275271098432) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13134604257418382426180) (lf 8781442893991406600212) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3440973) (lf 8191264204709729747014) (lf 3440973) (lf 3440973)))) (node (node (node (lf 81000833945388945089052676) (lf 3441023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 819740901202378780) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 9150611997831264501844) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040902862) (lf 127555698114586) (lf 16040902862) (lf 16040902862))) (node (node (lf 945840594210685075) (lf 100060390408203) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1556650) (lf 954857684640268332) (lf 1556650) (lf 1556650)) (node (lf 66526963769429) (lf 6124994649384040972300) (lf 66526963769429) (lf 66526963769429)) (node (lf 1941725) (lf 127555698212902) (lf 1941725) (lf 1941725))) (node (node (lf 88521223397525) (lf 1035947767908483083) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042021443) (lf 8265123229802647207990) (lf 55531042021443) (lf 55531042021443)) (node (lf 14967070879) (lf 8191264172823892541452) (lf 14967070879) (lf 14967070879)) (node (lf 3227943) (lf 1044957171152568368) (lf 3227943) (lf 3227943))) (node (node (lf 1368227) (lf 100062672109592) (lf 1368227) (lf 1368227)) (node (lf 100344237589254090412032012) (lf 1008922871206674504) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131407277777123) (lf 1044943975133790228) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342681) (lf 1044953874765119568) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 1335429) (lf 1335429)) (node (lf 56628003266595) (lf 7516782616) (lf 56628003266595) (lf 56628003266595)) (node (lf 130305886822541) (lf 1117018059967332424) (lf 130305886822541) (lf 130305886822541)) (node (lf 9076870068535266164902) (lf 1044926383081701398) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961593105864873607178) (lf 119852807421963) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 1450033) (lf 7822338307344378200092) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 1117012562409291866) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 7969786161343779700768) (lf 2023651) (lf 2023651))) (node (node (lf 1252030384833749010) (lf 1035933474257109003) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 12819292335) (lf 954857686519414828) (lf 12819292335) (lf 12819292335)) (node (lf 12765570287955625000986) (lf 828750301761896460) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3383707) (lf 1044953871946547238) (lf 3383707) (lf 3383707))) (node (node (lf 6375596059) (lf 125351842578443) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172895966150788) (lf 1035933474257174592) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 141302345490641) (lf 8781325800401094754324) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309887) (lf 999913478834339920) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1409392645) (lf 3309935) (lf 1409392645) (lf 1409392645)) (node (lf 10994736874783047434250) (lf 1026940568519524376) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449731143) (lf 8486484170782192386124) (lf 7449731143) (lf 7449731143)) (node (lf 7584194667) (lf 127555698081814) (lf 7584194667) (lf 7584194667))) (node (node (lf 1187857) (lf 864776894657298443) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 981870488190664732) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 990910679573217428) (lf 792710508083281932) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16712130743) (lf 7969876233336327274528) (lf 16712130743) (lf 16712130743))) (node (node (lf 5972959257) (lf 126452897726536) (lf 5972959257) (lf 5972959257)) (node (lf 141300197744801) (lf 9150620983040286703660) (lf 141300197744801) (lf 141300197744801)) (node (lf 6510321749) (lf 7674611223571009454092) (lf 6510321749) (lf 6510321749)) (node (lf 3293455) (lf 855785096081817648) (lf 3293455) (lf 3293455))) (node (node (lf 35736342749213) (lf 864776894657298456) (lf 35736342749213) (lf 35736342749213)) (node (lf 5436416071) (lf 9150539929242110165056) (lf 5436416071) (lf 5436416071)) (node (lf 6913040483) (lf 7453232284685629177876) (lf 6913040483) (lf 6913040483)) (node (lf 3227975) (lf 7674755369545411149892) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 136347495825432) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843434569) (lf 8412697198885266473044) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211051) (lf 8781623039076013375510) (lf 7584211051) (lf 7584211051))) (node (node (lf 14027202705) (lf 864785695783780396) (lf 14027202705) (lf 14027202705)) (node (lf 135802505322647) (lf 9150404810258172526636) (lf 135802505322647) (lf 135802505322647)) (node (lf 16577716423) (lf 6272559594774731063308) (lf 16577716423) (lf 16577716423)) (node (lf 141303956054201) (lf 7969759143044550311974) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 18143888187405) (lf 112159246647372) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 100062672257078) (lf 13624713411) (lf 13624713411)) (node (lf 1826911) (lf 7453340366678639755276) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 7453376415266868084784) (lf 3375389) (lf 3375389))) (node (node (lf 106113677893777) (lf 1008900880973791256) (lf 106113677893777) (lf 106113677893777)) (node (lf 120410282221763) (lf 105560633327680) (lf 120410282221763) (lf 120410282221763)) (node (lf 128108474425541) (lf 972878684514615316) (lf 128108474425541) (lf 128108474425541)) (node (lf 3211601) (lf 1044949476047454278) (lf 3211601) (lf 3211601)))) (node (node (node (lf 112711552868493) (lf 9059893259) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243499) (lf 8043645193033766928412) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322190992) (lf 116555749605460) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 131407076245678) (lf 1044942876024799258) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10182728842672787832836) (lf 1035927976698888203) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12752076954) (lf 1035922479140896812) (lf 12752076954) (lf 12752076954)) (node (lf 66526426865689) (lf 7305586270103599759372) (lf 66526426865689) (lf 66526426865689)) (node (lf 210014640652382) (lf 7305793449980110340134) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 88521223348365) (lf 119856096477274) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042086981) (lf 981884781841825846) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690051105) (lf 1044949472155140108) (lf 53332690051105) (lf 53332690051105)) (node (lf 3457321) (lf 127556101013566) (lf 3457321) (lf 3457321))) (node (node (lf 15235080355) (lf 918839882200645656) (lf 15235080355) (lf 15235080355)) (node (lf 100344827939109294114897932) (lf 116555749425224) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407277777095) (lf 1044953870738587668) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473755) (lf 1071984269159415896) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 286725) (lf 286725)) (node (lf 1417349) (lf 1035933474257109016) (lf 1417349) (lf 1417349)) (node (lf 121509793849541) (lf 119853881704520) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407143526599) (lf 6493974572352735019030) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 6346382602072256233604) (lf 85763786211339) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 864776897878818844) (lf 11879702699) (lf 11879702699)) (node (lf 5704933395) (lf 1008926170815397978) (lf 5704933395) (lf 5704933395)) (node (lf 1657386792662171696) (lf 1044953871141240858) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14295408787) (lf 1116992771199516683) (lf 14295408787) (lf 14295408787)) (node (lf 1564735) (lf 8043699245025388494892) (lf 1564735) (lf 1564735)) (node (lf 12691792317210304249880) (lf 6493947545257412608012) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17249018049) (lf 7453376409769309945894) (lf 17249018049) (lf 17249018049))) (node (node (lf 990879889489084564) (lf 1035951066443415563) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111747289283) (lf 1026920778115612726) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332287299617) (lf 6272568606372032331796) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375405) (lf 999906881764573252) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204363) (lf 3408231) (lf 1204363) (lf 1204363)) (node (lf 819750800901554310) (lf 1026932871938015256) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8707854107422429315212) (lf 136347495776328) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638249700) (lf 7305703369191469744150) (lf 15638249700) (lf 15638249700))) (node (node (lf 1695889) (lf 126452897726488) (lf 1695889) (lf 1695889)) (node (lf 3288702993) (lf 9150503880653881835548) (lf 3288702993) (lf 3288702993)) (node (lf 102762974726246480931749908) (lf 123152819372128) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958565) (lf 909828290536620064) (lf 958565) (lf 958565))) (node (node (lf 12282224791) (lf 112159246352456) (lf 12282224791) (lf 12282224791)) (node (lf 35738356260897) (lf 981879283881033772) (lf 35738356260897) (lf 35738356260897)) (node (lf 122610245001371) (lf 6272640659568023879692) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326217) (lf 7969786166841337839658) (lf 3326217) (lf 3326217))) (node (node (lf 10805829783) (lf 126451354222603) (lf 10805829783) (lf 10805829783)) (node (lf 1468229558448218178) (lf 8043699256020504772672) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 141302345441489) (lf 6125039689778361270292) (lf 141302345441489) (lf 141302345441489)) (node (lf 3473729) (lf 130857454469230) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1220741) (lf 3457393) (lf 1220741) (lf 1220741)) (node (lf 1417261) (lf 1035951066443415576) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 8486511192379956658252) (lf 16040730831) (lf 16040730831)) (node (lf 7584194637) (lf 7969876227838769135638) (lf 7584194637) (lf 7584194637))) (node (node (lf 270353) (lf 981870486713761803) (lf 270353) (lf 270353)) (node (lf 1499191) (lf 1008892085954936860) (lf 1499191) (lf 1499191)) (node (lf 14564352199) (lf 101166210785318) (lf 14564352199) (lf 14564352199)) (node (lf 1693419988264583256) (lf 8191246169420499304480) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10671595675) (lf 9329000520) (lf 10671595675) (lf 10671595675)) (node (lf 869299194036617376) (lf 8043645207327418089526) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6241755165) (lf 7305703363693911605260) (lf 6241755165) (lf 6241755165)) (node (lf 3277077) (lf 972878686393663536) (lf 3277077) (lf 3277077))) (node (node (lf 35736342732817) (lf 1008892084880637976) (lf 35736342732817) (lf 35736342732817)) (node (lf 5973352521) (lf 9150566950839874437184) (lf 5973352521) (lf 5973352521)) (node (lf 15504023779) (lf 6494019607249497178132) (lf 15504023779) (lf 15504023779)) (node (lf 3162443) (lf 1044949475913236548) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1155211) (lf 3441021) (lf 1155211) (lf 1155211)) (node (lf 11879686285) (lf 8264916049926136627228) (lf 11879686285) (lf 11879686285)) (node (lf 62127843418129) (lf 8412724220483030745172) (lf 62127843418129) (lf 62127843418129)) (node (lf 7449960551) (lf 828753601236353050) (lf 7449960551) (lf 7449960551))) (node (node (lf 1812127763) (lf 1008900880973791243) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974220062870) (lf 8265006130714777223212) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 999917878626533526) (lf 7305577262904345001996) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1121531562716496056) (lf 855785095410728998) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 33537050976269) (lf 116557561544788) (lf 33537050976269) (lf 33537050976269)) (node (lf 15235342531) (lf 8265060179407863906358) (lf 15235342531) (lf 15235342531)) (node (lf 12913153249393756454942) (lf 1044942875085275148) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522845) (lf 7969903263730184568880) (lf 3522845) (lf 3522845))) (node (node (lf 1008894837821505680) (lf 864791188308672536) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 981897982089117834) (lf 1008918473160097864) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906709733) (lf 7674728321559367811092) (lf 15906709733) (lf 15906709733)) (node (lf 3391829) (lf 7969930299621600002122) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548875) (lf 3408225) (lf 548875) (lf 548875)) (node (lf 125355869618308) (lf 112155286896664) (lf 125355869618308) (lf 125355869618308)) (node (lf 130305886871693) (lf 1035951066443415624) (lf 130305886871693) (lf 130305886871693)) (node (lf 135805726941351) (lf 7969714098252183502870) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7527046286980775231620) (lf 105562176487448) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 981870486714122268) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 1026940569324912730) (lf 14295916739) (lf 14295916739)) (node (lf 958563) (lf 7305658338692754096160) (lf 958563) (lf 958563))) (node (node (lf 14295408773) (lf 918839882200645643) (lf 14295408773) (lf 14295408773)) (node (lf 4228309023) (lf 918828889097732140) (lf 4228309023) (lf 4228309023)) (node (lf 16711950553) (lf 7305604284502109274124) (lf 16711950553) (lf 16711950553)) (node (lf 3219847) (lf 1044943976341749798) (lf 3219847) (lf 3219847))) (node (node (lf 1302559) (lf 1117015861950873696) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 1116992771199942710) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738332016672) (lf 7231799298206673846292) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3506477) (lf 936857586492899398) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597587) (lf 3391851) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 981901273039798296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465223) (lf 8412670172889455689804) (lf 5436465223) (lf 5436465223)) (node (lf 61030076604459) (lf 1044931880639922198) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302663) (lf 9329000472) (lf 1302663) (lf 1302663)) (node (lf 7583703057) (lf 8486457122796149047324) (lf 7583703057) (lf 7583703057)) (node (lf 119311307530389) (lf 9150621013826612281444) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147495) (lf 127555698163744) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945346069) (lf 116553870278667) (lf 48929945346069) (lf 48929945346069)) (node (lf 1441187619047604256) (lf 1008900881645305900) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 999920078253801626) (lf 8191102043237306908684) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260685) (lf 1044942877098541098) (lf 3260685) (lf 3260685))) (node (node (lf 12819095707) (lf 7517061131) (lf 12819095707) (lf 12819095707)) (node (lf 15503777987) (lf 918839884616663104) (lf 15503777987) (lf 15503777987)) (node (lf 9445746397716005191888) (lf 7305631310497920057364) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3178821) (lf 8191237178713918963774) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1368199) (lf 3375481) (lf 1368199) (lf 1368199)) (node (lf 11068316686594672508940) (lf 125351439925272) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14966972615) (lf 1026932872340865100) (lf 14966972615) (lf 14966972615)) (node (lf 7315497005) (lf 7969885235038023893014) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436088337) (lf 1035913683047514123) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091751) (lf 85769424027676) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967054487) (lf 936845487368699952) (lf 14967054487) (lf 14967054487)) (node (lf 141303956300009) (lf 8191327234213792120864) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10671579283) (lf 136348770959432) (lf 10671579283) (lf 10671579283)) (node (lf 1153027619828400288) (lf 9150449851752004452406) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 14832853149) (lf 1044931879968833548) (lf 14832853149) (lf 14832853149)) (node (lf 3277079) (lf 7969849220534656024624) (lf 3277079) (lf 3277079))) (node (node (lf 53330676293657) (lf 85769423388696) (lf 53330676293657) (lf 53330676293657)) (node (lf 58829040083011) (lf 1008911877164236864) (lf 58829040083011) (lf 58829040083011)) (node (lf 15504007331) (lf 7674638249566820237332) (lf 15504007331) (lf 15504007331)) (node (lf 3342667) (lf 1071984267817238596) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907596) (lf 7822239228152575868956) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553901283135817486237712) (lf 9150593983432754987092) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7449927759) (lf 7305703371390492999706) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403111059) (lf 94567329038380) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 864785693971841068) (lf 16711688377) (lf 16711688377)) (node (lf 1108007568218308758) (lf 8191020978444014092300) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1711431637323710524) (lf 936849888703545382) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 85837127663781805736280084) (lf 1008926169741606923) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1613893) (lf 8412670160794827784246) (lf 1613893) (lf 1613893)) (node (lf 15101321423) (lf 1044943974596919308) (lf 15101321423) (lf 15101321423)) (node (lf 3277089) (lf 8191327243009885143088) (lf 3277089) (lf 3277089))) (node (node (lf 1008911880453062800) (lf 981884780365135896) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 42336231399437) (lf 112157702848584) (lf 42336231399437) (lf 42336231399437)) (node (lf 1892455) (lf 7674737328758622568468) (lf 1892455) (lf 1892455)) (node (lf 3178841) (lf 1044957172897398858) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 1106053) (lf 1106053)) (node (lf 3691372583) (lf 125351037042712) (lf 3691372583) (lf 3691372583)) (node (lf 121510062301325) (lf 1035953265466703944) (lf 121510062301325) (lf 121510062301325)) (node (lf 9076870068535266394278) (lf 7305658333195195957270) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 253963) (lf 116557292929048) (lf 253963) (lf 253963)) (node (lf 16040452263) (lf 85769021095964) (lf 16040452263) (lf 16040452263)) (node (lf 1728659) (lf 9150621008329054142554) (lf 1728659) (lf 1728659)) (node (lf 811091) (lf 828759099197227040) (lf 811091) (lf 811091))) (node (node (lf 30238650343447) (lf 1008911876090232843) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953575583) (lf 8265096202707324796972) (lf 12953575583) (lf 12953575583)) (node (lf 52233044189259) (lf 1044919785340747788) (lf 52233044189259) (lf 52233044189259)) (node (lf 3350935) (lf 7969930279830390702118) (lf 3350935) (lf 3350935))) (node (node (lf 6375612447) (lf 125351439925259) (lf 6375612447) (lf 6375612447)) (node (lf 954875284410613892) (lf 981890277923422272) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123710025179345) (lf 7969669061156398088212) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277117) (lf 936859785516154954) (lf 3277117) (lf 3277117)))) (node (node (node (lf 106501) (lf 3539307) (lf 106501) (lf 106501)) (node (lf 10994466657705893576714) (lf 116555749425176) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989323) (lf 9150539935839179931724) (lf 6375989323) (lf 6375989323)) (node (lf 13355929156955920744490) (lf 891813891356016662) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1695903) (lf 136347495104523) (lf 1695903) (lf 1695903)) (node (lf 864788446912544912) (lf 8265123215508996046876) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311307415701) (lf 1117019159479009382) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798647) (lf 1044939577892519968) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214797333) (lf 125353386082376) (lf 2214797333) (lf 2214797333)) (node (lf 141300197744825) (lf 1026915280557473836) (lf 141300197744825) (lf 141300197744825)) (node (lf 6241869909) (lf 7231889365801174908940) (lf 6241869909) (lf 6241869909)) (node (lf 3211535) (lf 7969930282029413957674) (lf 3211535) (lf 3211535))) (node (node (lf 14966841503) (lf 136347495825419) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964805) (lf 8412670166292385923136) (lf 48933166964805) (lf 48933166964805)) (node (lf 9445746397715736690848) (lf 828753600833699860) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3342661) (lf 7969885260326791331908) (lf 3342661) (lf 3342661)))) (node (node (node (lf 598033) (lf 3473785) (lf 598033) (lf 598033)) (node (lf 11068532865973856059404) (lf 1117019159478976536) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1712209) (lf 1117004865827848268) (lf 1712209) (lf 1712209)) (node (lf 130307430383788) (lf 7969930271034297679894) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 14026940557) (lf 1116978477548142603) (lf 14026940557) (lf 14026940557)) (node (lf 135802102669479) (lf 8043600165833586163756) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967005383) (lf 5682263784414951669772) (lf 14967005383) (lf 14967005383)) (node (lf 136905775325369) (lf 828755801064947750) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 18143888236565) (lf 1026932874287022156) (lf 18143888236565) (lf 18143888236565)) (node (lf 6644342851) (lf 1008906378532159542) (lf 6644342851) (lf 6644342851)) (node (lf 14832804045) (lf 909828289194442764) (lf 14832804045) (lf 14832804045)) (node (lf 3244315) (lf 7969876242132420296752) (lf 3244315) (lf 3244315))) (node (node (lf 106113677910173) (lf 918828887084204056) (lf 106113677910173) (lf 106113677910173)) (node (lf 99740291233317385788735498) (lf 1026926275673751616) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1603345246266892386) (lf 855785094202769428) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3457357) (lf 8781560015069509140550) (lf 3457357) (lf 3457357)))) (node (node (node (lf 81000834017446539126980612) (lf 3473791) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 864776895194464284) (lf 4228259887) (lf 4228259887)) (node (lf 123159329751244) (lf 1035944469642133588) (lf 123159329751244) (lf 123159329751244)) (node (lf 16040902830) (lf 7305793443383040573466) (lf 16040902830) (lf 16040902830))) (node (node (lf 1220629) (lf 100064886849590) (lf 1220629) (lf 1220629)) (node (lf 1556634) (lf 981879282807144492) (lf 1556634) (lf 1556634)) (node (lf 53332287332377) (lf 6272568601973985820684) (lf 53332287332377) (lf 53332287332377)) (node (lf 17181802716) (lf 1071957877524906022) (lf 17181802716) (lf 17181802716))) (node (node (lf 88521223397517) (lf 119853881704459) (lf 88521223397517) (lf 88521223397517)) (node (lf 46734412161093) (lf 8412697182392592056374) (lf 46734412161093) (lf 46734412161093)) (node (lf 1008928926708908190) (lf 1044946173620207628) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260711) (lf 1071984266475061296) (lf 3260711) (lf 3260711))) (node (node (lf 1400995) (lf 100063074762776) (lf 1400995) (lf 1400995)) (node (lf 100344827885064449117683724) (lf 1026937269984591944) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108608643271) (lf 7674755343157132083220) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359067) (lf 1044957173300052048) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 1597573) (lf 1597573)) (node (lf 10847144912193109418018) (lf 136347495497752) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8707854109071898132676) (lf 126450951569480) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9076870067985174806694) (lf 6494019608349008805910) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187979) (lf 119856096296984) (lf 1187979) (lf 1187979)) (node (lf 3288719405) (lf 8043699236229295472668) (lf 3288719405) (lf 3288719405)) (node (lf 48933972254741) (lf 1026943867457142880) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 1044931881311010848) (lf 2023635) (lf 2023635))) (node (node (lf 1252030385236410391) (lf 105560230330379) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12819292319) (lf 9150539918246993887276) (lf 12819292319) (lf 12819292319)) (node (lf 12765570287955624935450) (lf 7305631306099873546252) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3178761) (lf 8781623047872106397734) (lf 3178761) (lf 3178761))) (node (node (lf 4228112407) (lf 125353654616164) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276964839556) (lf 105560230395968) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 123710025113761) (lf 828747003763834900) (lf 123710025113761) (lf 123710025113761)) (node (lf 3350935) (lf 127557308973136) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3342703) (lf 4630618117) (lf 4630618117)) (node (lf 11745468587) (lf 119853881704472) (lf 11745468587) (lf 11745468587)) (node (lf 7449862223) (lf 981896876067078220) (lf 7449862223) (lf 7449862223)) (node (lf 7315742821) (lf 7969849206241004863510) (lf 7315742821) (lf 7315742821))) (node (node (lf 139277) (lf 85770967253020) (lf 139277) (lf 139277)) (node (lf 105564995960976) (lf 9150566931048665137180) (lf 105564995960976) (lf 105564995960976)) (node (lf 972894631594852500) (lf 1071941381562155034) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023655) (lf 8191237162221244547104) (lf 2023655) (lf 2023655))) (node (node (lf 1269787) (lf 126450682888203) (lf 1269787) (lf 1269787)) (node (lf 106115288670369) (lf 94565517049900) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510321741) (lf 7969759128750899150860) (lf 6510321741) (lf 6510321741)) (node (lf 3326223) (lf 882806693846089776) (lf 3326223) (lf 3326223))) (node (node (lf 35736342749209) (lf 85766739034136) (lf 35736342749209) (lf 35736342749209)) (node (lf 5973286983) (lf 8265123235300205346880) (lf 5973286983) (lf 5973286983)) (node (lf 7181475939) (lf 7674593213570546450452) (lf 7181475939) (lf 7181475939)) (node (lf 3260743) (lf 7969903274725300846660) (lf 3260743) (lf 3260743)))) (node (node (node (lf 106507) (lf 3219847) (lf 106507) (lf 106507)) (node (lf 130304007577771) (lf 7084324429206577840156) (lf 130304007577771) (lf 130304007577771)) (node (lf 62128917192783) (lf 8486484175180238897236) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856929871) (lf 1044957169407737878) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 936845490254913676) (lf 94567060275244) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 855785096552431766) (lf 864785691287486508) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14966907031) (lf 6493920523659648335884) (lf 14966907031) (lf 14966907031)) (node (lf 136904835801273) (lf 828759099599880230) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 33537319477269) (lf 112157702848523) (lf 33537319477269) (lf 33537319477269)) (node (lf 14161584323) (lf 100063074910262) (lf 14161584323) (lf 14161584323)) (node (lf 6510338139) (lf 7305793435686459179020) (lf 6510338139) (lf 6510338139)) (node (lf 3391773) (lf 7674737344151785357360) (lf 3391773) (lf 3391773))) (node (node (lf 123705863938193) (lf 1026915279751708696) (lf 123705863938193) (lf 123705863938193)) (node (lf 8043708269824413548682) (lf 1116998268758081600) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15638241507) (lf 7969849205141493235732) (lf 15638241507) (lf 15638241507)) (node (lf 3244369) (lf 8191327255104513048646) (lf 3244369) (lf 3244369)))) (node (node (node (lf 95118293049477) (lf 100064618266635) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468971) (lf 8265006121918684200988) (lf 7449468971) (lf 7449468971)) (node (lf 123159329751184) (lf 1117009263874359380) (lf 123159329751184) (lf 123159329751184)) (node (lf 131407076245678) (lf 7969885237237047148570) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 83418980732527781374738436) (lf 100062672109579) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362575917) (lf 94565114118188) (lf 4362575917) (lf 4362575917)) (node (lf 66526963769417) (lf 7453160222693544607756) (lf 66526963769417) (lf 66526963769417)) (node (lf 210014640652350) (lf 7674728331454972461094) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 121506840682645) (lf 1117012563415990362) (lf 121506840682645) (lf 121506840682645)) (node (lf 55531042021381) (lf 9150566945342316298294) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332690018385) (lf 1044953870201716748) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195179) (lf 891820490707484740) (lf 3195179) (lf 3195179))) (node (node (lf 15235113123) (lf 954868679756480536) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082885) (lf 1117009263874179144) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407277777063) (lf 8781623037976501747732) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490139) (lf 1071984269562069086) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 548869) (lf 548869)) (node (lf 1876141) (lf 105560230330392) (lf 1876141) (lf 1876141)) (node (lf 130305886871749) (lf 119854284357704) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407143526567) (lf 828750302432985110) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7526974222789667537028) (lf 94560952975371) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 9150449837458353291292) (lf 11879702695) (lf 11879702695)) (node (lf 6107586627) (lf 9150593986731289870426) (lf 6107586627) (lf 6107586627)) (node (lf 13577312605488510795824) (lf 6494001599448057430048) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10537312389) (lf 105562176553024) (lf 10537312389) (lf 10537312389)) (node (lf 35738356211743) (lf 8265060173910305767468) (lf 35738356211743) (lf 35738356211743)) (node (lf 12691900407449987383320) (lf 828747003226963980) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 17248821441) (lf 7674737338654227218470) (lf 17248821441) (lf 17248821441))) (node (node (lf 990879889489084556) (lf 123152416636939) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907840311491) (lf 9150611981338590085174) (lf 125907840311491) (lf 125907840311491)) (node (lf 12986944728738600517712) (lf 6493929535256949604372) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391789) (lf 127556503666756) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335435) (lf 3424615) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 112157300195352) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898083468) (lf 136347495825480) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136355080093924) (lf 7453277321781414592534) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1302667) (lf 126450682494987) (lf 1302667) (lf 1302667)) (node (lf 7583703085) (lf 8043735265026314502172) (lf 7583703085) (lf 7583703085)) (node (lf 102762974726248130400518164) (lf 1117015860944126048) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958549) (lf 936849888300892192) (lf 958549) (lf 958549))) (node (node (lf 819742003734659206) (lf 112155286896651) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356162593) (lf 981879284283686956) (lf 35738356162593) (lf 35738356162593)) (node (lf 120410684874907) (lf 828753600296828940) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178765) (lf 891813892698193962) (lf 3178765) (lf 3178765))) (node (node (lf 12819112095) (lf 1117019159478976523) (lf 12819112095) (lf 12819112095)) (node (lf 1468229558850879559) (lf 8265060184905422045248) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 123709622460577) (lf 6493974571253223391252) (lf 123709622460577) (lf 123709622460577)) (node (lf 3506497) (lf 7305793463174249873470) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 33538393350187) (lf 123152416636952) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893198023) (lf 1008918473831350348) (lf 13893198023) (lf 13893198023)) (node (lf 7584194605) (lf 8191237156723686408214) (lf 7584194605) (lf 7584194605))) (node (node (lf 401425) (lf 1008892087498440732) (lf 401425) (lf 401425)) (node (lf 34638307581975) (lf 9150593952646429409308) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564352151) (lf 1071947978631921702) (lf 14564352151) (lf 14564352151)) (node (lf 206716307161204) (lf 1044943975939096608) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10537361555) (lf 9060614216) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231119024) (lf 8412580088802280210486) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101305051) (lf 7453277316283856453644) (lf 15101305051) (lf 15101305051)) (node (lf 3162391) (lf 127555698294832) (lf 3162391) (lf 3162391))) (node (node (lf 53330676293661) (lf 1026906483658555416) (lf 53330676293661) (lf 53330676293661)) (node (lf 12101460473106039095364) (lf 8412724209487914467392) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15369789635) (lf 7969759133148945661972) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 8191327254005001420868) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1269899) (lf 3473789) (lf 1269899) (lf 1269899)) (node (lf 15906250925) (lf 774704904928591900) (lf 15906250925) (lf 15906250925)) (node (lf 62128917192777) (lf 8486511196778003169364) (lf 62128917192777) (lf 62128917192777)) (node (lf 61030076833839) (lf 7305658335394219212826) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10134659219) (lf 1026915279751708683) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 8412580083304722071596) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568621060246) (lf 7453151215494289850380) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 893021) (lf 882806693175001126) (lf 893021) (lf 893021))) (node (node (lf 51129237020685) (lf 116557293158484) (lf 51129237020685) (lf 51129237020685)) (node (lf 14161633475) (lf 918834387058524214) (lf 14161633475) (lf 14161633475)) (node (lf 15101321435) (lf 7453376395475658784780) (lf 15101321435) (lf 15101321435)) (node (lf 3178785) (lf 1044946176036126768) (lf 3178785) (lf 3178785))) (node (node (lf 1008911880453079196) (lf 100060390408216) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1679437) (lf 1026932871938015304) (lf 1679437) (lf 1679437)) (node (lf 15638241477) (lf 7969876226739257507860) (lf 15638241477) (lf 15638241477)) (node (lf 3424597) (lf 8191291228506517274698) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286739) (lf 3440993) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 116553870278680) (lf 1368103) (lf 1368103)) (node (lf 121510062301381) (lf 123152416637000) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407143297191) (lf 1044923084546768918) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 139275) (lf 105557411430411) (lf 139275) (lf 139275)) (node (lf 12819226795) (lf 1008892084880998428) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 9150612001129799385178) (lf 14295916691) (lf 14295916691)) (node (lf 958547) (lf 7674593220167616217120) (lf 958547) (lf 958547))) (node (node (lf 954848892909928580) (lf 954868679756480523) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11732417495893667069982) (lf 918828889500385324) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 136904298930389) (lf 7453178237092054122508) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227907) (lf 8781541983078813581350) (lf 3227907) (lf 3227907))) (node (node (lf 2214846491) (lf 1117015860944044043) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311429) (lf 1116992771199991862) (lf 125907840311429) (lf 125907840311429)) (node (lf 12986944727638820388896) (lf 7305586274501646270484) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522861) (lf 972886383511928902) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597603) (lf 3441003) (lf 1597603) (lf 1597603)) (node (lf 401447) (lf 1008922871206674456) (lf 401447) (lf 401447)) (node (lf 6376005711) (lf 8486457149184428113996) (lf 6376005711) (lf 6376005711)) (node (lf 13355938164705535475786) (lf 8781442895090918227990) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1433735) (lf 9060614168) (lf 1433735) (lf 1433735)) (node (lf 62126769446929) (lf 954848890023739420) (lf 62126769446929) (lf 62126769446929)) (node (lf 117112149942421) (lf 125351842627684) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147447) (lf 1071957877122252832) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214797335) (lf 119855827861576) (lf 2214797335) (lf 2214797335)) (node (lf 1441187618913386528) (lf 1008900882047959084) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 990912328639266970) (lf 1044926382410612748) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293453) (lf 7969903260431649685546) (lf 3293453) (lf 3293453))) (node (node (lf 14966579355) (lf 9329049706) (lf 14966579355) (lf 14966579355)) (node (lf 15503843527) (lf 9150503900445091135552) (lf 15503843527) (lf 15503843527)) (node (lf 8302034753247350751392) (lf 7969714097152671875092) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195205) (lf 7674737351848366751806) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1630343) (lf 3408249) (lf 1630343) (lf 1630343)) (node (lf 11068532865974057410602) (lf 125351842578456) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 16040714439) (lf 9150611993433217990732) (lf 16040714439) (lf 16040714439)) (node (lf 15906676941) (lf 8191246163922941165590) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436219409) (lf 85769020735499) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091735) (lf 7084369473998944649260) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577667271) (lf 127555160940592) (lf 16577667271) (lf 16577667271)) (node (lf 141303956299961) (lf 1044953871543894048) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14698111123) (lf 954875280248963148) (lf 14698111123) (lf 14698111123)) (node (lf 1597507) (lf 918834384642572342) (lf 1597507) (lf 1597507)) (node (lf 15101305045) (lf 8781442889593360089100) (lf 15101305045) (lf 15101305045)) (node (lf 3293463) (lf 1044939578966261808) (lf 3293463) (lf 3293463))) (node (node (lf 87045020344130017658339344) (lf 1116978477548142616) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 58829979623499) (lf 9150593972437638709312) (lf 58829979623499) (lf 58829979623499)) (node (lf 1035953273856082082) (lf 7969786154746709934100) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375437) (lf 7674755370644922777670) (lf 3375437) (lf 3375437)))) (node (node (node (lf 42334217805837) (lf 3383707) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 8043600157037493141532) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 1026937270387376212) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7449927727) (lf 891813891624452122) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161207443) (lf 1116987273641295883) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 9150449846254446313516) (lf 136352328261814) (lf 136352328261814)) (node (lf 1777753) (lf 1044916486805815308) (lf 1777753) (lf 1777753)) (node (lf 2105581) (lf 972878685722574886) (lf 2105581) (lf 2105581))) (node (node (lf 85837127663781805736280076) (lf 1026940570868416602) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 42336097181763) (lf 954863183674900534) (lf 42336097181763) (lf 42336097181763)) (node (lf 15101321375) (lf 7674755338759085572108) (lf 15101321375) (lf 15101321375)) (node (lf 3326241) (lf 1044953872617635888) (lf 3326241) (lf 3326241))) (node (node (lf 1335331) (lf 1008906378532012056) (lf 1335331) (lf 1335331)) (node (lf 44535388872717) (lf 1117004865827602504) (lf 44535388872717) (lf 44535388872717)) (node (lf 61029808136231) (lf 7969885233938512265236) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227993) (lf 1071984268219891786) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 1138821) (lf 1138821)) (node (lf 6912598055) (lf 126450682888216) (lf 6912598055) (lf 6912598055)) (node (lf 130306155323533) (lf 125351439925320) (lf 130306155323533) (lf 130306155323533)) (node (lf 8781695141208057757862) (lf 7674593214670058078230) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 385055) (lf 116553869885451) (lf 385055) (lf 385055)) (node (lf 16040583343) (lf 85769423749148) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 119854284488794) (lf 14698569923) (lf 14698569923)) (node (lf 811059) (lf 7231916398394055458848) (lf 811059) (lf 811059))) (node (node (lf 10256632915856673923090) (lf 1026926274868150283) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 106115691372719) (lf 8412670155297269645356) (lf 106115691372719) (lf 106115691372719)) (node (lf 52232909840411) (lf 8781343810401557757964) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 1044949473899970598) (lf 3482023) (lf 3482023))) (node (node (lf 2080595991) (lf 125353654567012) (lf 2080595991) (lf 2080595991)) (node (lf 1026932878448541828) (lf 1008911876090298432) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 141302345490649) (lf 8191029990041315360788) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162431) (lf 127556906319946) (lf 3162431) (lf 3162431)))) (node (node (node (lf 172037) (lf 3244399) (lf 172037) (lf 172037)) (node (lf 90068884478223274941366282) (lf 1117009263874179096) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 8265123241897275113548) (lf 7449731147) (lf 7449731147)) (node (lf 13355938164155175485482) (lf 936849887629803542) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695919) (lf 774704900767711243) (lf 1695919) (lf 1695919)) (node (lf 105564995961004) (lf 8412697168098940895260) (lf 105564995961004) (lf 105564995961004)) (node (lf 121510330671253) (lf 1117019159479058534) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130791) (lf 7305793446681575456800) (lf 16712130791) (lf 16712130791))) (node (node (lf 48930482233365) (lf 125351037042699) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691323553) (lf 9150611975841031946284) (lf 106115691323553) (lf 106115691323553)) (node (lf 6241869901) (lf 7305676342096147333132) (lf 6241869901) (lf 6241869901)) (node (lf 3244303) (lf 1044949474168406058) (lf 3244303) (lf 3244303))) (node (node (lf 8191210140627843104918) (lf 774704900767711256) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4899528773) (lf 954868681233039424) (lf 4899528773) (lf 4899528773)) (node (lf 9445746396616225063072) (lf 7231871355800711905300) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3162439) (lf 8191246189211708604484) (lf 3162439) (lf 3162439)))) (node (node (node (lf 598041) (lf 3506553) (lf 598041) (lf 598041)) (node (lf 11068532865974057410572) (lf 7517061144) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 62127843434573) (lf 1117004865827897420) (lf 62127843434573) (lf 62127843434573)) (node (lf 1957999) (lf 1044949472826228758) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 819749693805658123) (lf 11879587985) (lf 11879587985)) (node (lf 135802102669463) (lf 819749697295401004) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967005335) (lf 5903624713299868942348) (lf 14967005335) (lf 14967005335)) (node (lf 141303956185305) (lf 7305676356389798494246) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 18143888236557) (lf 1035940071326973963) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 1026920777310076982) (lf 5033746499) (lf 5033746499)) (node (lf 14832803997) (lf 936849886958714892) (lf 14832803997) (lf 14832803997)) (node (lf 3277083) (lf 8191237171017337569328) (lf 3277083) (lf 3277083))) (node (node (lf 123705863954589) (lf 954857684640038936) (lf 123705863954589) (lf 123705863954589)) (node (lf 113813212455107) (lf 9150611986836148224064) (lf 113813212455107) (lf 113813212455107)) (node (lf 1603345246266892356) (lf 891813891221798932) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3490125) (lf 7969930297422576746566) (lf 3490125) (lf 3490125)))) (node (node (node (lf 95118293082253) (lf 3506559) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449485359) (lf 7527136358968959959068) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322190992) (lf 1035944470044786772) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 131407076245678) (lf 7453367395972985421850) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 46730922074131) (lf 1008906381149601846) (lf 46730922074131) (lf 46730922074131)) (node (lf 12752076954) (lf 1008900880974020652) (lf 12752076954) (lf 12752076954)) (node (lf 66526426865737) (lf 828744804203675660) (lf 66526426865737) (lf 66526426865737)) (node (lf 7986733119) (lf 7969849215037097885734) (lf 7986733119) (lf 7986733119))) (node (node (lf 86322065875085) (lf 119855828041818) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505183301) (lf 8486484158687564480566) (lf 55530505183301) (lf 55530505183301)) (node (lf 1843297) (lf 8781559983183671934988) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 882809992917844030) (lf 3309863) (lf 3309863))) (node (node (lf 1859747) (lf 1116992771199516696) (lf 1859747) (lf 1859747)) (node (lf 100344827939109294114947084) (lf 1035944469373550664) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108608643239) (lf 7969903248337021779988) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391835) (lf 1071984268622544976) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3506533) (lf 1204359) (lf 1204359)) (node (lf 127005338427555) (lf 954875276826345496) (lf 127005338427555) (lf 127005338427555)) (node (lf 8117504253868195217548) (lf 126451354222664) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835916005) (lf 7969759134248457289750) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1187975) (lf 123154362794008) (lf 1187975) (lf 1187975)) (node (lf 7583703087) (lf 8265060165114212745244) (lf 7583703087) (lf 7583703087)) (node (lf 102762974726248130400632900) (lf 1026943867859796064) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1859795) (lf 855785095008075808) (lf 1859795) (lf 1859795))) (node (node (lf 1252030385236402194) (lf 105562445267008) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 864796144030826654) (lf 8265123224305089069100) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12765561280206010400794) (lf 7453205258689818394636) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3211529) (lf 1071984265803972646) (lf 3211529) (lf 3211529))) (node (node (lf 6375596055) (lf 1117018059967332363) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 105560633049152) (lf 1630279) (lf 1630279)) (node (lf 123709890961617) (lf 7305604288900155785236) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375425) (lf 1071971072872398928) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000375941) (lf 3375473) (lf 10000375941) (lf 10000375941)) (node (lf 11611234467) (lf 119854284357656) (lf 11611234467) (lf 11611234467)) (node (lf 14027448523) (lf 981896876469731404) (lf 14027448523) (lf 14027448523)) (node (lf 7315742797) (lf 7305793441184017317910) (lf 7315742797) (lf 7315742797))) (node (node (lf 2214731789) (lf 918820090991050763) (lf 2214731789) (lf 2214731789)) (node (lf 105564995944592) (lf 8412724189696705167388) (lf 105564995944592) (lf 105564995944592)) (node (lf 990909030104334484) (lf 792721503199559712) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781943) (lf 1044942876427452448) (lf 16577781943) (lf 16577781943))) (node (node (lf 10404098780955983101962) (lf 126453166161992) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 141300197695665) (lf 1116987273641803820) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510321693) (lf 8191120057635816423436) (lf 6510321693) (lf 6510321693)) (node (lf 3178773) (lf 891813893100847152) (lf 3178773) (lf 3178773))) (node (node (lf 53328528793625) (lf 918820090991050776) (lf 53328528793625) (lf 53328528793625)) (node (lf 48933703852101) (lf 8412697187890150195264) (lf 48933703852101) (lf 48933703852101)) (node (lf 6778806339) (lf 7969741118750436147220) (lf 6778806339) (lf 6778806339)) (node (lf 3342663) (lf 1044946177378304068) (lf 3342663) (lf 3342663)))) (node (node (node (lf 221195) (lf 3375485) (lf 221195) (lf 221195)) (node (lf 11611234445) (lf 774704902646890524) (lf 11611234445) (lf 11611234445)) (node (lf 53331750395977) (lf 981901274113589332) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211047) (lf 1071984264730230806) (lf 7584211047) (lf 7584211047))) (node (node (lf 1204243) (lf 94562832187403) (lf 1204243) (lf 1204243)) (node (lf 1107989974287311014) (lf 7527136367765052981292) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16577716375) (lf 828743704692031500) (lf 16577716375) (lf 16577716375)) (node (lf 1153058410315186392) (lf 7305703377987562766374) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 51129505521685) (lf 1026937272333533268) (lf 51129505521685) (lf 51129505521685)) (node (lf 15235326147) (lf 1116992771199664182) (lf 15235326147) (lf 15235326147)) (node (lf 6510338079) (lf 7453367388276404027404) (lf 6510338079) (lf 6510338079)) (node (lf 3440925) (lf 7969885249331675054128) (lf 3440925) (lf 3440925))) (node (node (lf 123708011454621) (lf 94565113888792) (lf 123708011454621) (lf 123708011454621)) (node (lf 927853687049044106) (lf 1116998268758130752) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676963) (lf 1044939577087213588) (lf 15906676963) (lf 15906676963)) (node (lf 3260753) (lf 1044953874094030918) (lf 3260753) (lf 3260753)))) (node (node (node (lf 112710479093893) (lf 9060286475) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243495) (lf 8412580074508629049372) (lf 4228243495) (lf 4228243495)) (node (lf 123159329734800) (lf 1117009263874408532) (lf 123159329734800) (lf 123159329734800)) (node (lf 62129856946225) (lf 7969903251635556663322) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10182981044251920580612) (lf 100064887128118) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4362575901) (lf 94565516771372) (lf 4362575901) (lf 4362575901)) (node (lf 53332287234073) (lf 7969669056758351577100) (lf 53332287234073) (lf 53332287234073)) (node (lf 210014640521278) (lf 7969876236634862157862) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 121506840682637) (lf 1117012562409111563) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926090784102505085681668) (lf 8412724203990356328502) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690018337) (lf 1071984264059142156) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244331) (lf 909834889216999492) (lf 3244331) (lf 3244331))) (node (node (lf 1417379) (lf 981890277923356696) (lf 1417379) (lf 1417379)) (node (lf 121510062301387) (lf 1008926169741606984) (lf 121510062301387) (lf 121510062301387)) (node (lf 135805324288199) (lf 1044957169273520148) (lf 135805324288199) (lf 135805324288199)) (lf 3539291))))))
set_option maxRecDepth 524288 in
private def p37803 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11b28cfc59909d146760308710a3371edc38e519980c6443c8bf519790921eac3d4832ea32b0f9c23c473581361f1c39a5193a292074a80ac6a3202945b63dc87c790ba1f1a3ddc069050a02e21f0c06b07c11cde2f7916c8e67026c399873710b6212c38e87bb2323016400383a087cb01ac1f2518f809a0a1c05c518d878211aa8c3c19900be461a8c5c0a5231302dc15c482d905a218c43886faa30f03941638710a30b029415e5179a2f20f928c1c5d10419460601a8074a2ff10ac1ab917d87760e8a8bdc7d908d945e601180b8a2ef0a4433c51758b4e11f239ec73d013545ce25a8510a2e304bc08c51578b02455a8b7c7210fb945b688783a6a29704bc8a5516b8e66026a8b4c10b097d459e2c0846ea2cb02d405991638bfa19f28b0c12f0239457e05080b30579457612282b48eab1d2c3aa50f18026026c878870a8f03201c3c0515b816e11f28acc6f90d091ec642587b08f7f1e743df5111a222026a879c09b21e604fa824c09b209211aa8abc09b08de41268248732a1f307cc87c5155817a01c402c91538e421caa867c04d219d08d60308234a2a344cc8a7c2310ef6215289fc0d7067a44fa899c6a32265453617e82a3065d452e0628191039e045c8a4c74b0ed5451e17382e0a28b035c15e51438fc21e7439851418f02201c397513f850e0af289ec0d304ca0ad288ac06501a6099488a513b90a21e8a38ac7150fc144e61438224a26f1b1c89ac6ed109e218c430477b908e1dea364c6a3090613ec29a86c88e331c643f550cf850e433a899c6ab0d8d44c630f8614a25f21c43fbc8630fed44b6155832890a3214c428473b8e76026a895c0f505851f9643187e4a253142425d512783be0d2a892c34d21a703448695123805600641065121888a19e23a0c74110ba1c7a88fc4450171435e14b86788eeb012c0d890d68cdb1ce43ba809b0cda08723b9c84b0ee544763b5872190961c8288dc0d90b4e07aa394c85d0e51446643686fea0571a8c85e886d8dda40ac4365117a022205a88ac04101091df642e877ca227077c1a651118e66216c393510f8f7e1c5604d87150e79443639b809aa2170d44884c09b07461cdc883c84b0f7544160bd81e2a2070d5c1d4510180d643fe21f80b8a1fb43f404d50fba1f6026a3a5c84b0e9543f63a5884b0e6d43ee39c9071022d1c4604d87370e221d2c08f50d380ca05ec869474790b61d1a87cc293009a0b34112475790721d5a3a9c85d0ea51ede42d87b6a1ef026c39b90f58e221eec1d050f38ea643c642e87348e1b05043a9870d21df1cd404d50ed8ece074286ac1cf013643543b350eb81420ad2874c0e521cf026c39b90e58e221d2c08c50e381ce049a3a6c74d10721dd2870c74710b61c7286fc1cf21bb03ec3b4906590ba1d023bbc06b20c91c4e3898776a1b721c486cc8631059435e1678126a1ab216c39950d3807e0212868c04d0526433e0f98224a19b013414981f3044d211634287178e2e2112865c6ab0dfa404c36250158d564052864c4fd08ce422a863c5550971431628586e2a18707ec35046c989421fac36487198e32215a860c53f0386162285fc6ad0d891c6e426871b10da42f635586fea1771aec17486e2a1731aec38282eb0dc542de3d3832aa16b419c01850b38f3e42c638d886d215142be1558b34a15b07d4020820ca157122428590a4a1531acc37f50a78912155c852c10b0975428e2c390a18fca218c406509f8a961bd284ec2e905851f9e42987e68feb1fd4437875aa1371f8c84cc86f0fe9425e0ef85b6a12b156403c81dd030d0abe0fe82910485072615781c9065d424e1468242a1231554327838b0839423e28787030dbd423637d868310da21bc41f508b8d8a161c23fc85110a6203a23ac475014a11fa844c5eb0de612e2843c019005a0e52842c1f505f1420e17a82f9210301a40fa828f048541fe378855103ce07940d38346a08b0d84822507d80d6111c1b083e4a0f71c0c3155079814202942ba479790b61e5a83bc0a5016a079283ac04f0d7a0ec2839c7bd20e320e43a6506f809e111c836c3b10bff17d42ff86a0a0d702ac0588030a0d31bb440d885310c9419e0fb86a089cb1af4272804f088e0ec2832c44907c9418e35c86dea0c31b74288505f88a202e282ec5510845416e34d869f09cd41662ae858a9003216c400505781ce043a0f6c551084d079e0f680a103cd415632986f4a0a71674828c44308f9413e31586250d6e1a82826c0d7067a0af2825c46b0f6e412642d87d8a08f0a2c33d504580d6111c1ee44eb89d61a7427250438b56168c37a50418b36164c37a503f888611f40508574a07b139c27286bd207940de035835b206d40f6220903b809e0d641d85039888615d281bc3fd087e0f7281ac493092a40c2819c6ed0652218443187a0a063082c1018030a05f1abc28086c8a05b156437a502b90de217a814c63f079e18ca813c6a30d8e1754812c84f1033218c40c5023849e4086376878b108e219a80fc653203b154437a501b8a6e0f3c28f5019820e0b0a80bc5330a35405636386fd20272134808c86f10d9403e0788150a01b1a7c34e86190c260a54112500b8d461abc364500985fe0c045764a69950a0bf45345007891a123c01850058c8e0aa4344500383f20a3411650018552191c1274fff843208c2362c6a30d89) (ReplayFast.packedGroup 6 0xc2940c53f25014a86415885ea53f13cc250849f01ea0db40c58427037211542c7529d891614a293ac53524e94a6e89d832aa53307740eb80b8a52f0aa4129529585fa246a948c05f00c614c42a3854f25214a4e02f80630aae1534948c97324ea2582947d1350d894a360fa8242a517193c4d0928913214a0e031805d25054a26031806124f54a1e31c806300ba0184375853d12ae194c32788e9134226442de8635106a1e3c12a528590a220ba941c46307ed4a0602f805d05fe071c0b7527f8ff249f642886c4a4f716f431a52798e0e1bd293bc635134149d6241851ea4e71f543b0527180ca034405c526f8a9614ba936c043010d07b61f083e506b607b2935c7290f71352606480bd018e35228d2c1a901b24692431c86320e6047a934c03b017e4994933c85b0e8e1c9a932c15b00e1498e13a8327061d498613a832724bf1cec3cd830ea4bb154c0c5525b80720edc1d19259a336016292bcf551ebe0f0c7a84f55876e0ef47aa4d679aee17bc6b352558ae2124429452538ca61092291c523201d16d605280a30cf116be2da86f10b5d480e038920303a149460d58126a49f06741638116a49b12442a385670a51492e061803d07de01d2924c2b9016e11e2923c1a5066e07aa922c5a50de93f9e06d82b89f9f020c0c3460b8c1610bc21c8fce8c173f9c2168fd28c0b181430586a0a487173c3504e5384ca434a6fbcdf7025604e47294df79b2204cc6fb524180ca062291fc36506c61a820c0d0d302f600fc1348180a1e7018413d90f283030604821923703cd48f682181e6a4770a24198922ea47345c41ca52078786481a91bc3430de948d622083b0a467122425c5231867e1bd2917c0db057948b606b922b866e0af2914c42f0f89489e2f3862aa44b00d41e083ef24470164910d15300e5487e0d98126a43b1b5c315521b85160ad290cc28b057146be02591aea42f02cc0f15215866e0a248a25213816e11da908c5550de9483e18a80b8a41b0a240da91a6a0bf06d482f520b8b0a11aa904c3510741481e24e8bf8a3af06c402591d6a40b074403992038e521da2900d171073147fe22891e0a0bf0a5c82f51fd8e861caa8fdd06501f947e68b7846aa3c7478c07d51f787de01ca8fac555097547ce2c281d0a3e31d1c08c51ef888211da8f6c5e723d71b74315441584d61bd20c0c0d50302105404351e986b20e528f3c02f072d4796833820ca29315fc0e891490231478e3a3873ea1db1f14876517b8f8a45ea8f0c2970cf5437686e81d0a3bf04643aa8140a3bb0d441d151cd810e47340f451dba08607aa8ecc7a90dd946d63218812a3531f6423551a38c9e40b28ccc5e70731463606a84130111461e1ac8398a30303640f2517d8dda1ea4195517186be0d74350516b808209ac20d8088a2cf066c3e25155852e0c7a881c0d908ed41fe072811ea0df1b74314506d8d820b7a386c0630e19402602e91a28cdb0a043365001809e41b2534c4332331139627284e690df0d84837486b81924632434c42f22cd219e13f918690c710d4881486180ba455242ec55920fd216e0c891b490a7013c8d4484b832245c2423c42d22f920f602e9180827f017c09f407580ba01d211bc061046d050602f81408287017c0a1407180ba01c21e9c06307a50f4603183d080e7017403944a38d4e128a253c6a7094d129635384a489431a9c250423b80c208ea1eac06307a91b1e35186c68d971a8c365449f8d4e127a11cc061047120ee8048a6890730bf480045d78d4a175a2e9c6a50ba5175635285d4904f214c413479190a61e423bcc8530ef1206e429881a9027218c43047d190c61f423c3c8630f0d1d76431875c8027212c00947ef90961fba3a1c84b0e851f1642d916a8f57216c3e247a98f561ea23c7c7ab0f1d1d963d587649023204c40847fd90261ff23f5c8130fd51f5e40987d68f87204c3e1476390261d8a418c847106120a642388288fab211c3ea47c1908e1f0240ec847103920ae437882a904721bc411479d8f3a20f2404c79d10111fce3ce87f28fc31e743f047b58f3a1ed2403c80710750c0e41c8302900b20e440247f190721fc23b6c8390ed91c2e42e870a8f5f21743d746ed90d61bb2432c8690dd9218643086ec90bf217c376479590ce1bb23c9c8650dd90c0e3ca83028e1f1e4c18140138e1e004a385c70b002544e60269138a157155c85550c58d724312157c069055d424e0349092a0a7036482943dd80d60f72046c065011902260328088844b013411243df80d60f7a1f1c06b07c508b6026822c845301341144227809a089a115c04d0455090e03482428763013c1d841278096049a043c065010d0216032808481170194045500f80ce403a0a8c06702a1400e0269002a3af0a5c88f51d58c9e1bd28e9c13b03a147460d290e38096438a8e7c41308f11e2e423878aa39b105c82151cb86821bd4327820ca3931c1c80e51c78096069409351c58ca610728e1c5e7072d470600f802d076146fe0d4859903c91e663a58798a37b15d48ddc4910a5d46e606c84788f37201c3cd51b78de20d1a3e6c79d0f9946d60708129022d46ce03381af234d46c606b8287057146be0d280b8a35b07cc10651ab852219f239cc2e505dd026e39c809aa353036c22080b8a34f036c8d2c4430171468e88880748e8b20e43a251a18d02)) (q (ReplayFast.packedGroup 6 0x203c4d3806300ba3cd417e891b0e0a229c37a84f926393cd61b6893d252224f412d80f507e64a4c4c286a7261a3cd2949c6a70a7613c479ad311094d3cbe1c58f2f1322192c79a878510564af279ac64b00ba018412a439d84b6255c1ce8f350a8a4b3a7f2c46125124b5c1fa4f3586da0174031895725be0fe43e7882b0fa53cbe18092ce8fa7018c03092f8873b255c12d804706da03d449e806300ba25841ca854106b60e7496f83f8873b017c03187d30f9e1f9c84c84a724ea13c44b9924d13090e4e1c9801d0739096e12d893d260a2584949898509e201747979315134a119c6bc83fd08e93cbe12d893d260a2584949898509e2018c98c895708be11d47f2425b927a4c144b09293130a14ec98d84f107e6203c4d3806300c24c941bc83751322255c9748f351e5e494c37a825b0e0a3d9448d82ab13493cd649e930512c20fcc949898509e214ec98d932506f2264497492cb06ea255c40789a700ba3cd421386f5087e1c1448d847d01b2062c69081c711993cd6201806104be3cd2992c93d260a2584949898509e2018c02e8fbd1ac626942338fc12647100c23a53218f2a4c7e38b8688a63b101c20d8d70a63724f4949898511d2017403089a508ce191c153868904a21e1c420531980c601746b8841325963f9298bc0d501114c56021840926270d6c1ca5293927a4c144b083f3101e269c38192930de94c463f58864a52724f4982896107e6018c02f929324ea25cc986880f134e1c0c353928b0ace49342d685b1261f10fc8dc528b8c72194c94588e910624bcc3ca530d8dce15044ab930b2516193c4d0882f132216f440d83790ba54c2e40789a7260f1c0c37a5293934a1fec418806300c24bda948c4f9114d0fce29883f3130a4a442a885470aa61fe44ab8973119a1f9c1ba8483261212921f9c53100be018c02e84f1260e49d49498973119a152c4ab845f06ea0fcc3e987e7094e4c2607c88a6a60f14c4031805d0ff61f5498389730a96255c22f837507e54c1e3fb880d09e214c42ae92cb0b0d4c1602f806300ba4c044b992c70a6215542a78957130a117c96487fb0faa4b7c1fb53038aba14cc2c453018a92122c25d52ff8c7a4a2297ec14b05f14bee3f288190ba61a5424f5129891244a2407c06300c2203c42790d925f3269497bc9a10c6718ec31952f5891612fa96cc06300c218e496c89a4a5e70bf4180891b119a052c161818525e30ccc17a52ef8296062295fc05f00c6017497792bf259225cc2a484bf06da0e2c49e895708be0fca977c5310a6614f44b9895709164bb61c584be901f24f4355880f130a13f436252eb8d8213b2974c06300c218e43278957134a4b9e4d0928325ae18ca970c48909794b7e32289a485970c24165480f8d5624f440786c4a5bb1e544188634901f203c27784f712c2153c963c489097540ae4158784901f203c8158973258e25842a188cd25ba126424b888100b6052c022908500614b7640792c712c2150c466902b12e614c496e884d2022052c959852b0ab642f296ec6cb258e4ba44b052c78d56042c363880f119a15144ab85310dce213c86c928b0dea203c375805d01ea017c3ae81690a7e2614383891b0382229a95ed289134140ae40785390a6a4b72407c0f500be017440786e9205605c4970502ba5c61d7a407d02b12e6203c4c280f525be4b9c96388cd05fe246c38386f50a9e4af2974c4fb114d4b9e815897301ea1a8c02f806300ba217c43290990ec649d40b892dca5bf40ac4b9880f130a4b7c4d252e58f264b8e4289132a5c34b1c46652df8de61bbc355805f00c601844d0865b0c6620bc41990d910a21ff442092df0a394b1e815897301ea042c95ec961114e13ec961502ba0564b844d2502b89224b1c40789850a8e03d4355902b0dea1c1c48d82ff119a052c085852b12c2229c2ad84fb257940ae35188650ec6151c02f805d02e22334959814b2056156c29552e18dde4b1c40789850a8e1aac03180611342196c319882f10624364428887510821bec96fc55b0d061b1422a84ef0b594b76466810b12c14b6e96284a0a5b32684319c65b0c654b1e4d0863b13494ae632089a0a5670c14958c14b05e949de38381df0691203e963896109e603d440780f525664b1c4b084f325aa4b0c4b9806300c2161c2ad92b9109e1d743f290d909421a5493b805f00ba4ac295cd2c72572258296bc82b0f9d4b56961849112e54b4e4068586a58f4b1c08588cd25a3070c45352c7a5661aac45385010b1e11fc36252b3a566140445352b3a566258435586c5109e215c40892d1258e4b3a968d2b312c21d7407a805f00ba16040b592cf82162332966c93d2597119c4d252c98aba147295fc05f00c61204245851f12e54ace07a806300c213cc959880d0fca43642508695134218dc32d89a4a56703d427992c312e64acc2c092bf119a4b1e86088a6a58b1fac42b86c4a587017c031927509061fe4960c7e7094149de3749276a57f160427986ab02964af636286ab109a404437f92bb860a0bd2959c4f325661622958c17125614ae627986caa56715744b984f30d564acc95bc84f0d894ad62a591d4a56712442ad80f500be01743ae816b25632334957c54d255b052c295480f901a203c3f2885109421a4c36252ab88c64aa632283f6a54f0db42e952a5821212fa951c5c90b8e) (q (ReplayFast.packedGroup 6 0xa2414b85d909d213ac2408493091216741f2823909d6156c1828d4910c233cc69280370fe63dc4792862d1ec91fce3f983bd078a3d723f9c5070fe60162692cdcb1ba618b46e248619a5a361c0998dce8473069c0f5859d0ab60c7c14b8289052609bc0f18153060a08e46c28d491a4a08bc7888ed91e0a36ec4308d2a9a4b3494316822f1e3a370c7878d3110c30ef401b824910c134961178d251dae3b6c01a835708660ef46cdd259074136166fb8d85025604e472d862d1c3d36166e381331b0a18b46cd4dc79b8e18b46fe423999e608e401a80371b2333ac0998cd2847308e46c881331b9108e60958139047133ce51e89f3215228cc29a912f0a35176635c81eb0a1a1c0c8e381e30aa61bd436f8cf30b5a135435085f50bb20d9467fd0670b9d08e667f82391c3d372666982391b09364667582391b8d352e28387f38fe61c92696c12b027238aa11cc0c1049201c48a0823899e707ac38181e30aa61bd435c850d02a61674273847920fa12241f38653082233cc6968d4b1c3a38bc7158e271c4618b49034d4b806e038409580fb0e7e1d0c3a3872b023202440cf80731a9534b66c38dcb1b92374c6e78dc5078618b40998a1899e733cc6968d911b6f08bc66c4d91818e00d4039872b0e4236441178dbe9b23031c0998059045e0f0c6db4d2d99a636146ca8d9b1b1a364412483c30c5a2bf2679ccf3006e031c070812b01f61cfc3a187470e560464039822f033e34b2679c037018e33cc039872b0e42384c97cc22f1c31384e01b80c70272016411783c31c2533ce1178cf2a5ef013c27552f381b2034467452e9806a0fac03952e787760e9a96fc51707a14b661248071228208d296ac72d00e54b46144831ea59f1ea43ff52cd90222192961c0c90856439a95fc069051e02e295ec29304491d061e1849d0e82016295cc0e101ca33523a0c74101f94a5620b9316827f03840ac8197027e1d5408c528b809200c2944c5cb250f1afc3504881888e22026cbcd951b2e13246c750fd832243f408e508d8c623a061828e6984660bca68ac7fd10ee1fec418865b0c5e269e34886fa934b14241ca426984d20afe0698088856f0afc05182b693430d240be86f48ac3158433486fa930b1564041818a92c325841a6497388ce42324b0d20d0b6d24f610c8ee4923716ec2ea48fb8be2208c40b48cd8b12229e4088876901f1c1437a47d38a9e49e21f9c54f09710e7635586c884b71244295416b80ba017c40789a7073a23341f987d3106a20c43b2887504b60bfc48d870505da0b0c07a816b03720d24182831111f6269435989a107ef196c37e425b8fa620cc12d83f30ec601741ce88cd00be05bc0b883f725a226121fbc39d119a203c4d3850f261225821f9c39d119a203c4d385430a7e24f21cec25b073a25cc1f989850aba13bc299806300be4b243fb880d259a161a1f9c80f0a1a269a1cec80f134e017c02e854d07e60fdc37a8703130a229c36b814b1cd2258429d839d1a2939a640789a70a16229e0a5880f134e15341fb86f50e0626141f9805f00ba042c4b088a70a7613d41ce8d10997b069c4abc28f063d0fde31c89a5101e269c031806111d2194c4d089570c6620cc3eb83f7250e150449ec98512c2143c12d43f780c601741fb84611279264624584b891d3052c84143f3901e269c1f988e9130a14ec4b0850b260123a61f9854d101e269c6bc8961261a24f21f9c9a50a9a23a437a83f325dd23a631c8cbd11d2261497492831322255c352928a91d332f431c880f134e018c02e8061134218cc4188d7912c21a9c945879512ae4bcc1fc88e906f619444c84d798a1e4c0265ec06300c232f21f9c54d101e269c03180610e0626141f988e90106255c32292e6997b4a243e743f3901e269c382891b0e06261402e80610c8e4bcc15482530f0a1e343c790990fae1bb435286a713224afc4b0439d8a9a203c4d3805f00c601840bb89a1134a18ec319865b106620c43eb928312ae020c474839d07b2103433986f5197a1c1494a8794873b39a474082910ce9096e0318061134a096c40690d925ed096e40789a707e61c0c4c2839d12c214ec12d80f5127a13c49618973134a119c96a870512361bc402e858f0b0e071c2ad88cd0a5614a40bb86b91af2138c21f888186c20ec21cec3f30de20e7491943f384b603d449e805f00c601744408985257214c41f989610aaa155c2a48957119a25cc22f92c90ff61ffc3ea876507ee1ba40b852b9873a203c4d392b911d24af44b084b90d3a1b7c37a86510c494af64408985257223a41ce893d09e21bd4329865112ae11d44c889a506ee11847e052b9873a4ae49198960a5734af444089850d4e4ae429d879510624b6437a52bd901e269c17e891b1fcb0bb4797c6b90dc5220649e880f134e220402d8f2f1fca23a495e830105fa233448d81df05da16dc2d8834d241a0d227f2c93d1e5e3f944c892cb8ca21bd27f2c93d1e5e018c02e86f50c72194c4ab89a513420ddc7f252bd80c6017403089a50c8e0a9c1298785251320ac97b4f2f8a9e0fcc4b0439d873a3cbc4b0838b13220db44d0863d0b7a4a24949c5d32523206c4174f35834603640f54f2f873a3cbc474865306da096c07a893d00c6018479a89850a7613c425387e910624be279ac3f326153cbe49e825b073a3cbc4b092b907e6) (ReplayFast.packedGroup 6 0x349c39491f6a4d749ac03953e3804600542f183989da31aec17593629d9b1ae43704e5d8d720bb49b1488da7c6224444682ed1cb9223676880ad013e07ac9f1888d27ae3b329f1c88d1a5a3b4402783bb1fb94f36027804b077639340978ec29fcb227c457c467115d22364468e878e0a3f92446c88d045e34b41e28e87279a04cc44853d18d760ba49e453cd815a027c0f580af00960af47024e878b0a04ec44f488d9a5a02b404f81eb111a013402581330276380a446c09f015e0af405681eb009a223444f88af0b0a0aac74353bf85560cba4c1c61f277e260c23389010432268a92dc35124b54f1e35c92d4a77f187c9e652d5809e012c24484e8a37b48bc7b6498391ee08644c14f61a45e3d82696cd2d1b8e3b4605880ad009e012c2ba86b9092213a272ec0ad013e012c7688133027639747034ed1815a027c0258e39025e3aa472ec1eb0e0a3cba696d3bf1a5a3972738ce71025e04d46c44e719b5204ac7034e37843a1d3408f4d2d9a5a3b4436e93bd1d96012c0978e569a5b02c405685750a26142c04f804f0096008c00a81eb03ca054c2a693bd05da4f1c6ec817b02e646f49e883991f1a38dc6ab8e711f0200d405e80e5032e0edc0a0892b0eae34b496a53d18e0a02c401193cb07bd4f1e0258f9b825638da72ece5d1f353b46058809f08fa4f1a72ed3bf0dba4f4472e812f1da139760258e5ca7a302b404f82ed03d54efe9df84ef0a16227c44a86b10a76161c40590110df6197c4574f9ba77a3e6a9dfd3d10dae1b7427788a50c3e43149df53e18612241a9e8d3e127c64f449f2c6b926c54f46444889f09de223418490a910ee142c40893d111294f8e026804b0d760b8a9f0c89f09de4f841748888a7c30bb44468309215221dc408858727c20aac45753e18dd64f7c176888ca7bf0c2485493dd86524f6e3d48878a7b315340a58184a7af24c444881cd120d364e09781351b254f562ab855907294f4e057809f05794f4629d8586a79f153437a53cd91e2086449d53cb815e027c32793cb040e0ae29e5c6f510ba0d329e4c04d00960b8a9e3c04b1c6e04bc75353bf912222bc44f88a3277e22529e2c04f009a4f0e2e28618a783013c1178f3ea77f14ec969d38125a54ef6058809f08f9464639187bd07764642931c19324c54eee1a883b507411f263d887c8a77341ac1d853b7889e0ec29dac6031ee13a4674e822f1d214ece05a80a503d519f605280a30cf94ec620493af86b60f729d6c277018244329d5d0c304494ea628b8142a5b309c496c507f832e41fa9d3c33305e54e9624983690d414e8e04f809d06b6011c01853478a4a411292ac2790439477e0ce811e8f07152c1ec9254854b065c07281550252477a11bc0630c5a07c415282370f061df43ce90ef055a19c2152c2a7054a4d1c33853a1a5361b2a9cfc6a1273b112c9cdc36907bd4e6641887faa72f0134113802701714e5642788190ba51fd63fa816ea72719341f8539189124e3e36086a0a71b12341cb538b86f236ea9c4c5530b654e1e2488529110213b29c2c1a7257d4e0e31d855d27061a54349882d0c5d4e0e2ae863b1a2a14629c0c6430a7613c49bfc37925f54df64208688a6f71b0427152938c86196c2de92930c5d1466299855d0a314de632c85c30c5d4dde329808304d94dd632582fd0546095a9b9c3091b954dc63129362a6df3b9c1db8ee8a6db19942f8536b9daa3bac3168ef4a6d317549b3c81b10854d9610c8ef2a6c71c1437053619c423b741638f3aa6bf1184341535d80d6019c2a6852ca6b74b342c453598a1a3cba9abc2b906994d5680886fca6a71fac24f53518ab2108a6cecda91b3a055c66f534f8d5644da9a6c6f304d94d2e03280670aae042c0c4534180ca019c9a053498d5e1b1a894c54f22514d1e403873aa68b151489b53438d5e44de3519136a683154c0ef8186a67f1e4c42886caa67b13d499dc48309414ce603580670a924cd299bc025002e043a99ac48b0a5d4cce2ad851a8be717cc35053318f2a1c5c3414845908a1e52996c26d01524cb2997c5bd0ba94cb604e82bca6574a8431849af8f2a1c5c343499d933a190c31e89ae933b265c31d899ca653099c15c532788fa108a992c55d0a3546ee03580672375454e01a805922a620f298ec025014e049a98dc0a9013a0ae298cc7170f294b069608792a6234c4424f530d8d464a3a985c28d03f2089a984d0e1022d4c161438f70a5ef010c04452ad889a400292cc6410cca204c4388f0ea40f07f435051838d4207f417c51418fee44d64068588a14b0184138873a9ee307cc1134f6586ba12241ca4f258bde0e9a78ec54b04b53c4603184350f893c3e35886fc9db7035c76cc1a70171396e19e82b69c5f035c713c1a90171388e14282b89c3f110423c4e1d8f5a1c9c1f7924b070209148c14e13805a4a24803810e9237190c48d4dfd8b7a409a6fbc5d71ba740943634dcb85fa0caa6e4c49309b60d943504dc780964bda6e2c4912559370e2a98509091242926ddc5bd0ba5361602492009a634afc05c806705f12556696892506f22552696c37b06ea24d2692c3eb07d2338a11cc23905dd33ce351900b05fa44d265ec2fd055240ca430c6850fe71c5c42a45d98fce20ba11cccbd0d72069c0f581e30a1a1b0c2bb82f9027a05cc0ba814b028e471c18f80b70526)))) (q (q (ReplayFast.packedGroup 6 0x22346868ec51e1637a41dd83b7077a37c46b18f2b1f3241342db4f2b87760edc1de8df11e16391605880af013e4cec23c4df1a7fa3f1c2c98fc09ac737a46868ec51e1637c41de83b7016202bc04f804d0096008437a8fb71f8e391477f8f550b3a3ebc06382731d7611e47de819107ce194c20b84330486358c7ec8f2a9be30ef41dd804d1e2a08bc7b44de9911a34347628f0b009e37a47b083c51be13d860278d9f1fae0f049e38fb49bd33b140278f611bd222327dbc0b1013e4fa27b0c3c31a1a22347628f610b263c2c05880af013e013c23c8fb71fba495c99dd05505713f76027804d045e3bea7ecc03526753ede04f80b108f234344468ec51ec2164c78584110de93d8678580b1013e013c7ee83c3078a3edc7ec93fb27f13c2e057804f0e0e3c2c8de94010b363d82a00c04f27a63d741e28f5ea37b1c1c05783bb077a3fc42cd93d31ed13fc68de8ff09e17013478583bb077a08bc78c859b1e293c2e027804d045e3c2c2cd8de6a7ff1c6c89953c7a7fa3eb437a85e3278d3eb601180151f594ff60118015096e4f362a88394a78f4f349e38620a7f7008c00a840f096e0e529fcc6f527d3104423c533b849240224afc4b527d212d49fb494f92aa253c1bb895e9e1314d499d4ec59a1a223478485091d893ebe058809f080211e2762c3b707820db4058809f009e012c7d785950b4e167c2d28e4f1d8a04bc44a86f506f211e432788a29f5f013c16089aa9f0b013c1dd88af1f253c26686888d1f0a165c2ca804f004600547848faf27ce3e029fbc023002a0e643278394a3ab3a9c1dd8ea29d733adc1dd8eb89f5f12d47d6c3991f5a0e5275ecfc30b4e3af27d6c64f27d13e160278f8505823e427c2c3bb1f5e167c2d285091f093d5e7d6923b1ead3e16058809f23aa3f2c7c286dd0dea4f8e23c864f0c5547560118015073247541ca4faf9f863fd425a88ae9e130b044464df185823e326f7c2c71f5d37a61608f8e9bcf013c0268f09078a3c1a6cfcfdb078a3f7a446c88d1a1b34346f3488d911a013c6cf8ded078a0f04027804b1b1e37c46f785991b5a04bc6f98dd70dba22cc89488950ace368e44c91330a6a213c3f284a69b3f013c4468df1277a16546f783c31bc2013c0258d8f0b2a37bc099859d1b5a008c00a91290ace0e546d184131b3e060c9fb8ce4911b02c404f83bb077a22346fd8df91bfe165423e488d9a1a22346f3c057113d22361db83bd077622326d1c0b1015a027c00f8151239e4972446d129111a22bc6f4488da252159c44688af1bc922360258023002a166c2ca859d1bce36546d793e3072a04bc209888d19d6060c6d193f782ae220a9fad129115d34362bb8d0ca7e71ef48839071221a002408c53f18b7a18f42ea53ef8d9622ca9f6c69f0d3613a29f4c01f002a4f86816810e9f4f02bc04f862b0ca20ae2686cfa7058234329e6c6bd25a93e9e0be80b1013e3e9c30dc47d1bf1185e30d869b0c2d3e9e0be80b1013e013c7d3847d1bd946662aa92c69f4f05f408983b7277a489c6f24e1d815a027c0f54d0d82fa02c404f8d0d08fa3762686c17d1c3a05f4058809f1a1a013c0be80b1013e0ef423e8f8c9cc73e8c1de8f929c3b044c0278511096a4ef44d54d0d88fa3e624d5cf8d13330edc7c048af804600548cc417d8226013c1dd817d078a4f9c7c788af22e6375a457c3bb009e05f40258e35025622ba08ac15b0229256e4ad8e6302b234724adc15b02aa34320bec3c1078a0eec22f84670226013c02588af135605f49e691731c7e04bc75b417d822602b404f81e503d605f41a0895b1331365e7d388671ce9256e37a864f12b526ae45783c1078a0eec2338113015a027c027804b1b2e26cc0f281eb068238740958e4d1ca226ac71f4e1d877622bc02583c51b2e26cc056809f03d60d040f283c108ce044c0278e1d1be637bc4d5c5111356155c2f186f49b2f04d40978d969367013c0258e0b025636b24d5c113015a027c0f281eb0aae0d044ccc6f50c7226ac4d989990b7a4e5436552ed8912155497653d78d561bea8fec2c704fe43f28aac5250ae943a63298083084d3f9688783a89d5f0d5c1e84d2d832e43a2446c0ad003e40b40a8487f8a921bd239bc0ad013e07ac67b411580e647f407e41139a5a22340898fe50dba0454057809f009e01341dd8ee9057a4f0208ac89127a202b4089809f03d622347f286dd1a5a013c026804b10fe4f5c4788ea31d12381c21682c70192045474f91551d5e0a0439b4fe5822622342778d2d1fca142c9e893ed27d224c49eb892b27d6202c80893e121514fa6056809f03d64fa29f6c0ad013e07ac9f488f0a7d714ec2c453e9809e012c1dd8e51025e3b1a9e5c64b0bad44d61e08e3e8227044c7f2cd2d1fca2242089d3d10225387602783bb0782378267bc04b1ce1260e2999118822722342858d2d1cba4f2c4c1888d0dba13bc011801507324fa4498892b126a23c443f80c9015e027c027804b002a008410c821504260144117894708ba190c89a8373022638d471083a705721edc1328e1d19ed044e08a811321e144d629d8e3325f604bc89a53e9809e4f9e1dd83c11ef94f2e4468e5d0dba34b49f3804d0e0a008c00a8ee707324f2c1ca53e7819202b404f804f009a012c1e080391c223ba4097812b085a0d447448db5074207940bd87b902a6) (q (ReplayFast.packedGroup 6 0x3a340f88279017a01740118015046a1dfc3c080130e5e20f41f3836f1d8e470c75b461b88b2013c026822f1d191166027804d0096186c22c8d2919f606447cc8e1499f7013c0268cfb094604d40628037009e013402583c11ad207443b587431ad608bc70a8efb1aba3c326b5c04f00963d447b18e251abb22bc070849b01f9354e027804d1ec134a6251804f01ea02bc04f8d291aa6357472793e70aa649748b59279227935766a98d69078a0f046948459094604d406280371aba03840c890dc9ad315dc9624d5d809e012c01180151c7e393472886dd27aa36f26a9c4590c36128c027804d00963e347838e4b01c24f4c19083311bde452a694c459094604d444144598c36128c027815302b611646b49115009e013467dcfbd1e0d1166251815b02a6013c04f804d009600541e083c508b238d470a8cfb1c7e3934728808708321b746de8f9888b3007c0a980ad09460f04733815102b6186c09a804f013e013400a80e1032211646f38ee91a523bec786808708124814027804d1e0a018c73686dd1b7a3b7c76b82712585116625180ad02a6007c1e08e6702a20f140ad804f08b2354c6ae8d6d1ad61b747368dbd045e3512736c023002a152c4c4c4b10729116e2a5842288b3128c88a8459013e005404383c1009e10247d644599cde027c00a8087010a194c056801f02a2152c1e2804f0dea39d4736842f08b210ac22d8fd31fa2165c4c44e7580c608bc7ad4e6f809e09cc13f82791e960bc47914e6d813e005404282450322038409a80c5009e43bc87d877d045e084c90282351e45399e0aa8153009e027c026801512b6399c7378e75010e106420d933b045e39b2727c61b094604d40278f8d258a227a6cbc72900e1186e73e81910096013c0ca8e4f094604d407a93bd2082164c30d8d970316220a73ec0b1013e39f423e50e58e96038442d8213002539f625193290ed64f0409a804f009a012c73e8e1501c2439273ece7d026a03d4058809f045e36e44418479015e027c027898508260ae492b4db98b3e36e29e0c4a3026a03d492e861b11054ca62bb84a3026a03140e8861b815a054c00f804f094639f44ad81510a8e056c6a993291f6e35741e18d6b1ada165436e861aa653410437a85a51b8d39f60aa8153015a027c00f8015010e154420984031cfa49340a84e7d809e39d46dc83c31cf94b162c0817c9f17056c7c55205813e005412f80849f5f01840f8870a9f1702fc0394f7d804600542a793cc9e57056c9024115807602fc08a4ded8bd61a7c25f4de18a2215546ebc489097d36e62d286f51b2f02c404f841708f1257e027804d0d7a186230dc6ef0de6375c2d944a39e56013c026895f09460f0430d8ee91b723c1c78686dd277a365c2d28dd70de9186e795861b1bc237b4793c5a50b3e1bd26f6d3bd1bc3128c1e0895f009e3e341608dec9b2f007c00a84b3021e154c288488d8d7a13b230dcd97094600e41e0895f0c363cac44680b1015e027c027804b004226ac71a8faf1bb2067c23c8f8b1d460f9c3298417086a03141218d531e4e09e4804824905723cfa6cbc95f1b2e02bc04f804f045e4ca47b14d979e56128c1e0895f0dba3e9c6cb8dd78162027c9f14d97809e3ef2251c95f0c363cac446804f1efa37846eb8fb90dba365c2518eb70b4216a437a804f009a3bec7d38fad845e3d42251c04f1f6610bc0258e3f025e128a6cbc04f1f6610bc064804b1c7e365c75c8581025e227a6cbc04f009a3bec0258e3f015a027c0f581e5066605cc6cb4dd78162027c6eb847c9f0b17142f54dd78c36257c027804b1c7e3cac2d38eb7025e11547be84ef1f720f1c36e87c111662154365495f80ae0eec1db888d0c363cac058809f009e375c4af89ab08fa10e4251495f911a3cac30d83b70776375c21c80b1013e128c23e8de50c360edc1dd80b1013e223479584391bae128c23e8fc50ab6257c83744a3833e13bc2bb850d0a1222cc44a86cb109e1f942518485090604642b288090ea1257e92284ef009e013402586bd09da186425686dd12be3eb44594dd7809638cc1608d8c92bf13bc44a92450d7a128c24086a08c373cac058809f004600544af861b072a12d496283bb1bf2269423b461b9bae0b0430d4df38e2e1ea434286e906511ce635e87388c373cac6f9861b0aa24f047c28df8a7834fd430d52c59e5647b46eb4dcd845e33726decfa72675186e6f98dd71e56186c9de86dd1b7a37347d392c5267748c49e952c5896241826dec04d045e36f230dc0b1013e186a6f9c3bb12bf375c795895f009e47b46f94da386624f4a4afcf2b111a156c011801f002a12d41ca895f021e1bc46e28dd71e5612d400a8023072a257c36d836d09de015c6d15245809e012c34f869b09d93f7632f83091e1d368e44a8da311653eb635592c49baf375c7d68f2b0162027c23e8f859f6e49126ecc5a72779375e795804f1f0a12d46eb83bb1bb13e167ee83bb009e3e147c64fad9e56013c37884b126763eb46eb533b8046005479584b1072a103c1dd8fdd915e3e727ecc3bd07863df238cc719093d3ef61178f5c9eab08bc7aa4f99845e38927a2c22f1e893d869e08ee89e57358c4464f0b809e3b1676283bd07763e62762cf8f078a3e326f8cfb907863f7a6f4c3b7077a3f22686c3bd1a19358e2ad8dc69a1b0eec7f9488d815e) (ReplayFast.packedGroup 6 0x128c095803709de03d428893ef0912215c25f881104361632152c87d1bb202c404f82a508f90dbe2aa84be854b128c09580fd076e1b5443e80e1042202bc02685770b4a16542cf861b032203140be8f01045e0dbc152417d8aee128c09580fd076e21f427780e101ea10e40be91290ea2143444a880911661594385c70b0d95186e0268e8b1d7e186c1178e96911305d4043488382321d2483280fe8dab084443e91ed0da921ee29a8483093d163627780e1113e14442c6849b0b1e22240be46d5894604ac43e88830a16084443e88830daa21ec4ad836d09de013c02588950a1a227c089853b0ab613b4240849f0fca20342c74883910621f428893f71efa21ec4ad8f270dea16a4765488390f6256c43e84ef0962234c44f93ef10ae20442c6858f0ab614fc29988831b8a226243dc87d09460384094819110f615dc4528511093604643a49065006e03fa452c87b0aee128c094887d0422008c00a86db0a160e549fb86f5081e086a43dc4a3025221f444f850d094604a444f819106da21f427780e101fa008c00a88b311a60e6444a81190ea22024452887b0d8a10e42b2870b909e14d4241870a914b1aa435693c5114921ee43e84a3025222cc43d819109de038407e86c5109a404437f86fb08760a0c06290e691a7234c251495b877603f2489c3411c39234e07a9128918f4b3c28d48c1a59a163a457c52502a1216e0c8885a8f0308d43c090a48e330cc418f461b816202bc04f86dd245e3e9c23e859f24610a960c880e1054a1d2c3b581d103a6056c190922f1a850dbe2bb8191018a027c00a861b054a1d2c3b581d102a6105404242a582fa493c7ab421b81fa0eec43e84a301c2086c258836f1096008c00a839507ce00dc3a487291f1622bc6bd421b8a6203f41dd83b710fa13bc10884a3015a007c7e286dd043615642a5855502a239e4152815511a6230436584830e311c2e3f2849e843703f41db83bb009a3bf40c880c50a62128c01b80e10162008c463854d07ba3eec031843306ae212c87387490ea21c2c3df821b0751231e43e821101fa0edc1dd8fc50dba013477e80c509de128c04f8015010e358402e815b118e234c36588571022161c21c91fd045e3ea46d18f5291ef165c37a487d90fa164e07e83bb077a0edc2c98fc11efa013478a8211015e358c47b85b7122641347b44913809a08bc78a48f781fa08bc8de459390fa03f46b188f70b26166c1db83bd009a244c43e8d6311ee3edc82048f781fa0ef41db8fc71f6e3df493c88f692273bfc7228f5491ef03f41dd83bd015e013478c822f1fe121f6058809f08fa128c07e83bb076e0ef407a8d0d1f8222bc025804f09d602c4056887c911314fc8fd874890fb4c042ba485b8196439a108c4a3042204ac42d80fd00960ef471c485b894603d41088cf701fa012c1dd8dd91f351d0e18293fe8c3702c404f91ce84230154108436f8046005420c8988842303f41dd804f009a005401082111e1626ac7768f9d045e3d0c45785e709620834133921d0de9084607e83b7077a02c4057809f009a08447c18ee7045e3cf415c922f04ce11f42cf9278842302c404f8023002a3edc10885e7072e103c37a907b08f90846058809f04223e5c15dc3fd08f1084607e84a3009a3bcc1178f47009638ec070804f1cc600dc031843306ae08443a48dd91d5a216c0c890e5042a4432108c04b1c76013477980af013e1c2c7d7821304223ca487d82590322067415a8ead066e3dea0bec19f023103f6058809f009e03f41b7861b02fa4f9c8ba8f8c82fb0dbc251804b009e38d409580e101fa186c6ec8f8d019205f42cc8f91033e10bc43e85a90b421d0c79f833705761bd23a1c04f0e8505f61b78d5306de128c025804f1c6a04ac07080fd0c3637647c680c902fa3e440cf842f10fa02bc04f922a90fb012c0278e35009a3ba416e8f7904fe0b1c43e90fa82fb0dbc02780fd009638d430d8dd91f1a13bc0268ee90ab6044c0be898d1112244c18282c705ba23da489c04f1e7e06e47bc833712260cb489d86ca9113013c1b78743809a08bc774461b809e0dbc07e87431d890dbe07e804f0c3622244ad89b31ebe0f141b78f5c9367256c44480fd06de08bc6f3436f9f6e0dba4adc88901fa47b430d804f009a228e786822f1ec5222607e804f111237c46ec872e911303f425180f5015a027c027888908b2228c83081e50aae375a451c04f01fa222422c85a10b521bd402784a301fa222422c86dd12b604ac45980f5002a008489488952266213c2f2881911460832454c2a905fa0cba451c6390ca2228c9c588a892b7013c02591351c9522266ec8743a77a16746e3472f9f720f047ed42bb815e027c01180150576194c32883968c3702bc826445988b20f141e18fb288b33ed41e08fd686df02c404f904308f903f6251804f08b23a8c30d8e9901fa0994057809f057103f602780f5136600dc68e80bd06de03f43958071048a013c0258e0b009a3a34057809f056a0b9c1988889058e3ac207ec36f009e012c70580e1009a3a3407a89b3006e1d0c3a580fd249e126c7588ec7115e48ec75b83c11d810dbe0278d1d0096382c070804d1d1a03d44d98037015e027c4ad872f1d62067413f82c7249e1d3c3cd830f06420ad4122825906de3a4a397c0af013e013c19882f11d2645741b7c04d009e))) (q (ReplayFast.packedGroup 6 0x4fd60688084a7df0be49618150a7d3190457353e38d721a829eac233239d4f3635d82eb05bd4f1e2a0879494e314ec53853c58b761ab481353c1a7ba470a460c1cd11814ef635f82e2a76f1ea48a653118d4e4c429d6c29105e54ea674086fca70718f49c1539981b60ad29cac81b1ad14e2e9c5864b0c922c329c5cb330c9a31329c1c6410c7e2c2212ad02104a94dee07e88f095374dec9c18a9b0a7a2aa29c1c53f0a8a30aa9bdc5410a76150c54f53798082021a9acc1c722f94cf6184832aa04b4094365532986d2173a971c4550b594b6624c814f0a554b3e21f83dea59b0d8422383dea593054417c52c586122da2961c31d05e54a962de863d20d21752950c36701e241ac1f252478142491a712ce2509d54a7e21f847ca5071adc30e527f838e0704521527b87ca10fc2134f8b9f1629fa932c4fd0a02285292bc0b5063d49560e389caa4a3303c2808a18a48f0544052802d07c948ae0e0921ca44b15541c692a4929703f44a5490781fa241a90ec3091f71481607e8940a407190c99f51fd8c764b728fdc13d030d47de2338682a3db0c1437f51d3892600c28e7c63d24f5470e35983090df946f61b483e4a32b156442788570fca204494f51918a1a457635c84e2a2ab1fac40f4e759cea1a3434786352732147a73ac85f25ba426473a509b8d5613cc93f909aa2974b8c439514989e613dc607513b8d3e1a6c2715135835603b40a8513181b211f272ac6ab1caa20ba2ecc5d90941443e9d283e49f0b187c7c25105a1b243d64208682a1e71ac432f86faa1d331ec32f8c74a1cb196c3328c1e98ef196c3328c76a1bb1ae49d2509b89061462849c03120f712543505061890649d484d849ea0b3125409192eaa05f033c8bd4ff18c7a2f1a7ebc5c50d6e44c27e8c0b303d511fe23f86ca8e371c6c36246378b86199431b4fc79a3a308a7e1c65b21953ef602484269f7718cc32d883110ea1bf27dcd29b20153d8e35983091ec53ede32f8f0e9f6b068c05c4fb3838e23027d7c6430dd93eb62de8f969f534a442ea4fa789e213cc6124f9b8c6618ec9504f9986f237da7cbc6ab204d3e4614282bc9f17070c50148bd81fa22f27bed2850c653dee07e892a9eb71a947ad4f7988ce1a227b4c1c702d93d8e10c82c89ec3068c0f44f5b8c7a3d6a7afc82b0c653d6e2de92dc9eaf02fc9014f55832a45227a5c19921e5164e21c85929e8703248c84f2b81824b62792c05d27593c8e06291d290c7067c4314a69819229a26b4c63d1ad11cbe22a872e9be3035c9234de99bd237c278ac53526793c3632d93829e17066c9d44f078c7a4e2a68ac63b1a293c1621d8f249e03030c8fb4edb85123b6a77fc03b24c93bf629992c89df719149414edf81864892434c0cd10d13b5e29990588a5b15342964e4d8a9239324d5c0491355234e21588d28d2f06bc34b4ec5835e22ba489c5a912253af601d8f8a9d6f15648744eb18516413274cc63d1b753a4e31d93789d1b0c248544dc58a9a3712745c0ed24a120f605e883c9cf31a8c817487d8bee21f2737c70326b1148e0d7852284c710341318e6f1cf2022273ec3e107be122c1ad84be9cf3006c00e8243016e0f7a73ac6950a3d14b60a5852c9cdf028c0528243005e0f7a736c451052202e2733c8eb0ca22652731c05f00c61204245851f12d9395642886c69c9f077c9c44e4d8296256a723c1f304493916287893706f624b271ad02104a538a628786e29c4b4dec8e84e1d8f0e094a70bd0d910821a12115c28704551cce3998001001a366a70ac0e7003200b41cc9199072d382e0f982289c131f146f7c00d0741379e32185d29bb31a243f986ca9b7b438402c4239866608e26dcc0d50115368e22591aa9b3f11440da85749adb07c492a4d6b9f2e3e943168f289ad30dec6dd4d639632191c63d4d61938226f427b89ce9abb153c25d4d53945a14e44e04d2981b6035c2d7472f87761cba68ec65f0cb63072686c6bf0b8a184a67dc2f904b2420a67ccd0d1b3d33de63c837b18a126ce9b38684935709642f3898983ea08324adc48b0a5523ee350917111ef173401848d386a60fa41e848b38bf64eda452c1f92125227e2f38049041a18ac13086d71e4e1bd420784749133069406891048d2f11248aa467581da1dd2339c673016e19d2164c65f0dfa21cc3c8882705921a5c2f848958b76246c32f88fa90fb1a6c34f90c3050e089a404c75502851b5602180848c370efc1f7803d018610b41a893bb0f72441c3d787dd06fe13d4235459380be066c88793ba8b1b0d44216924b21ea1caa152c1e524f2078a10dc6490ba5084635685bb272a1b1a0bec649204d03f6058809f009603f40be8211077a0eec72a847d0b2608460be821101fa0a94058809f08fa0eec025821b23da395a251c55903150a960be80fd09460a941db80370b3e16542d285a70aee012c058809f0dea36e47db8e091c8e33e40628135032a465479542a581fa05f410d8f7d009608441dd8e570dba05f407e804b0776395c10882a51b7a38a2152c17d009603f41dd804d045e385a10dc04b076e0eec721417d81fa013c43e86d5076e0eec152821b0b1a3ae42cc8ebd033e05f22c6c21b10fa084407e83b707761b541528fc50dba013477e8191045e05f47a98fc31f4e164447b421b90fa084407e83b707761b541528fc50dba) (q (ReplayFast.packedGroup 6 0x2ecc61586a305fa3e6c6354519879652841c893fb1cba230428c8ca71796311c6078b2d22920dd4a4d48c18d4e2ffc58f8bbd1182321a28cc6a7079652841c893fb1cba146458286a706ea2c1c27b870a960f2cc45e782fd1f3632a2582cc4b174e2c1c460c6ab09ee4a3a28cc6a718a50f2e1c893fb1cba0f2c61888c10a322c645fc8bb728a631f228cc5190f820f3ca6a47c19e1a31fc27e83cd8d962144a1243cb87224fec72e86a707963e9c1e68c9928ca2f04a008b24879b3e9c2ae94d7109e1b2c61294c918a90f2e1c893fb1cba30a4a3286a70416500c27883cb174a3104a008b04879713c40a9837508be426c365884f10aa213442b87d10fca43643e0901110220fc41fd849f094e3c3c1e3858f079a0f2c242803b026a0ea407d90650f71426e3538f45165225f45e282fd0b92217c988882b0902496435086bd192930a61c893fb1cba1a9c2ae8c2909e25324a6b884f0d9651b484d54d78fee4c36992813d2105426e5888baf05fa4d6c0e68a2a985330a45f78b9115e21aac279864105fa4c32614c3cf213523066318bb118522c4c35182fd118153565d18c351606514e35194528a332e4c5f08af317fa0f3c17e86a30a31534686c90111e1d500e3538c0915ea500c5ca545385fa514a922c2fd29a1426e786909b184d397672e92450e0a0bb416190830bca05e437a54d385522112629cc53181e2e5c5f28af718220bf47cd54d18cb60aa44d754cfa132146a72ece5d2489532e0e6935aa48b082c8418145028e3d14922903100424f44a6554cd879e3c345fd524589264912a65cf4500624904057831f05e5491635c92450d4153261ba845f09e2428e851887aa98f1fe43f3887a91832fc4516845f1181531632d91c292af0be44ab82f4a9870aac3424823904620faa60c2a7160d52fe2a08c48a97b0a8c34254bb85464f7aa5cd08d0d0952de0f98618a11b210441f90d920221bec3808691211952d6420883f21b240443198e8128a952ce377834ca963196c35986faa95f11241ef54ad8ab63712a55c1f528f5496692c86650b864232a52c1cd065d4fee9fd94a48fab120c1e784f106ea117c24f83f10faa1fa2a54c2a9065d30c6618864d0c7e2c62618cc310c822c0a80bc483202d02260c2818901a20222a53c01b005e0e52a52d4a50a7a14cc61454a5985614dc62c54a38b8a4a1aa32d4650c7e1904582532589064c92a50d4a10c7e190458354a1988e193459645c98b92171ca42549fa8de204aa4ad495264d527627984f709f6284a6b1cd630c76190458d549b85fa501aa4cd07d09c54b9629a92e4a92f196c8fb549589ea13e460954938cb60a9ca2e42c98d660b22922c147028a052c03385c90b8e41ac9229484a923474481e548f8a7614d4643548985460ca2993ca4b143a13c451b52f780ca01ac04e80ab264d224607e8890a0c314d48305241a91252127a2c067004e50e2489cf451ddd0e468b4839107120e2c2ab810b058649042f482030dea4bdca428913258d52362e186590c6145a62ab848922d149162ba9244a9170f3c28c5489815e090aa3fd47f05ea069c0c2548780ce01a417b54858062520e0a39438a5ef49040c5818525ee051c04f8030a483019c920548183d6061aa3fc185031203440f5527ba4f61092a3ecb2d17960aa4194547b850a090aa3cc35b07bd51de32d93d6a8eb17243505473879e3c32629cc530c7e190431d8b0e918313fc460547188c6117c6114f0f8b8619948468f0ea8df51bc64b8641164d51be31d864716495146a2886410c762d02a36d46d0c7e1904588546d967e193462a546b8d260c14318901727ef08cc9fb54698c3e1b92a33c6410c762b62a32cb250c9a30f29eed3dd0df9518e2e485c527713e6e1e785371f361e5442f823310624044179830528a9518631d8641165d517e32d884f109a436480886330a2a4f5aa2ec8612265516e244850b0971516632f8682a86b06d417a45198a66217c84c87951062157477e8519027a1a543498635223208cca1a5457827a147aa2ac65b0c5e1a4437e545389fa4cfaa28ccb90c8e2cfaa26c53b0a66317a629d44d18a6193459e544f86b60f8aa26c6450c8e2c328aec48922b9512ea2586470c862ccaa25ccaf0c962cf2a24c03f01093da629f8f68a88f14f42998c38a2bb142c8ae544596fa0c245e254438d7e17343505441991e14cc650543f81a60212a1ed43d190e14e4563543d8a6614fc55e543b914a0bca9f7d3ef01d20be2a1cc2f905ea0a3c12154378a6614f45d25435860a0bdaa19c13d05f150c625c836d1ba550be1ad942d808e0e5a9f4c6a3267d487635e86a0a16f18f49f450b38ec642da2c1c31b05e515e6184857b0b0615e4858d0b3065515ee184900b243a21342bd90b0a8571afc47d54298a92122ca13c049008a12faa12c55d0ff221cc77e9423a17a508609e92baa83f0c24819541d854640caa0dc6bb0d412aa6589853316292a9e55385330a722aa2553cc590a7e2a9a6e9c63d1ba636eaa0ccdbb26a74d4c40f54178aa64b22a06c5432819505617e921ca8270dec1bc8beaa82314d429d8c82a81f0dec988540d8a6a14ec55a540b80920e62a04c13d04660be2a03c483262150161bd92faa80713cca00c6ab251f0bf494753fd85fa21929fdc5350a8214ec61b53f98d824e929fbc13d05ed) (ReplayFast.packedGroup 6 0xbf4a5089dc934f1574353881315c221c44d352d3962e28c463782a925a551aea298b211476316c17e81cd0d4e5302986d44b17a62efc32d855d211a47dc5cc45d9a3061564125944b0bb214642ae853321564c344f08aed29422c6a986c24b289642ac8c185d90a32157429986a5261a2f6c52b83cd18f5502627a935aa61b092ca2590ab2306176428c85330d4a502464387fd261a0f2c51a54098496512c85591830bb214645048bb909ea14cca2593fc8a3342aca308518a76f14cc352881310be21c484c882b0aba16f432d870128d61bea2ecc5d904961564a25918321562bd4299855d276e5084a0489df2943073427a93eb101a51963f287f71e2a4c9407a813d28fd5026125944b0bb242ac8c18af50aba4edca1085330d4a16f432d8ae1211a1a14191870110e21fdc86c9325281218c2a10cb1927ef196c84694c2a76f14cc352855905fa204c42f87a1213252a40dc81cd276e519499253b78a6628cca108f0c95eb4fdc5898b250cb64edc57a53f78d4a0bf415493f70a76204c3d088412952073451e865b0d094fde1548a2d18be4b4e0e6865b0d0a405e17e94a110912b862ae85331026217c438909910561c049928631060a4fda2ecc24b0ab2512c35c918321564b4c4e88ae315d62b8427a85330aba196c2ec813d202e1fe4a66c81b265d4b4e125944b2156460ca6485330aba314ca668a0709ea4b4c5ce54cd8496512c85591832992157462985330d4a196ca66881310be21c484c8c290e0153368c1824b289653242ae94cb8cb642347d4c5bd0d0a091c7d4946c98a7314c5db54c9978216f49b4c65b26d213c22ecd47f05f241a407a823309021764a36542187920aa417e86a50dda1e3c12b806d10721e5440e8e990c5a0db4a1085c8a98f0bf4a525465827a0be40c3823300da5192a60c8130f4252a2a5cc12b1c55512ea25863b0c8218f459a54a18f5252a2a4dc14700ce042c47d84bea92f14ec554546d8b7a18c28c1c14b0d721244834d183287136ee8348dbaa8cb0bf471ac2a91c69518629d853318c1514e29d853318b5465e8cb8688a8a30aa48028c5798ae0ca2969c46725a5508622a841ea807086478b53fd97aa2e7c5e193d586f2120ca0c53b788ce4e0487a528f89ea4a3a581d44d16054e561558b3ca727170c35a8659271708642f853838f421e1c1275335977e0bf45905155894a45546dd528fa98e405a92cc55702964cd2864d3950f2541861e7837b10f641843f4813d10624f5417c4fa7a2e20e5a7bcd383271539a635292a49cbb45542eb4b0398de2edc58c8e5d1465287e50f8ba3160630b472ec6a507950fc623083f09bb3156c9ff424b91d2092a6b1cbdb08c62eaa643c64127f9316627f8bfc98af1c5c3d24c498d4e14ec99f4c4785461bb4819878f17ff0c14734824e935f0aac6ec45198a321a9c630497d816a11ea4bbc2ab15b9259e28087c08f1303d436445c985520bf44d74519964e28fc1e58bc2893f1a1442094d1107d0f3617e84f529950f2e17e81cd276e1bb21c8c44907c1092e1c88e5d04960f341e58c8318be30145928fa70d561b1442a8717192e51bc2e443cb879a092c1e583910d56127c6078c69165a14d424184f70d9649f442787890fca21ec250837501ea311c161855923460d0419a818b12ce0bcc0368647054e08cc128449f8d5614cc2ae8b0517f2432463d43cd849639741c88c7d184a326428c8ca684970f341258391093e2ffc58f8c590c8213dc36588550e2e321432d84f1854e1a1224fc39109e2127a2e4c2a71ef113c6a3784fd0d96213c42a884d21b21c5c8088f0f292e082c7a289771926172492c449f95ea2fc432084f3180e1b2c32d82a710c1092e1e68e5d04163d144be85c9251e321c604839118c62ca46208c9b08be0dd4278853b0d4e190432d82a723ee4c8442087d10fca43641fd849f04961a543184c3189261a82615c43f07c11f06231870b854e37621e6ce5d072230c41e6864f0e1651843e08b15292631aa583c65b28b91f063e094610ab21aac27b927d0ff2210c4b3865b21961a0c362830508aa213c17a87e5027a21ec460927492cf015c52447c1a8c22bdca498c108e17193c2ac86ab0a6615745828d630e1613f48648967160e1f0436583c910ae20442c384550bce1072385caf318a62fea1e6c39127f60f34a50870b162a30ac1e78c5718d51c2ea5086ab272613dc93e884309ee31241ba870a9893312432d94c10d094e4ea508be515ee0f3c6088c578cb60a9ca5a8684879b1aac1c8855d160a315c86484fd18660f3c1e64c5787222c14a668be0986339741058f451862315c4c685c9251f2c1c31492598d7a40d4350509b892640c262bd4510722157462b851918fe119c7afc65b211a1a0a62bd451184e2c04629c65b054e52e2618ce5d07224feca368c3118962cc46098c6d06ea1a9c65483cf08c2196c7cd94b527261a1c3e782471ebd30c61c88c31186a2ff41e787c0986351b461894d7101930c62ae8c3109e21f542c3846718ad30c65f79473184d0f2e72e83cb0e12468a614d42126492c1e3279083028e082c7a285c90bd60e1c8184b058aba14ec35584f324fa1fe44399423264923061e4836d08391466278855d0a76420c09e93250ff21fdc3f3880d10f60f042c343cb9cba0e441e594a10a3231b458a8c6918b2))))) (q (q (q (ReplayFast.packedGroup 6 0x15742ab824b091212fc1b680491d32083440b81f520ce404417986a923d91f8e252930d2106052c5948c990b7a4da464d479d80924792387cbc505fa2ca22b0c6ab090f18f489543cd89e623a45828373164a2f0432582fd18910dce31e84f3214508460df917906e6158488c83cd18be258ca268a3316de15742808e79109e213442b88510fee40444089425217a4f5c2c48587060a0c2c1868431019a0bd4877873d027a1f1c3ce851b090e0f4c23183e9042219c22b0c37322f2092c58183cda2f23eb40df4373837e052c17a83051bb237120dfc24b094a06fc6398ca106e62f5c4748c8f0aba14ec6589119170e420c09e93250ffa21dca588cb286e731cc3538cb1166e190429d82fd1026217c438882b1e1e32b41b98c8f134e196c65943738296124435e9068837f2b8425281bf194e2cc4474948f0e0232a20e5d383065106fe252930d15c21a9412581530a760f3419088e9223206fc59f88ef15b6278c59481cb09ea27742ae87e31016217c588887b1e2a1624387855906e60df407a80f70372004c0c581ef00fe08320dfcae111d214ec25281bf19322e3452c855d09ea072c3f1880b1e2a04d42c441cb8aba14ec8089099185242a20dfc4a515c214ec5bf855d210604f499287f90ff61ff440d883110ee35a474c92ff06f24d6c3808b8f0a764c942ae87f7101a13d42c481cb037e161c3fe88770d66460c2b0830b22f54d6e4fb94b114b52dfe2528ae111d214ec5bf528f8926172c90e4b7f99361c0632d8a1e879b2b8429d84a5079a2cfc57789e309ea07344748b290aba27742c48b11101a1564a32466989221a821e6c53b094a4c3435288e90cd22f7464c83cd14b119a629d84a5261a1a9433482fd190e1ff43809325027a0bd4182941c8e0314ec1e58a408cd7124c94446698a7612949868923178a282c2ae84f513ba19ac17a82f3027a08cc9928b7f0ff61fdc1bc8831101a19a4a36466b894a2f1450589dd09ea1574491853b060a4a3c09e932516fe1ff43fb837910ee203438086698b12161c32d866b0cd206fc0e5917aa51f129450589dd175e1564986947f251e1fa49aac81d265d4c36325863d167d4a3e07a8f151415460e29d855d264a44bc8544dcb8296255ca1a8dc495c3372c2528c6d11d2318c5708b7122330c441738b2f8d822cba570c55d18fa16f458e917915c20c14179823318fe436e32d94b121b618c2570c6b30aba14cc352911915c231fa6e5c4a518da2c745dd91790d4a372c6318533251d372e5dd8c7d163a45e4352814b05ea0be418282331b961e848c190d90a7a473c61a83c9092249ba969c7ab0e4d287e32586a5143e4a92851d0a30d951e061388780a51f0f2c51b5183961e2eea6e5cdcb039a28da864c6a5219145e6325863d163144ae36290a3909e3b5e40c932e994b01b49ba4c5385de0b0a5bfcbc5251e282a4d9c37b06f22fb2252c24b0dfe129412589b316fe314c76b8c6498a726cc252824b230632046528bc696ff26cc252824b16fe314c8558c6498a726cc252824b16562f1c64e918319020a8c6294fa9a6aa20fa76bc2e915e93296252824b1366327c64e865b16560aa417e86410d4e14d44224c5385fa19043538535283d2ef6184832897030c2432d93c09367092c37f90ab136612948c18ca5165a2f2c17e864b0d4a31a4a0888130f421ae45de8b8105d22cbc182947c977b2cb45e582fd061251f25d5c09b100a1592597d43b05bd26ce8c184a5049642ac37f8b2f13662c7c58a89db0a6a120c5d58af6936742ac31e86a5177a26cc5e68c6b0a6a311a4d9cbbd215639a429a865b13662eca5decbbd1ac63212597cc5315ca2cbc6b1c65b1365314e17e8bcd15c3196c5704bab8c7a0de427c9418936718f415589b3265d2cd632a86f4966700aca414b0f85fa5072586c07f09452c260359178894b092c37f84a495c31ba450fd32f26ce3ea2466c50b258d1bfe35c870505da42ac84182c3029605dc083817302f20d341a486f505123f9c1068655057200bc0528399221e107a2ecc8cd0dfd1466a3690db0e01129612591830bb2129428c8f7915c22c24a2390ab143e2c3435392d318e12c36a458bab1499287e5128c2d143e15740e686a726b52c267bc90ab28d6323228cd3350a320bf45848b3328e62cd228ccbd30a322ea2570cbd317522efc28cc3cf1e1a2f52252c4a50d4a092c2ec8f7923062b8428c90ab0aba2c3c6298a57161a522a629c6a517560bf459e89dd16352eae0e6855d0a66522c9ad84f516052c3e51485330d4a073450f935b05fa2c3a50fc4f5143d2c3617e89e095eb042c1614519a30617641258f79094a1462570c4a50bb22b848558bdb175a2ee483084f514112b868c18bc3094b092c2ec8f7923062b8485593fb15ea1574252942117562c344ef846306f6073427a94091dad2eae2ae93f6894b157435282fd276e204c3c987a110e21f9c74694a9039a289c51989f309060dec174912b09492b867bc943721562b845d58adf28e62baa5d5c55d18a64c345d58a071ac60dec27a90a2a813428443d530d8aba532c9db4ae1a9922b8a4eec4f520c117668c1824b289617644ee8bd5191a2cd42ae853305fa42ac5278c71039a1a9ca0449dd8bb2092c2ac944b230642aca29930d28d64b4c35389dd166629341e6c55d079927762ae865b134e) (ReplayFast.packedGroup 6 0x1bd40ef86a50fce115420b84a301ea12843f487eb103a20c438b88651e0e309c32d8687048e51b23f3c4830a6a004c38381df0aa6393c2db855b0986132c834813d0a361fe43fe87e710ee21ec1bc8c2729622d7a50fcc9b16fa196c50f845518123c1c5b8c81921e9287e3838e4f0ab652c4604887110323c1a28acb1d18c62dc463f865b1942115428a8a1e99431c1c727855b29623b5c43843c7a61a23a459983c7167e2f7464c82fd0a6a501c1bc8c24878f2ccc47483c68e0316bc2db856d0dde443c82e43c7a61a0f1c594853509062c821e3d30d0d4a1c0422a83c705fa327c29a848326220de49228c26993f326c60482a90cb63c1c9b38686878f2f141e38ba08e034c3435280130aa61c0417e8bd70a6a120c64393110f2a1ff41b6878b210604f493a83c9194a107a5ebcd6319352cde17e944516fa326c3598b368e032f143808bde96672eec63f8d6318f92cb617e86b306122cda3e1c2a90cb6287c596868486d71bfc0098e6f05d20daa1e3c53527a90dae1b588e9078e004c2a986b90a1a39bca258b3318aa06e40ee81d70472471c4ab82f302ea08cc0fa820d0486007402480b707ca107c22a859d09ce12043e18aeb15fa2b5c1bc83091f551f0e40f8bd70a6a1f0c64b4bd785fa1a943ca93110f160de441c8c22903f281c02b8b9c8f872f0415382fd232d0f1e1b588e9002614342a9944b1cde2ccc62a81dd03ae08e48e38bd712ae0bcc0ba823303ea08349978243003a012440b881f016e0f9420f882b0f8611542ce946d09d60e7c64e8379078d327632d8afe98ab004c73787030a1a154c62a930697af004c737944b0372077411c82f304664cbc40b882110561ea43c7946d17ae093e3758535049e0a9c5e1937316f52f5e35292a505fa196c9fe436b80261c0c2868e6f0aa60dac63d8bb716322ec41748b6e97630bf4154830927be51442ad92e286d7004c73782e906d51456596868286d723a4009850d0aa6512c15b8bb1193a2f5c17a82f306d608cc452817503ea08349978243003a012440b80b707ca107c415859d239e14547b6822f1e31327600988e916662f5c17a82f3028a049c64e836b85ea051417980130e061ae428686df0aa64c1c7a285b10b6e3dec312824b0802105c20882410946041c92084930b9637241b54c9d914a08cc09e855317620adc35c850d289605d40fa932f0486083440b80b700924264415910f083e51b42ce84e70902146c37c8f4d045e3bda5ebc0131cde1c0c2868553260e2f5c5bf8957189231562db84170582128a5d8cbb11ac63182590cb21160131260ee817304720b0a5ebc5530a1a39bc2d881dd04712e3e383855316692e1e00985530caa4c1a5bfc14528692db6a67885e966f196c15493dc965b196c846851529692cae3e387da93270c6c18e899296430de4a0c4b1782960bd41898315132527761848cbc93273d14009814b2872425401080b907b215a4296497392e614d429b8c3492e7318c2a08c4092df0de45f748c786f24f2a2bdcc7d17ba315417e940e894b041c629424b88e611c405c4013802615ec12584a51942327459586412926327a2bdc013094a092c2bd8cb112de231c299853b191625cc637496f8a022932463c013049615ec46389731916155c2528cb1132e264c0858b33091225bc25f8bd3149a01240e683cd195642fc42b88110aba16224b9c5570916052c726852f0892042c59648c784961294009857b196231bc4748b05191515ee2bd88c7049625be08582c30aae122438d84bf244a08340fa82f3274e0cd40c5841b2059231e2bd911911d2231c009824b166e25bc582855d146239e4426901128ee31c24b7c24b11d2004c51d8057180115ee463801304963d144b986eb0dce14cc4ee88e90912511c5df896f1476489435585010af61b145ba884f109a43648088f0f01ee32224eec013049623a4a29497392e612242ab824b021612fc02489dd272207dc10649dd92e6042c4ee4973918e004c12588e912e62c5c32093e909e614045184b17962e2c14590497392e64cd417e8b05162d2cde5b68b0516e925ce5da8b05177d231e00984a50496420c0a59441191e04f459b86410aba231c5eb9119170e1acc60d8cb30cb625ca463c55d05fa29440e683cb05460cbc34788c6965b155c25f8189081239f247bc6bd0d4206fe2e588f68027004c0df8b8f0aae2dfc596810b2266213c40c93cb06da375a614d44300612e3e0df86ab00262dfc6348a4709f61b1442787e511d2320c43d8379181d2dfe0df898d8d560d52380c5350e011f8e35783548eff0e1425f471b891212fc2e0c049072e11a6017820c837f06fc84184a50026329c986810b0aae16f44c68489097e0db402485d3102e40444158f0f19461af4a4d43cd8d7a23ea1bec483109e21343fb90112846146a1b9c23321b251b21aac5bd0c7a409a128c6ab0e35084681285d481ef4a24a21948480271f8c0df8211079a2c14474911906e62c9451e8b791cf2213c42a87170fca1e1c325897509e614ec355815325f6409c1aa837b06fa1a542e084a101ee325c009870b054e1a14234872b0efe198c039823b04a11f8e125810b0aae1f8c355944b091212fc1b68df6966312fc581c36d0bad2b8617e94ba93bb0b0c25282ee901713bc96347e3821612943f1880b134f296402b8c249017)) (q (ReplayFast.packedGroup 6 0x15046254e3f834607aa71ec09d014e5202659c06b1965388e0a381010311383629d858e9bef035c0f54149820205240c44ddd89224e3a15ac0b7056925f6050897c9b770c1480a4daf809217aa6cac0b321d50ad605282b49ad300f47804ccda1323bf2659c35b006132ae6558daf025e3652658c0e1023132ae09581351c1932a61b383dc994f4e3c64fcb332135327617e9488990f0a4c1134c7f889a0ec263ec22f1e3531661ed841c98ab3d4c1db8f5c8dff153424c81490dfe52bc29746ff8a9a1bfc29583df029241aa081c103028e51fa56dcadb1bb93126818810105852f7617180ef0d412f5e26184cb20cd2ec60808030971b010c8c64b7f816a0ec25b6c4d3169b131c3504b3f888611da59bcf4f045e3be2507cb37141e14045f94b3789f613cc5094237850208da59ad495264e316463647d58c7e1f52599c6c120f52c867a38b1d845e3bca58dc557200e00c408184ba962f020c9a84adb825638f24c6c553260d23a607586a08f8738841638edc8f1f187c35b86188e03156492946ff8a9a14a22e4c1eb03051456666932087af452c9eb42478626483a0e4c55324f103de07b9119048e03dc0e480130aa613bc38381df0b6216dc2ad801303be11cc38387430696090671182f28393091c27780f718fe072437f8b4c8393004c2a9824709de03dc38381df0b620dac2db944b0ab6115463f86ff0a2a3d7c3c740f7848e13bc12081c911d23d140098553225212243609391021212e483492d501ee0e1459a424f8d56374a0e4d44b048e09042e481c916322b6c12741c9848e1724a2583d7002615dc1f381c909f623a43528a07147a0bf497241c998f62edc15482fd12c628cc281913328ba215442c86610cc61c5c3d49005295207240de90488b9326341eb4323864640521ebc2412896091c127c4ef00260f5c1278b1d13c613e4580424f89de004c1eb8b4d09de004c1eb8b330f861e3c474801307ae1a9432d8b170372093c22a8c9f0a6a1722127c2fd0d8223a400983d70d4a154c3808bd70b5e01e42ad8b7f0ada0dcc09e824e962f0aa417e86a5065e1e84409853517ad1f0e5d084f9141507b60f6905c87af1c0c85d41ed83da0f5c3bb424184821b0c2bd87c3048227741234adb89f6277a4eec9dd09ee13ec4e949dd95e6140c4eb47c380260904123944b06d61f0c4ee84f709f628624eecbf90a0628ca3e1c7c309ee13ec64347c398fa140c4fe8a350f8628b2410c4010de90f1e1bc8dba86e7120c29a8b6c849f0bd4a1c8b2105f109061b9824118aa2ccc1278b3f15de2d0456d83c71601093ea25837304823154599801306d61a941278c99171a32e45ee853513b91e3e61384f914b5093e1208c5505de093a252c6bd0c29093e1238373048231545998013094a0dac27785530586420c1068177027a00bc59b83990ab649ec37785b08483004c1b98b1705860bbc00981d7194e255c62482f3048208cc05b817503720daca2582470aa61ae4887820d0092107c22a824f0f1e2c6457e84f913bd1e3e9978817105651b464e878f09f2196c4f0478f8cb62c6a127c4ef00261c0c2a9824f0f1e208427c8a57140e405c8024821973a308c5d88b5a8f1f2edc5b78bb118f5093e352932f102e208440d882b0f521e3ca368ca9049e1e4c17e8cab09f2196c5044cab8cb62e7a654c65b229a2ee2643ca1b13ce2cb44fc4c7d97262fec5968b50969b31f452c84f918492cde3528b370a6a120c28d87fd10ee321c5ef94b116992cde59b8bc4994f0c7c652d28d05e5328672183bb1c7d31fe00985530e0e1bd40ef85b7082248ca5ddc4e9243e138a59ac5cf028a05cc0bb92070b062cd25d7c62b1f452e1e07e88dc967b052c2974b3584961c02590c021257d2c5e0eb817312ad2c4620885b6943f028c050831e81ef3d1407b48658b7a18ba123c373048d1fae78d822f1edd15ee0858c5286e7370c009424786e64464a2587eb00260dcc38382470aa61bd432a8b170d56219450f8535090649f43fc857b01ea4b6a2bdc70703be154c0c2818b027a4ccc2bd4a1f964a1b2c4278819118e3012432c0130e0e077c2a98c7b16322dbc805884d20221c2c22a8e4f0b6e156c26184cb21e64ffc3508c75060a17341a58839a8f60bca3f5c561048d121e357848686e7512c12388e906e51fa6630853718650dce43287e90a6a1fac1b98561192d0dce29a86eb06e62c9436582a910711fae5e08bc306e7196c86586cb060a213c1b982f28fd31a9450f87e92146500459e47e98fd61fa4365884f25f60de457e47eb8d4a1faa50fd0a30d96213c4b7d2fb06f22e72432c56118f62edc58c82a905fa1b2c41cc84f10b21e1c3d48329060a0bcc1198838903b196c43086ca8fd7196c99f8fc3064651723f4c2fd0d4a480a3f3c37b12dd15ee2a986f5082e4e221e3c65b1e0e445c8e142478026154c1238f79170e0dac1e387e9167e326424187e706d625cc2bd47e98026091c5c3836b12e60f1c5c7801306d63de435287e920c22c445d782fd299a1e4a3f4c70f219231021e3c247170e004c7bc8553163a31f461a83c70fcf1c1c59a43c797760bf41b58c630d4a3e6c63f436b8ace3712123c36b11d24c341238c7d193230941bc8e5d10f5091e1e3911911d24c340098515143e14d42418b2100264c344749119143e120c29a85530e0e) (q (ReplayFast.packedGroup 6 0x33c241bc33119bd201e1178cd903e6033c41b9107100e10eca9185ed26163dc466d8293214a33840ce8cd3045254961698cdeaa470eeca90c43b074d547e9ad951d859a337aa57ccdb05e233520ccc18d0d02033c216951d0746441c3ee91a108de0f9c2bb94af0d2e00b466a8199032e338466982d9024d54760c6834f06a252bc3bb8ce30a96101c2928cd50332063c0cb8ce119ae334c149918d05b20c7aa8cd51919ae471c0768cd503323384199951b943e08e2a8cc18f1d163352a8bc6f919d954561328b8ca33f467c27645f38bf217caa4ec07703152cd61db83bb1f81283e59a8a0f293a140c27e8a2eaa270b0c6cec045021d05660ac8d9caa23133c26286a0aa1f135426d90c2aa1b3aa46f2c1331c0d3606099813902763602202c405246134966928de49beb54346fa83ed19d154361f783e919cd542e07090faa2a702f48a9550981920f14237916f00b13ece17f8fb2aa0f439c9f980110741541617c81ad05e535362d191029a5f34bc6a64dc19ba208bc6e04a5f85fa0bfc52f55038aba13b4248892eaa03122490e54ff8f16094aa7ec4630b1d53e632794f8a9f7120c07c84a0a9f315541c58f5c9c7b1bc471e54f78ca640b265ec647197953d674f812f1c6153ce39594f1a20e47b2a77c64f25ed3ece29f8fb2a9db055c0e854eb896a0e62a74c65b2191539e44092350845539632785eaa9c718fc2a28812a9c31ae43844a79976614fc53c54df956614ec56354dd8a7e14ec5555293884e108c1b683c92525536ea6a94d9847e0bcaa6bc48b070a0fcc2d28c58a9ab00c40a782f4a9a30e141ed9252a99f052c0c3918d05e953360698086908b1a8c42254cb860214fc40954c98c861a122f8c20f0be153063db87eca337466c8f654bb83be16c23d6c7b70f59412e82591eca96b104c93654a9818647b41f5926aa94303248464fab8d5e3eaaa4dc6bf05c94e2e35a938aa93303a4762532188c24c82a4ac2932755524e97d92b6a91f08fc17c51e78036479aa45c207056d52262308688a90b15541c584b8a9072ccc0184f9b88a23e6aa1ac1af286952062488ca8a8ff031c138809aa8fb151c2a981508f930d4c1e987c9070151ee0209316a8db44a42a78509288f011c25c46318cb618c237ec45121ad056637e8159288d51ae201803f262d515607480eb0a5521b62ab84be8dfb056ca23462f8c761bf4418862f28aa1a3443646fd90ea1e5434586fca6e7470c9ed9372a8cb16b406c85b0a8b31a9c2a18812a88f346c0aa8d0682b3056473050f5a1ea1a22697c22f1a5d510609d812f1c714f7e1fe93dea87700a41cb5437806a01c2a12c0e50231508e0728140a843112429293aea83b0ef46fd540f8a260542a06c35f072d50262fb86a0a80f1db40e95401806a01629fec6470c862be29fbc0a1016a11e29efc43f28f14f0600c93c0a7ab1eec17953c980c2017c68153c1805a0e5a8c9c1912326045a9dbc12919bd4e263da873095032b044e481cd15014e0e547855d15194dd638185b6a6d306cc81c51f3819a47ca9adc1f9051a08927dbd1ad1be70b9c02282c290f3197c7db82ab10ea37cc43c533f85164614823520b8772482a99ec35b295d4cd612382f30f760d1a819c70320654cce3d4832ca65f1a7c295852f06d252ba993c44907b94c9617f933ca623042c980530d8cb62dc49f852e588c20ddc34193670435497e0d0842f24bd4b8e182820f05bd4b564148874a54b3edc88b891aa5370b9c16146ad8cb644cc80a83d72192213c42a81a121b220a438b86ac9b77196c6dd834b05365172882d1050c5d49f63bb9498a4cf0124659526180960bd40768030a34b469422084e2a48b08f400950ff8346019c06c90fea483194c15b51a1819e4682919c17702a1488e301903aa41f10e49dd5203885a4eea8f6c43306ae0e828e7c3c307da488a8e6c57f032a3c8a8cbc0ed1d891d0601b8740a31b0cec37a5183833e047a8bdd2671d7945e609a812f1b0d256e2a4895a861f09fc187514b8a7a204a8a4c30504a144ae06281cf223a0162887c3b71f8943d63f986c6a1d70134025869b05c53a4e35f93c88f1f1714027804d0f1d1e0617382dc8d5b197c356863b1d26170c318945928ba10d42f881f10f014326153864728b91e060678780926303f44984f6985fe3da244ac6b111293d0e2168f42a13704a484d50338d7240ca0a4c54d02911c06041870090cb18f44324b3d8a9a2cf285fc63d28d9393e3838e4e954f50345534eff817e3bfa77dc53d1df5096e2a3825a932315244c84e13805e384a85ec0d5239910860c99260883f1084379841ea1370644658508d878200e402c4d9b825e3d0c1dd9071109600440018d9a9a5b017c69642b185660ac405c507b8a6e1e4a830c047210e043a819c50d0dbd40961559032a02f011c1ca4fd18c721bd27d5d29b0d8d3e6e1458e2e9edb45245fc84fd18d1376e6ed812b1c710bde1a3825905ed3d7e2ae90a89c7b019c0328e3c9ebb019403584249ea713a463f84e69e9b048c1714f45886a145c7574f1983be497230cc6bf0c31040e2ab810300613c5607581889e0f028c7e84f01899e48fa77cc031028e0bd2618c6c118613bde17a81a712ad096e2b3825a879b12241e64e7d8712123425f4e4d8d7a41ea721c06700d20be2625cc4b18da14f461a4c4b8a76) (ReplayFast.packedGroup 6 0xac05b80a5085211342238441045a33b46738ce919b2067c03180c9058e338466f90e7047204bc66b400581de334c38a80df000a10a42268447088233b46738ce9033e018c0648710800b001466e802d076208bc8b24005800a33a400f80250cda3ac406d8853223e1e6a002c02d076217b4077871501924aec67684c919d6477c08d8d91078a33743a79071106e1c4c3918cd900b2001410e51dfa57633b426480ef023641c46c8872323be36da95dc0c9005a0ec42f6849501de334c38a80df033e10bc388800b0c2233628efc0c7211a338c9118cee906f00ac3368eb1050e20da08dc0ef19a6037c2648d9102353ac60778cd301be00b4758828705120a1466c8ce119b60ec42f691df0e9b1d346b64eb181de334c38a80df005a007c012866d017202ec06b8cd7025e064487d805f19aa03c47584837aa9e33c4307822685f71c44162822881df20dc0778cdd01da0a2414282fa81df08bc66c802b01de33bc66f82d304521804a044837804a007c336883701724aec670951d19b208bc66e8cdf059e0cc450f5519859e546241bc0a525763384a8e8cd9045e337441b82bc8a570f941ef854b0a5554ce00f80250cda02ec06480b9088a33a295dc0ed25755476a92951c8c23182430886a0aa3b00ac11247158ac609bc01582250ac61c5467882832a391c562b1826f005654cc113456399b209e466d827319ba09fc67082f119f507eea878ced03f6544467581f9005e0ec46788cdb04fa0184064844719ce18b42be8431078a303c9268d1d180a11bc2b18714a2af06548ab554f886210ec21b8ce919ca339c0358852aa970674097954b2a9e1c743a39160aa9f032402c83bb078a33946778ceb10fa5442aa5c19d019200040038003022e1d443a593050f7e17b44238ce50c1e33c4aa4c43105064432aa3c2f119b554a623583e7249e41129f9c0c908aa339c6fa842b08d5493e2898564a27f0a5c3368718a23f0a2c88f4e5b86a210ec1da85ed07461efc392803923b6335c89f8cd91cb6373289fc03906a210ec1da85ed07461efc392910709de44fc66e80c700b2364487c82d319c24d6ca8c952919b544fe1da803923b644fc66b51db818a04ec02c4e5b81b619b466f8e5b067a099c8ed523b8bda0e9a885c3b3221547e69f983a0a2cb3364826c60319dd3ac68008cee9b7b1c4c6b6466d9b7a19b467480c9209a33948b28cd9016a0f141e08ceb19c633bc81d84c90bda17ec2688ced19e2334c7f39547050238dc6968ce1035a33526dec66d19d236f42178ced209a339475884c919d53ac68b28cd90cda33a46de842f19da06d467081b319a60b1c0d48cd7035e4ae406485850262464c05080b306420c9c15e8cdc9b7b3ac466b866d19d203248b28cd923f2017c000800919aa06ac0d68cd319c204bc6de924ea3f333bc7588cd70cda33a4064904d19ca459466c80b5247633c42fd903b19c6552413f827919c2336c0da954b1b4633b48468df50b0247e2aa6c7e108d5552605a904d19ca48ec67885fb2076338c3368ce9019206348868721211a337c8379548a47719b467480c9209a33948b28cd9031a551c140910d0e42423402c8ce30066000c1ac85e7230e0e5c8cc90e709a2334a758c66d19d203248b28cd9031a06940d181a719a6335495c8ce100be09fc16390fb045e337caa38cdd1d6233c2852c059000e0e8a826d16519b2413466981b119c209fc0c681ab19aa017c3368ce9034a335c06683bb085a443488380b50166429290cc3b3241142961d38f050bda4292826c66d19d2413466b9175885a03346cd504d8cda33a4216916519b2068c0d38cd519c203244334fe788723f9c672466da2ca33643368ce119be48ec6e64fe7887a10d4678954d19cd19b6677916519b2063405a80a1016609fc3368cd3035606cc0d28cd519da335c02f80c51fce45d466e92192a9e1d9c826554f831a3c443e28ce7087a10e46788ce52a9b0d844595219864248ba8bad1651b6d41360e9857708f93f9e8b28cd92a8e55246788dcd27ee02d4050847d2432194c793466d816a02843369549025e45d466b466da2ca3364163818d023a459466c82c7031a02d4059874f20e21c4c1178cdd19be3f9c826825919ae336c062806103e235b433685ed208e33c2aa5c1a70362335c0978cd2aa3b547467055178c06089a8b2d5172a8e4594678551f887633c2a8bc0b31ee233bc2fe8cf12a2e33bc2fe8cf10c06339421d951f0166391aa8fcce519e217b40c682c5023a1d443df83a707520154006801121f60a0c13e951f19c145968b28ceeaa9333ac6c8813b034a335aaa3d547025e545e66981b119c206cca8b554799ae069c67081a92a2d551612c82b8aa870b14112551faa3e336aaa0c2750506337467880db088a463aa9fc0d7235d54f6215953b86a60f4a9ddc42d0fba441c9dd55398df233c2a9bd23f076138de0ce82c7001644343888773001e0872005c009001638da817c681205d1e6e67880a3086210ec21e843719d233946768ce720fa159c8284237886e08da39dc73b0f360b1493155358322064c66982d919c154ce2fe8ceeaa5f036c674842d085e54bc6725531825e049c669552f89ba33b28abc42f22ad54b687c8cdeaa57064c13a87c4aa53018413d910caa4f337c1698cd8a51745c4945552399be0b4c66950a58cf6)))) (q (q (ReplayFast.packedGroup 6 0x1a0410f8ce5077633bc0f98807045a17b430086710df218b46768ce7251606648858ce2845b1d3406381fb04de0a54678828d19b603bc674821f19ca33bc218806119be41bc23d421f81de33a40fd828d19b60a5467880b719de488c3018ce311021d3c67340ef99de03bc6728603246a0d946188e0a81df07ec077821f015201340028cdf03e6382c16a928a81df087c705821f03f60a54678828d19b60a4c67080b70e9a03bc66b8cdf08a21b742d38de108ed087e0fd829519e20a3466d80610526338413780b7015201343a686010bee087c1d18ce70576338c1a8822c874733c466d806106ae08b62f6843b018e001466f928b19c60edc72d83a319d6441c5b6910d033a334a0fdc04d0e9a031c33681fb19d2440467380630a4233942198357045a337c6788f7121f2391c16982770bda3384669819d1fc914860fd8ce9009a19b422080b9005233bc301923483f733bc3a6866d03f633947b885ed0bfa18042fb8cf104ee337c87c8e4705a6338466986f90d4206746768a6919ce11242908b0883f7180c0fd86030cda113c9cb474d8e9a33723e4c2070c551e6e23c811b08fa194c93c474d8f361f2441b874d057920de33693d30f751f2666f871986621c64179479b816e0af48c48cdf04b20cc4179474f8c5a115421b8039078237d43e485d10c491d3614482f28e77430c1134719850a5512306c42d032204c41dc860d001a541a306c131077206448fc427b885a0ecc8ee41fb83f6545a077ccdf0e32337413d80610e26031416282d30c1a334c67490fd01b60a1c33684292a9e463c0778cf08e3309ec03087132a6a0314162804d000a33bc39d81f308521d343cd80590e32338c024874e8f3710a40268005006600e4671874f9966488c673843319c91d3638e879724c51c661db83c31fce339467584c919d91c4e097952284571c4c1154715a43e33b2389c0d719ae036c674867799be183616282d3059a334caa58ce088a310ec13b80c708a2336c0308db708f733ac1de90f91c1633841698cd31b220674a834451a61636da17dc5fb0ced08b617d822d19ba33bc2228db70146458a17dc22d19ba33bc222866d1b6e0a542fe939684730d64459422d888a036c14584790236337c06d922f2462194c15c411b88f2154423e4093832a3c42005c00b012633740278ce50866339c66f80af013e10a415c8267267641041ff847a801703bc336800b0516469a077c005004e005c014806b19ce33bc2198ce50bf64ee2049c04d1b6d002e66b8cdd001604bc0498099085208bc66c80ef19c20c9c08d82c5045a15dc2ca919303a633ac33d80030ed6183c2fe872119ca50748ed422d858a335c0058099085219b42ba822d0a264ae466a880922c1046e0058e4681df335c1178cd90016046c077822d8d2e339c2198ce50c1e543c11340efa57203bc66a411b822210a43368595049647fc307860d19ca10cc673948109d103be04c8d9f0a262024425400b852a36da002c66d004a007c016800519ca046c66a800b085210ec21c8433085a33c46768ce719d214941ee869704960a5414580919b9a3362005c11b19aa03bc669871501be007c012866d001633b4048822d19e21e6c22880b9047233a497991b319ae3374097885a847308b467882fb19b2002c676801f004a08e466b8f9b1b9908e6048800b19da1c4c0028ce501de366c669422d801633b40488713023633540028ce501de334c00f822d19ba46cc67482391b36335a11cc091001633b41168cdd01de334c17d8cd90e261c540028ce50bde38dc9168ce0845b0bec6db409185f633640028ce501de334c38a80910e3233c42f78e3704723382048c0b705f633640058ced000a33940778cd301be024406480c719d23374116828b050a047c6788cdb0e9e17bc6de471985f633640778cd30e2a037c14b829119c2336c0ce82c723390bee17d811b19aa03c435e874c85f71c641468cdb00c21c541438cdd018e03bc669829319c2067406f802b05f51c6608d8cd501e200ac11282270e324a1a3a6c6a10e3317dc6774713803e009433680bb019202e42218ce8801700ac0058cd90e320a4caa1800b19b21c6414980ef19a6067c08d8cd50e2a037c389871100c2551a389c02b0e251c660058cd900561c643a680c719ba0a1c389c7130bda089a3a6cce101be03bc6698719033e1c54388879b2a711c660058cd9058a03bc002855b02363354078802b111a08a2005c0ef19a6002c163871919c1002e1178cdd000a339441b8cf10bde1d340778cd3033e1c5406f871300161c4238cc22f19ba0014672883719e217bc3a6866d058a1c6466f474d81de334c06f82850512336c67082c70e9a460a41bc22f19ba03bc669819f0236335438a80df0cda0a2ca99879b0e2220dc1638cd719c20cdc06b814703c51e6e08d8cd5005a018c3cd8ce6906f08bc66e828b2a6603bc669819f0e2a037c8738711276e0b14163913f19c11e663cc92628f37112c0a783e48e27001467280ef19a6037c00f80250cda02ec06480b919d2110c21f8ced10c6339a08dc13d01de1254079400581de334c002811b19b2337c1638ce1058a19b411c822f0e32337211cc2891b99046e826811a845b03bc669801f004a19b4116411b805a046c1d8422da41a036c670918f058e336208dc005058a03bc669871501be) (q (ReplayFast.packedGroup 6 0x11e42d64ed98c76207265cced9196e199465c4ed98cb6197c65a4eb1888a11f272dd06d024d38de31e864b15d5389e2e1936c9c130c0403785452042095a6edc6a50d4e2fd25b8c6430cb62dc474c4dcd9f521a0a6dec04729d513962459339225214242b3825b249a51b40748dc706b64f7c27285af23a23894a1588808ac714dc2b14db78b5a52442d84d9f8b8a48726cdc4e901ce2eea149c2e105c60a4c39d4d919d1204bc7084d89a6b60bcc17c82931a5306b418f4d158dae1bd2678c2ed1cdd33be24492c70972011c1cb802d06be0d6427184e903664e440934ced8a7e2982236c42d08d933ae01e837f271201ca115c22b0c2920b632d882c936726cc5fd8377186533a60c881d0878f18f41e34ce7818600d4935917e99cb006c015810e99c7028c90b4ce1820e04040df4cdf808e4802045c0d10115337688b8e9899b7109c2a583e5083d336632d90be99af10e42bf83a12982141266ac43f07b9334e1e191cd223a476a654c43525bd31b60c3803f0309315e0228041031130a61bd9154969b03ac8e94b17888213aa584d1ab23c20bca4d5c5eb0b8e49ea446d289185121f6074815090c703a40d1815090a70344043c03f010d20de24c84972061146e299855d2282146a403c6431f311e6623186828f2f0da41f144a785861b8c07a84ef094d1dce36382ab229d0dbe1c6836e8eb3070419587a90a8a1bb23a7c1c127411d3628182108e2b315c342471385ce0d1c1a491b105bd19de2a180f9258119c603584491c4d19b66ed813302723622300c6bb0e0a3b4485c93cd05c20d1c43e8b4c8bfb068c0f245fb8ca611e22b1c3cf1a2a1472290c0db20a111eea20950c88ef1224a42425586021934037854504a9114631d948c8843051c17c825f03050f361b683c90e010e8e1848c9c86e71a740858b0310d90c3e72194d1040a07fc01842d5a9be150c29f8c6c852b194c009428d8de21bbc20e842501aa0212139c6a706e508b63298b1684571a6c16f421f885e06843e2421d852e3b620fdc0e92465066621780c307d6145c0a087590eae1f3439683d1000e01ca077c6f1031502462019317003a4b3a019c0cd2451002e20f865320fa152c2134005800a158c0058cd7000a03bc04e866d2a5a338413a954119ba33a433b90ce801703bc06b8cdd000a09d4670827303f5001601980050016339407780a5014619b4aa78cf119de17ec8234033800a0664048400b8066334c077842d087610e467492f319e2002c676419983e603bc051822719de4ed42fe951f19c900160cc800503f754b466c4005833200cc66980ef017608bc66e8cef01b6035c6748cd7025e06440fd87c50e3a001400190e683f7018402f94ae800b03bc05d80a5013e0274002908d00b2338c1dd85e7009233948c383cd207506660198cd301de02ec0528ce1033a07ec66e80db01ae33a466b812f03323364163821d19dd06660fd8cdd0332433a0fdc199045e07ec0f98cd883f703bc051822f044a33620cccce101de027c002819919b207ec030806319b6339c0fc821f24ce338a10fc1fb00120004162803319a6067407780bb043e337406d80d719d2335c1e0812f2612016210fc1fb00be33540318ce700c2336c00482c50066334c0ce80ef043e4bcc66b812f0f32045a10fc21f0f6e03bc0518cef26164ed4115421f878203bc05287d919de4c2c2fe85f70d7e33c435091a10a4e0f9c65441fb858a00cc669819d01de02ec051910d220e087c0fd8ce319de4ed47b8822b99ca17b413d421f81de02ec67492f301b6335c2108cdc83f703bc04f809d000a337c16a81fa83330b140198cd319c2067407780bb014a06641178cef19ba036c674821d843e1f1488690fb0e3a1dcc001800f211a016410e8ce3077617b481d8ce4843f03bc06d8ce90066334c05d80610012336c08b89ab20e2338c391908c833300cc66980ef025e335c06b8dcc806703bc05d80050cda066406d80d719d2335c01987b7052a087ca98813b0e26337c6758cd9059e13446708ce5032609fc1dd8e08843f08ac66c821f052a00cc077819901ae335c05d8cdf059e33840c9827f0f8a018466d828d064208b214ac0ef2a5e0662146c19904b20ada116c22b19b2087c16280330f2e03bc0cc80d719ae0c446708193061d08aea92821f833203bc1168cd904561af410f422d81de066406b8cd7045a339426e8ced032a036c674842f09a233ac2c283c51a5200cc05d8b55126608543e2422d80661edc077819901ae335c06d8ce9017600141dd842d1e0a47b41d38cf119ce17b46d18cdb04f21ccc0ca8714843f00cc3db80ef0332036c67480a3045617b49d584d919ca54bc973403381de06640198cd904561af410f8ceb098e430c89c80332a4d087e07781990066336411586bd0e3a035c66b80db19d202ec04f809d000a04ec8468ce303f707cc94540338fda1f6438e80ef0332035c66b80db19d202ec6778cdf03f633ac1e2813b0b0a476c84685050066338c24d89ab0bce336c8c3827919ca10b4399951905e507ee077819901ae335c06d8ce90176029404f809d000a134426384d3099a2db4672906719da0eec216928b0b0211ac67183e727364fca0ccccdd1b6e00143369525024d03be3a68db70e9a031c002804d03f602a41378295051a0a4c6788cdb19c201840778ce90862) (ReplayFast.packedGroup 6 0x373a715c01f009a08bc1608dbe9bcb013402592f91c552cd607e8907166a22440998139003e012c1608d8680430054010820c9bb33a440ad8d2e9347007c16080fd120e268c59ac2ab128d268e057809f057a01346e08891009604ac71649558c7a3c3a4a7c42d074124062b393868f1f19444c64737a1c24592336c64921810b760ca81d0815b013c026804b166a4baa00fc78f120e013402580fd129602b400f8af5117a224417f81c11b22381c6f282dd11e20b1c7dc401f803e2244025851108f5007e7bd890101ea252c07e801f002a224408784fb0d96213c3f28f0906d624ba056c66d0f1e252c48380ad013e22440f581e315ea06e407e8f7b09f60b744788737282a2e1a39bc36d040e24ac32990431d6d0b7607e804d00960b7418293a10dd20bf446e8e93040e24ec9e289348cdb19b4875804b009a2cd49c7466d81fa012c39b8935129e19b423d88908cdb1e3c4a580fd11e2241c056809f009606e444881e30cda042c02588910d5e01347bd84fb12aa1b1471c8eef10b20b1c999495581fa0a8c10388dc929f253c3c7894b01fa23c435784ef0d8a213c3f280ad013e07ac0f1859912aa3dec43d8dc5125d25564a780ad013e14240f5494f81fa23c448380af015a012c448831f061253d2480c04b1ce2224239bc5d1129e3dec48080fd11e21e3c4a5890706121cdc6ec8dc68e6f008c6de85090e6e2242480c0fd11e202bc056804d009624024a7c0fd11e202bc056804d0096008c00a849b073224067738e33058e0c7c7bb478fa7a21e3c9bd890701fa251c49a8643120225068e1893d90ea1c5ca6149018cb625023c7d37b015e02b418f8907013e1e3c15e893d120124ae4aa894f125524f61848ed69203013448089a3061224f276bc2ab1e7537b631e8ed68e73013402587388e5f1cbc8878fda9047193c1c585551bd91a169c988230d0951fe2ab84c0a6bf19149af5475a8ea424aa36c8e9095e42d2948c3eb107939ee74c929110c9055675f8e7b02aa37aaa32c62d1e813ed60338fb4a4d33b2c6bd92691bf1518e6b28ebf24d23922687c05d00c6343a8d4c581235118be32d862ea8a34fb48844b4185460aac5a0543b8d4a1a9c639514388560fac235914300e950de030805d00c634e2690c0c3019a3482a15d007097d44266189482904310ec88443ff87fe2082a12c26d0dde16daa0ec6a10933126424b8030a5571a7c955541986120bfc8be4d979b2e1ee2a0bc4310d0211baa02d22f016e45b2967c5470e06124435c8567259e139aa00c7030a1a16b29f9c41924d90fc6322837707e1045e0c88116a34f469c2d953eb88960f7a9edc14f093203ca736c0691cd9459e02f9166a35310ac06680932351404e05080b508f93efe805901323853cb67e68f2d0c5a3efa98fd31f20b54f360ca819f1c1d4f2624884e6a76f122c24c810ea05f10c48175073a0e645929dac06104e244328b6c0db08f934de030805d1a6d3abe757916d23d91b5621186d508394eae041865324f54e6e2858476a72f118c344538b802e50ea9c4c0c32011170e2e1938aa6db1d1c84d4a8b89f6140c5454d8b8266362a9acc63b22f94cee09180f2a63f31fc9f652cf8b62069496752e7a5ce1daa984c0490bce461a858c30921614bce02f8517086a2eaa973c74b22c940261f59008a5bf12241f9500988564022967d46503c616c2960c5f520754aee244903d07e54ae629f9358a55703cc0df4db1817e01d253ecdb10256383a53cca790a8614ec53e4a47948618f45234ff19fe22f2a950cb850c7a2e2a718d2a1149e18f452b4dd59baa3a7c0948e30a543190c31d8a4ca2ab45545e58ac30382291a94eca491412071c4e6528794ea0734547526b98fe13a2931c46708c230da8c1c18f2305495632394bca09b1924826421d81b20872919c53529f5389e3588e2699a700e4669460d819a1832318c63b0c6148b6030947ea34310c48d046ff80561bfa07bc5d101ed3abe2198eaea4530fa4a9e50978a9e425a810c707204148662169218a13f194c84f50ad84be42b290dc0db2435446e0d2911a8eff15543bf5223817a500290bc44b22ed47e62a4929c90a705ec429486382e6218a8efc05d27914776244946ca3a70354a5a4e138052384a44fc1f5113d16361d9858ca3630bf4a2845198c7a146286dc63b21b51f0632687c0a35718f4a0c46ff80321bfa385c6470e15259e3238966a34f151ca0b4c598a9631628cec53d2555464e2bb9496a31f171ca3147d58a6a1f528c4c527254122260688888a16b011485a5183817e53b28b2c1972849458e1249436a2c3010c1ad8409072d0aee21f82ba9eab06b495f433986721bd2148c291251904c60988f54966b1a74171445988b20ef459a4f8da7ce3e328aad155038607345415155a4aa281a860c53d06f613cca49447f8a0211fc860514f8a7a53f28a0c50b19dd44fe35c850b0dbd447ea7b8012881f103c91851178d020cba7ccc1c71f31442e98582f2a1fb148c27447998c8a1e6287dc1cd09ea4faa87cce8d05564c7c43a50978a1e12ea4b0c7070aa6258493b486190c21b1a846c553212d41362a094048cef1a9c33b502581f24b6a810c55329753f9e2dd938a8f270c043238792843b111410e4fe585fe40927d4c2ff0f2536de6db83f29f333a349ed93249ee3187c7684f05a8ca))) (q (ReplayFast.packedGroup 6 0xc14179823319b22e725c3d2d911ed252e1918b87129644cc42c87a9266a2a5c99293538382286a99ad13310b21ea4184901510a21a8c321865b266a1bac49553359f522a52810d133109a40441fb8b9c970f372c2bd902106461abc5c38b951726314c07a86c913f12e1e899884f10322e1c8d9d3f118452e1e426901106121abc1fb8c050d5e0c24426901107ee3f7432188590f52213c40c8f5f12560bf457e8c0f17f230742a985d728261af45c3502186462e644a5c30911eb3064810901486472d745ab8b430c860c8c4a58b4314d60bfc899934f10aa14c490291b30a8a1c5ca148b4f11ea2b44999925491eb23d4999865320aa4054a6b83052019252e53582ff16ba190c4a58b50864715ec6e5832297c3052c9588589036a255a191cb5d16ae190c5f086ab16864ccc1918860a667196c5ad4db78912153c6db52f98a124b7a6dbd1290a1236da97ac5510b6d4bae0418559030d260e2ae8982a57f1c24816480b8216155c40551278e0e449a810c65b182d2f865f0934e9297150c9a7492b85562ef243dc84f0fee1f945fa8c010a6a120c784887b27d2252c07a836d1256259a4b0c1df2682258481052b796a213ec4f34e339c664ffa495c55912552fc61fb8c1695e72fec5c98af305522ef25f0cb510a6a2d4a4a5c851109e376c3f9881312962fc483d8be092cf259c9fe8c18a55729d4951cf9518314a6689a82e4a51748fc80052718092371a3fac7f50a3d42fe40b882b217d499e24488f6a41b14e42a28be2951314dc544520594d614fc5aa436f81e60dbc01851b394d614e45a951a5a34a151429f8be4a34b2a3c29e8a88a29312fc247848d222708140ff80309f2b29d431d8c16928f029405a81e28fe71fcc4a38be69eff062c02182689aaf145c7574d559aae35466aa83eb07d235426aacf7f07de35526abcd571f2a0fb47c0510fa62e16da884c6cb109e20641b982110b7212243504d5d821651fc6ae8049271944069a5810b0aae53dc10281ff1f4e43aa87fd12302a1005600a946ca1d70054a154e6d802a39b27dac0151f69438600a9450a1bf0054a0e4499802a1262860c015255542d600a9108a1270054a3a506f802a42d210ec01504393d5600a8f5492c300544b04837802a20da338c0150ce12d3600a8b4c837f00540df48f7802a23da670c01519c1223600a888c861f0054187505f802a440281ac015251540c600a9266a01b0054a6d500b802a5352803c01525453f6e00a90929f8300549ea42b1802a0ac27dcc01523493e6e00a93349ef700547cd4ef9802a3be2081c015020532ce00a8cb2993f005464f4c49802a3122653c015194d091e00a82469637005458d424b802a092a47dc01511f53dde00a93848f7700543dd4e13802a384a717c0151c5d3cee00a92be9a6300546984edb802a3b6a78ac01524e13b5e00a92989d83005482f4e93802a483273dc015236539e600a90309bcb005481a40b9802a02e2018c0150061371e00a90069aeb00548064bb185fe0704197475985fe1d625c3c20524021c049d293aa9263309c5f787811262304a53ac63d0c86308a52fca5f14ea0c0456e49678c96190c57f495fa0aa03da4a5c5350a822f8a4a3c6490c7a2faa49dc1cd142924d600a8083130a3adc38090ff031124be375837b125e1a4434993531bcd19b6329880e843715041bd866d0d221a4c9a9821a9263118c7e0492fa09a4ada495c0830e0206241e49456924b206c34a85d491e3190c9aa48dd879e39ea45ec0bf0322437a448c0d508f11fce322864918311f26020808c8f032ff43f38c1a8e87071c5094589840a02c20bec37b1725044e745938681fb08fc2ac808301fa0d741b3925281fb005477c803105e23c52058c01525fa4abc11f8498815f068c0b981e2815b0e14863404f802a041c5d8404b81ae3e4200fc6c50fe64d7a00ac01f002a0bb400a8e6f01fa0054089855b1262013c02586b92a05027e1a8837e809b193c8e440238ab61d0a010c707222500564a5801f112203f402688f10d5e00547bd84fb2016213c42887e5004224c43838947004622f42a986f5015a194c32892051256374c49a4023803e1c1c27d86a32466150c497924d0a8e1e4c37a802311b9008644880151ef613ec07e804d11e215dc29d85112016215c408804b1b8e156c2c481b90f92510200ac89101fa05f44988781170e02b428080b1015e027c00a894708fa0ae40108967054e24942aa838b084e02140858de11bc91e06103889101fa24d40be804d11e224c473c884f10321abc4a3862b0c86409c48d85b912be24ea0bec0fd009a23c4357801f0e0e153c37a80ad2596194c49a9205124a16f40be425187d20fbc6ba40ad8c7203f402688f10d5e2e1c4a382a710c2196c902404d912202b4027804b09121b0427492eb09de156c8a4804b003e01343c040ad803e01340258f7b0f0213ec00f830504a2156c0564e338ab64082011c0b10046194c1ef40ad85ce02b259ac2190591268e19a86f4920f1aac9a247c980960b046554739876e3b0200fc9a3003e2cd436e894b120e007c4d18b350dba38cc39c830509de1b2c42c87a9193a2e1c00f89a3166a1b743e44e398a924bd2719c9a3003e41bc59a4e2b993a0c141794de58096373ea5c8dce9b0f04e40998d86966b4f4c448801f166a37940958e2b0582) (q (ReplayFast.packedGroup 6 0x2afc93f8f8b1fe12afe53f89c7039a2afa5c9cb9309f613dc4fc4b9393fa140c5c9541193760c044e84a6794ce2bac1808a8294cf0bf417f8a66a7ff0074040804724f54ff60e093249f4f08147d353d58d4245c42579016a7a7122489491dd020a23da802ce43058604149334fbf89ee140c51a4c6982563962557cc690a7e2aba598c2c116611d3e1848fbf200a299c3a789dea7a3390c47d53c588fa107a536ca6d0a8614d45374a6d96d214e45364bbba8224f121d6c02d075a2eea632d45318c94f16a268c689f7f2ef43408fbea743077c2a98f1901d2061a9c6c2ef058607fc9c64dcb98e23c246e58c8ca71b33841aa4a43948614fc4e35387949a53145014a319462150c4e353178cb63efa870c53521c1384e085886d04164c5a633c9ad25fe266a15fc265057d2b060df8e12955b2ab429d854315812ab6633853f15594e162998a9ea6f74dec558853f18d54dee29d8543158928964e38545144949164f88309140538ce1799505063d2dae17a82f3028a491405c414d85e60bd411e814d0171048624a8121029a03ca479c8f31c66310a5b2c14f28712d865b08b650a822daa5b0c53d0a762d825ddc49317754d7e02782c2a16f06d40d884ea94e329c45b5853f14d915e637585789c6f38dc85b8bd2a6ab4d5416153358166090c99a5355a24636726bad4b71ae94cd618a82f28f9753743e58c64a62f080c6e3448f8aae042c73e84bb091e39e2578d25f15e218fc57e525f8c8219345f552518ca64842551d251154614dc55d52518a8a14e461f50938b8a1af4244850923ba4b7c1c49092a43b03549bc520d86120fda8d9d1b31846190457f51b38c76191c57e519381660c546524a718a8629c28a8d109262e062a810c5e120412aa68c98aa90a6a2c7a8a7c38729c9452e474810ea2130104022818aa20300c48038c30975b371c25c4b0b8c8e19145854aed975a19345764c4594ae19044f04c2f985e31142a08c6698674404635853d1865440629d94bea1c3150461f50c9869216c474985b69d63111411186788b6b16d47585025a46e16ca522ca810382071c522502189561a8280ad37904d93f9e73c85c7194d3f7e2e3931e9f9f029405a81e8985f14ec29e8c2e9f2b372463f4f6d8c92452a759c02f003a0832719c54118c9384e24586a09c130c6c18e80b89bdb0074709492f821a24ba49dc93b181536ee34f860909d93476a2384ba985b1aac299855d21152e1e8ee8509072e4b7a40ec55b10392a36a898ce51513048c870494b8c9a3822497c10500610a2e2a18535156d08ae35f8289051608aa479c53d0a7630b243dc4991119207618285d88f9753742a18abe894b29ac2a28b4e88ff0bfca2c4355969a487213dc49311ed026e04d86ab04f60d54611427ba2662154414827b12ce026c35583d716b62bf431590c9054e1f2c32b9151204e083c2dc84a487af2134808884f21b2336474083f686e703a408743239b8e02b2186d20d15122a3213dd133109e206404d91b304f644cc42a884f1032026c19186a30c860c3440983730ca623c454a94590a7e2fe4607870724210dce9f88beb0a8a2a52186c3230642026c89988550e2e190c186827b1052213c37583730ca623c454a89450c56472460787cb07ae15541028a1908fe156c2ae8c0509162e1a1ebc6532392190c5fc8f6d25f60db432991c9181e2fe45828c05213e12441eb8f6d181e144450c8fa308fe070c19a83410df23aca1ebc54b128a194c1eb86830ab6115496c8427010223da3e5cd1d1fce30721b9c09b2266190c13d88571022213c40c93f1152a2fac1b987cb181e286428081c3229d1f2e191854f24f21c1c13082f3060a4ffc2ad8db686e7213c40c8bf92826175a13dd133109e206404d91b304f644cc427881901360c8c3518643102614c41b993f1181e1f2c29986530106533c60247cb981e14f45f543738c86077c3838dbb0f960dcc5fc47cb8a6214d42a08c0517d6052c7e7427b84f6155c04d86ab103a13bc3e5848909720db46e99250903b026c374910904f51f2e13d8323013644cc374884f10321c1c1b9c373220118c62318be884f744cc427809b04f60c0e40c91b284f744cc427809b064618c45078323013644cc4278631064220742f6862b02a6091428883030f7a1cb43e5827b07ce020c41e8d7c84f70e4c23a8fc91fe609ec7ef92cd1fd637b491447998cb61e6240ec6211a3a19cc2888ffa8c631bac37486ab0aa6077c3838dbb0c62449c14d90f508aa16dc2778bf925f60db475b94128c631ba40ef87071b764d04182831506264ffc719855b09de393c1258bf9125e2faa186cb5d11e64ccca64901507ae1a0c13a80cf24bd026e899809b109e30647ca830d17ea18c4a2c8a908c632fd4426901118321aac50a8c1709f60fdc959887a813744cc60c86e901362fd4186c84d2022213c86c86ab061a305460b83f7060a0bcc11986310b72540204dc6e918320c8c04d8af906022a4460b801303be1c1c6dd409b8dd644cc426901110aa1c5c42790d916ae3064355832301362a4460b83f7060a0bcc11986310d2a285427d9024861b2134808884f21b23c3c60b409b848a1ba449b86ab0642054c1818a1509f6305c32d83f729622074341830d0616033c217809a926b156449a432386461abc4a58b99173e44cc42790d92042) (ReplayFast.packedGroup 6 0x14600f86c305de1abc36288590f520144503816d13be0a8c64e830526b6329417982f5050a3a2c9b0416d803e014450386c305de05b44e582ff0d5e1b1442c87a91256295a0b6c8ad0d5e1b1442787e515ea28cc161820703fe03d49af8a4d1e12413451e8a270a9a052c24b83db0a5d014600f8051037a299c3a7801f00a206f453386af0d8a213c48f875d0d860bbc1618045210603d409e80e9021e084c2438a8322aa2f2c29f816c8427007c02881bd14ce1abc362884f0d860bbc1618045210603a40878aeb150620645e98e3727962b341b692f9179506f610380570135014636182ef00a22bd415686af0d8a21643d4801f26b60b0c84180f51d16052c15b821305fa06f415187c284272c643648b24837b32749ca832880a3081c15686af0d8a21643d480511256007c36182ef055a014430081bd0426267435782c317c203d43648c9684271abc36288590f52084c4958cae84271abc362884f1032175c1bc809a837b1abc36288590f5224ac63d4051803e0ab435786c50d860bbc3748af500a215640418213037a32ba109c01f04261bac374884f26fe026a109c0830ab21ba463d81bd840a388c4d781ff08aa08b2028c6c305de007c35786c50dd22bd415686eb10b21ea42df8995189a31bc4cb8caf055626bc16181bd08ca115c0ff80f5009e1dcc96d834f04260854028848521e116fe37586e90d5e1b1442788190d860bbc2df82c301ea175434a92da8b7f007c35786c5055a21543bd86c312ca31ec10282ab1ffe4e3463a42ad8d5e007c36182ef055a16fa344c64f070e31622dfc2c3210603d4085814b176e1b245e042ad803e1b0c17782ad040e2f6c48f8bd30c862bd45db934f0a6a2f845e042ad803e0ab41038bd2855b1bac374801f0d5e1b1442786c305de2bd44b78bb6803f007c15689e50d1227d2156c2ad003e16fc365884f10b21e1c3d4946710ae0bf41518bff1939215e02b8ad08b7f0ab400f8acf29d22d2a156c207055a007c2df90a3170a1a261558ed8855b007c2b08207168d007e00f868912320ab498b86af0d8a21643d4884f0f0e27344f08c450546453446d8cf2855b0ab450446898d124c5c344891910ad236e180816304ad215ea74941c9077070c57246899462007c48c883b2456015c54b465d8b8a5402240c98b25022342183c1c11509007e46d931711b60c1c00f82ada9d2274200fc30711b61abc3628855111e18ec0a98481109a404438b86c305de194432e85770aa63f0c32d8ed928ee06841858683055a1bd422a842f21da1a244fc801f13f6179c75b46899f4616a4756465d860e223c46d863b02a61abc36288571022215438b86c305de280447686890d060a7c156865d14fe2bd44fe4a7f8a763834845819521a923b623389f891b70c1c24086af0d8a21643d48a09040e0e8c4f0430791b64c5c47641bd860e06f419648ed91b6120435786c510b21ea436182ef123229fc1d188ed159129fe15b86c30c523d1c15188ed167231249b2802f0451236e24086af0d8a215441486c305de2464518939314fe53a436182ef11b62b26624802d003a09ea53fc2b70c522ba41538f469463015c5cf4919840e1202300c6c30af5121e28490930c523e8a240c6af0d8a214436182ef0d4618046e58487175e120471884a1938e280c5188fa889032b2435786c510aa20a442787e514fe2ed45ea891901f248cc2a1939309422efc5e8848104b6493435e82c3029e4e948374baf975e1802564d3171f162b229aeca3508fe27326e5cdcb262e4d7424386010d5e1b1442787e50d8631c417782c301ea3c241b58c8ca6bb370c3004dcb8d5e1b1442a8829090e2f549c98bd10d5e1b1442787e512321b0c17782c3270a041c9c64baf8d860bbc2848bae8c031b0c177860103ce121c55f862b1d592ea69c38a4e8c031b0c2bd8601090e2ea25e3c1ff26bd2ea636182ef262e1abc362884f0fca372c161460180261b0c1778af50d5e1b142438bd5178e2ed4300942b175118065e386c30106194c300848326ba2efaa15c6af0d8a215438b87989c4f0864713541784060b0ca0b9438a83b015c56e541784160dca9add0d126b60bca116ceb7196608b29c2caf5176a0b0c84180f502963c245df4acd8a7e4fa23a7c6af0d8a21643d488550e2e1d3c52b922b15994d76384909e9b9703d46e54c4388ce310a93fcdfb026a3b3a8e7c99113d92a769c28a9c9f170bfc9154a85950a07345624abf957e49fc7c58bc69f7302dc7dc4fdf817a473a0a6c02502990a1e2e28fde84570a1c115409b8d86026a6ddc69b1b7502c69ae80b08b134d742c4421b89e6086a4afc55912bd50560679416a59f143496752bb8a124aea8b1c0bd22c54b962a392e4a41703349054e13a696384a846c7072119123e9a5848ea5df153497746ff805a1bfa8a7c5c7229d343e02f8d0ea8271a8ca1d477f891a1dfa8cac2471f81180629d919485d70bac30051418d724502614c64918510c3e2a5830ea05f09dc81751058c7644127dcc0ab1f713e6e7218f9aa39f00f48e74c9f8d3e327a4d5c64f1355339e1f58ce6a61b032ca954033832a00ca0ccc19b03314b9637794d6a017521c80552a18c924b92905c42d24154986321930c8e8304e43a0500da90e49825c1d487201916fe95086430c762e0a1b8c3710b7e174a7f8d1550c7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14067ec85009377026c50e49af9f3a3e1c1f78d58900f3ba41dd8eec8d5f27344e389cf137227043578806934f0bb4382834c933b3b3c0978e58933344e495e834a932f011c1cc496f92de08bc6e7496f9b7e04ac70c4965a0864602495c25f05f1249602290670d4241bc2e3820c8af315e4753491f8bce11a248cc22f1e4251947a449079e7e0edc79e48ff94b2295c50c8a33149a1aac403446988d20e62476c707062a469a46dd0cf21a20d1a460c39508ea0d6467c48ad805a00740874865814602cc0f248579e4e092c32a481f84b252aa40ec44122d9074e06281d290170f041db8e4a8fd335ec1e08d648fcb110c2d8469d8d3e1a746ba47e381b649223e1c655287e107a3c9cffd1e7218b47f6477b9e2e08bc7b547739f3a0f047c3474f8cb63732364cf8d27ce2662362c4b505851a5632792108cff10449084677816e029483b93568c833e741dd8f928c7b172c2e68601925e0b0a2eac79b057114062808f828b7f150c29a8abc8af30f0475043c78d4a0f1a297c2c3008a415a281c60905c514061db8f8e85ef207c17b89a709de3a1a272cd5517d50bde40f89a705ee139227bc6f50bca1892279c7052189139652b805718450bde38282ed05ee3cba253d07722610bde38282ed218a0bda1aace0b16410bde38282ed1d9a139436882f71466015c5fc42f785da0bdc103941685ef33c438282ed1d9a0ab431284a716b628646078a95128a305c0e186b309e62bf4161820503fe043c1aa8b4d01d2039c2fa82f7103a13b2279c6430d4e0c043c989250ced129e678870505da129c02b8a4c894f0ab432183791cba129a272c2ed25361aeca898ed119ca03ac073914705c61a842fb8c868973318429c8ab0894b43843f444978a7a14dc2a28ab4810b53e41c585550c9e39f493d804121d6080404280a501aa0f9484841c5838a2e9429c8a76890f206486c8e9911822192145c28b18b614e455544858a7214dc54f43d7974e0dec5d9430d890e140427d8bb2855b2abc29d85431585093e03480652659085627292f88427151c12d924d0ace053c96685b1238e13aa0bec37702f907162a2853714f506ee63294530a6a32020b6c38b1c71032e17c950510f901468a78e78803f007c02880cb13e6140c5ad40cb80a21abc0b68a070d8e213442c90110f5206ec51980cb13960bfc2a191c3042a2ef2065c05102da007c0dd8a3309e61abc50386c710b21ea442690111156054c18491c31d1a10f40e28bbd1f56032c13b819521d907160b68051115a1abc50386c7109a404436182fd13be081452b8fdd271a294a0ddc6af00a205b450386c710b21ea4426901111561b0c2bd89cb05fe084c2bb932523863a345de81bb038a10f413b8bab0a72085652b867f269d084e50389cb0d5e1b1c42c87a922aa4c920b6c16d003e140c02886af04261b1c42c87a927fa2a52109c051173905b600f84fb0a0601443008bf880a3007c0b68051042627ac27b89e6842705b402889e5003e13bc109847713d218fc30089b905fe241a109c16d00a2279400f84ef13e218044dc82ff0d5618f46e9913706da14e48e7405182da007c28192b70426007c281816d09de08545a1847714d612945a782ff00a1085600f85010a0605b45aa92f906da093c5ab4213803e140c0b68601256d05b6357816d042a0c3410982ad0d8e213c426901107ae1904906935c87af1abc363884f08ae26dc4eb848528b1084e186821502da1abc00f82ad0d8e21348088013042613dc4ee82fd0c824d0c29a836b14210c3600f84fb0a0608540b686af055a1b1c42c87a913ba0bf457942ad803e2e4c10ac16d0d5e007c27786a3042a0ab430083d708ae1b1c4278851091211dc24b93430a620c3425c84e508ca15e4a718a22892f190431f89d4890b18ec62243d78c020ab410a816d0d5e007c4e889bb282219042778477268a27ea156c21502da1abc00f84ef055a1b1c427884d10324044244880b07ae121486343d788ae1abc7bc83d72685115e17f82fd136d0f5e3638851109e1a8c5128dd306da2644186c30d29c614e4510430d938641ec4df42ad87ae08560b686af003e13bc36185030a020ab410a845725f211dc578857b14be1394186913688af1abc363884f09de1a8c23b8af717ca0bf400994e3151d0856156801f0a02140c0b686af09de2e5c23b8add1216497c363884f109a43648088214837b3efc50d416d840e115c0de816d092e14bc71886af0d8e2134808884f08fe084a297c6af0d8e213c42a89c70c7a23c49ae4497837a0f5e3578a030d8e0f5c504448793fa13cc5004457840e115c0de86af0d8e213c426881920224be4242c36d1d322ea222bc207037a05b4357801f09de115c244846505fe12149a1863d24ca291a242c5312862290a232c9c509fa26f222bca0109fa27e2156c01f0a06026a10ad0931e1e2e6a0b6c20702da1abc363884d202238c45d486af1bf9084e9068a3482db081c357816d003e13ec363884d20221b0c2bd87e3241a31c20b6c6c3003e15ec5c940518c7e4d3a00fc6c305de007c0288b4913e61b2c42788590fca1ea40b68ad7054632745d8830514e62bd45b782c3256203d47848b7882db007c02889f316921b2c42c87a902da29cc5d882ab171505b600f80510d96213c3f288ff0d860bbc1618af501ea2dbc7848be116f1) (ReplayFast.packedGroup 6 0x114c123421385da02341609199141e0b9c8688aeb0fd50236109820304162bac17b808d03b2078416091291c860b9c2708e0b046e202c2d092790bd2177c56695110e5d202e5668cf923d22ac211bc5a712ca11e42f484411bd22b32109c2c105ee44a41c98aeb011a0bb4173821301f22ac42d092791106195207cd35b01f1084e17b808d03c20b9c2d38aab1d164bc2046c2e7046e080c103808d1d1650e2046c237040e0c8416082f70e0e0d2c17390d104160234721820309c2202c1099129159a23b444484cf2a22463c91c80df148e27146e08d2f1d22230401d88bc91130bdc11b820704160234721820309c2202c10982c10e0e0d2c17390d1159a037484091290e5e421c444824691db16bc7ca8cf884270bdc383834b046e081c17682c105ce4344105808d1c86080c270880b060a50e4745821309de3c9c2f485df2a222b3447689cb13be23044e794e91399272e53b83b715863942476cacf1182272a109ce4305ee1c1c1a582370416080c10384e110160b0417390d127ee42048948213159a0be40a8802d210e48d46f4480b9c8608dc105820309c22b223c9cac3101508de17382f70e0e0d2c86882c12252390c1768393163223b40ff820501f22834557872f140e133c26884c52a224b34264923f159e173c47f85ed0c0a43041788f2d0f260f049e68f171fee3fa479b82371ed5283658c82ed05ee1c1c1a582e7058244a486880f9243a015c46ed12911b923b617b87070696448c8408a0d0caa49e4793859111d9283617b870705ce084c841919321fd271654183c114ed03e64dd809b1b822ff407c8a9891bb1abc460cdd91b8105565678d6107860552444c0b50ada469a17bce4305da0b9c57582f70a22283c444886520ee440c72388dd0416080c27088c11599237650785110629222617682f70a22283c57582c105ce0c54105820708ea2224460c8c1140d222693f8a0c90ff080c270c5c515d10c5623a893085ef2bac16082e7062a0d0443290772206391c17b84e1159a21fc2f483890dea0ec42588cf890ff4b8453f872e89c30bdc173831510ca391c83b910306822bac16082ed09c2081443f836d072e0d645a384b10dea220e13093a690ff4b8453f8ab489c3170475983b115690bde173831510ca391c83b91030666122424d8aeb0582390c17683210d7a1974a808af109c208147d388f701be19e430b84d12182222443f809b05ee295c6139261183521fe6e08d2f166e00ec5238057033a220a270c86508cb4a349d3431589122bac1608e4305ce0c541058207011a197470588dd0bc20e243508e7901be2b34232834b0de24b1ca8884d3138911961768aeb062a081c105808d0cba0b9c705848911ba178456686a10bd211d41608335134621fc2588cf909c2290c6e08d2f1d22056c09c8465139d2b3633989e91eea08bc78f48dd862a081c105808d05ce1974705848915d60b0417684bf0de20d2c18292e109de38e423a88dd0e5e1344521cdc11a5e3a440ad8acf08be2b3246ec67313d2432c521431595d60b0417682e7062a382c57981ff040a2ce41b693c1072e3e9c659835908ea2d1c26591f909a62374567877b88be1dea5a4c4751c860cd420a80dd048d2d1e9808cf911bb27a404d8c1b1812309446e8bee96734b8455a84cf2a2248fc2e74af39c1612242e08eb325c22ad42678cff2a210c5672186bd062a1cfe9e091e720690c5616084890d7a2bc45758e4305da0b9c25f86f10696540486885b9062a01041028f7908ea03742778dc11a5e3a440ad8af30e5e0ebc12343158582122425f82e70de20d2c86886bd20ce126c5758e4305da083493380df062a42b423a82f91d1637047488acf006e26ec07f8a4726da1cfa18ac4750de20d2c379826d01ba0a3c18a8d31075e1cbc04d8c1b184a295c9308c2695d7390c1768b190416080c2ee8aea939308644e44b1985da18aa579ca9104222a62578c4bd0d420124a064931872624c2575c62915d3393413d8030938b0b9c705849b05820bb457484ef1b8234bc748805702b6273408a89b7138a1f044e74ae9a60233e4275897d20712b261768628958704ac5618ac895cb0f041dd8f5095af37d46928de2959f2b3c09581351c0608bc7024acf959e369c1178da4959f45e4097822f1b052b364e289cf185a270a564cdab076e36b2561c135025e36341db8d8e956b189c23a872f01362d7c52b94031841277e4ef89e29563281c557c3c3078a3f12555d053162e11e254fc02d07312a0e6c98eca9263281c4984a7f899e54da53bcebf025e39224c2c559130a0d0482a44bb93320e4c9c591e7021649c425d4a0d941a286c50e8a130f82274a498c09b126129ce220847c926311d44984a57984e2fbc2318c129333155c2ac8392844b2664432822494a750e499a887c9493286c50684631425291e72b83c11c91290e6128b0117de2a6461382a700de196c6a749df93be3f0c4f0425581362c0460d8bef15321a9412a4a2380d60d6c300445f88be29242308a229017202c6504a359ad61392519c6730e5e28c64f48fa4944b43349828346940f3f241e08ff293f701241cb49f58c5646b459049f3871218024f5c66d0c5527a68728fc693cb18ac590445f88be119c51449dd896e0e1497b892e928b35ac4a249d78aaa10924eac37305f126fe77781331c21)) (q (ReplayFast.packedGroup 6 0xb0c123807903c218a467282291641078635e82470a22283c0f085c5008a452a123c079048e41dc1a290d10586011480282558c522c82123c079058604140868079048e081c315825524ce0d5212ac069013a029c80a81e52965091e03c8105021a12247219267124a18a434d81df076254441ac90891d65077e3148475030a39e41c48a32830b382c2e08ab482cb144454641558d7a06fc30e408da3a20b0a03cc08d1c860bb4173816502aa077c3838dc32392013480f862b048e01e48c5834b030a393c26484cb0e5e106c66f84a2848f026c4af8c1a830b1c1c0ef85590b6e16c406d856f232901e60b2808d02aa4724721912705823c6403c84171c9e15b4123415582ca023472182ed05ce09548d18341067e06141c5838f0a22283c10185e709c205520c2c64f0ab2384c28882c10416080c0c284e11d160a6212ac165011a095419f911e84ab02340b282ed04aa09a42889173091248944c28989052a02340b2855913460bca134c25502ca023485382c1130a11c212ac2ed02ca023431591690a22283c7b78295058226142ac902d068244248d68c7c82cb390c046816504aa0cf410387e3062a423472785530392130c26583331e32442413443338202041c198d0070d410c56009808c853318a414385ea84ab059419e808d04aa26641c9923102163dfa12ac08d02ca09540e4833105322e3a159c5b70b62036c221847884ab02348b482ed05ce084e2888a0f03c318ac18a41b598d237ea0b2c165011a07842a9870703924b2c0da85df211a393c26184cb0d410786046816503b7081c0094165811a05944cc8393278212ec28484750216479c72185c1009240d48189267099e132c339845303c20ccc0ed8b6a83c30234721949d16922daa0b2c08d05da0b9c0b291690a22077c2a98707224e07842d984cd0992130c26594950c561cbc4dd82c1159d07869fb82ed011a05948b485111e4e449c721831310ae0234160826b1e3106d6160947b1e31059604682ed05ce429c0b2908d141e2c644984165811a429c72182ed08ea077c2a98707224e16c40da84430c5605946f484d508f2035478c93a1020e23dc6e4923482cb02340ef8e4305da0b9c12380d51376026c78c8c1b17fa438c3f38a76811b0234198825502ca023419f82ed0426078480f8653242214420f0c08d03c20cc419a4213811a05940f083c904262bac198833f067a0bb417392f507ca091432982b320aa48449f98a0f219e3fcc7678fb11afa3c6c7f58d21032600d413f900887cb07840b282c10092466423443c9880e1012109c411081d07860b28aeb011a0cfc72182ed03c201448a7804d0d2a4ad4a7284950a22445434d85c5050e49f420f923526d244ea0f0c08d0662084c0b2808d067e0cf417681e107920b0488a8eb31bc2107c2a885b30ace1dda1e4c08d1c860d2e06d918b069507860b2808d06620cfc19e82e7222a448c1f2841f05ea3a2c76281e1079213aa1f2c08d01b61c621e4c88106c21a5c22386bd27920f921a5c2b901664652112c4b520c105960b28207011a0cc40b28203107105960b2808d067e08941c984b10dea099c2e0419981c60662112c08d0662084c046833115d60594112834b0e5e133c262906710710d2e04682e705360bb404d8c1b15322fbc58086a51295089604681650662089423a8f27053309741794165811a0cc40b282558406081c41c42258fc602320b2c08d066205942e0821384b20bca0b2c08d15d60cc417682e702ca2ac4179823304b209520f0c5b70b5e15bca3e4165811a0cc417380db1c3e0bcc17a82851d1639ec27541158bea544207cc6bd021e2d348a580e70bea13b2046caeb011a0b0417682e7022a0d0407c820325da01345078511044a1faa07cc2e726b60bb408a834106662bac04682c11c860b9c109834b0aee44a42a891c903c2076480f85990b4e504c07c86392246471c232804900821cbc52387e9083e3524a8884c5088e01741e4888120fa16e405c86050a2609bc14c823308e604ac35788ff02ce059496e44739bfe37e40cf842f1755119623491cb0e5e07dca88434b8682219428892110ca61192109c2ed022a0d04575808d05820b9c8cc80f90696472480f912304262ac4238c04908d1084e8e3833303b210442ce8401249a054410983c31e0608bc7ac434ba0ee129c5588cf90092480417bc35920e9084e7b78fb11e363fac7fc8e591d0a031c21a8866822b2bac04682c11c860bb417381150416080c976804d09c2144450781559c161faa08ac08d05820bb40aa834b0e0e0bdc6f0851100920e1423881ff201a0bb40aa834b0e0e023416082f71bc2144423882e726b6390c024808d070a07fc01882c109362bac109823701be0f9c08a447182aa0d2c38382ed05ee02341608de1066b012419a41159b8234bc08a8e90846f08dc53e433593120bca17bc2ed02aa0d2c3838aeb011a0b041739199141e03e46fd8ecf026a1abc0ad8d7d042742b4179415595d602341608e4305da0b9c19a90d1042644a42a891c9203e03e4891877502aa0bdc2d984c909962f5c81a872e85ef11cc2388246846f04d40978d9882ab154489485b70b62104420b856f0ace05440aa8cab11b9084e19a808d0582390c17682131bc21444258804924224154106841b0822101c8918bd703ee037493395110ce6) (q (ReplayFast.packedGroup 6 0xd02258d2a525c6225222bc1cd08ad121e22a8486894f12e42a18535157511c623885430a722c4a239c4631f6511c6530853514c511a6a308c850a6a31aa22bc1c114c90a1e1438457039a2b1a232c8811f2a47e222bca0b050e2a1a229cba116be506454c44259d720f0439c441d939e14fc52542438166090ca82440f984a2fbc1e78c08880f3a2c4ab81b183620bd2202c2fd29a50f969468e32879312d41a343ab8a9e45221aac46123610d3653b834b94b2196c52d4247848e273a1a4ceb5026a377a1a3c8ad132d0d060868bac867f3f3c898433da53e1092109c2131d410ce605b90d727590cd605b92568667124c9f1431998ee43a218ac6450c862f9a159c01d005e01ac86f83e085630ac41598c72857316fc631853915650ace1ba8379189d0ac61bb837918690a1e0e181c1179d091e52581c7141508a638186e284270edc75141e18a7e30da0efc74313f1076622b941082cb2914502411b9aa6150c29a89c281f305ec212408d9d5a04bc71d4079a47e13a2010c4c705c5002e005808d00f200840e482672682008493b828912c20ae406d80d31c9e3c649d084c309962492046c08d040e390c00580f9011a01e49f28bc7005a007424988f70c4903e6005807915ea0782046c013001501368428b4c8017002c3838079009a4a6c6f9808d069a03e4360901f040e046ca89852f092a467c14c829282373e9c97c40f980161c1c03c808d068e01343608df3253603e417181f30236321c2e295012295046e02686c100f2002c07c8fb705c503e63608df30a5e122497c939120ce1784106408d809a1b04005870700f2023419b81d901f21c4c97c901f040e3e9a046c04d00161c1c03c83490632023407cc6c11be64a6ca89914b0a5e009417193050b8a36ec9aa856d05610236284854f25f2023458886f4809b002c38380791cde013410388db0c562c8403c800b009a081412c82670fa62754161404d80f20b0c03c800b009a1c1c721804511b603e4101811b021e03a412d8a52823727cc97c40f99cde2792026c04d00f20b0a026ce43001601e4022918b02360a2419b82b901b605949aa804d10fe418407c41658e0e14242a790c88237462c005870700f20d2406b81d91f3503e6737862925f228cc8e0810e811b14242a782b2801701e4005808d1c86379435c824726c5023603c800b011a1ae49b8408d80f2002c35c93630e0a4314797808d0c3e0594329909f0586337c672820502362ba407c85cb0eee0c544d384a7042646fa0b2c6b926c6187c38290c526a9002e0058287040e07fc04686530d8237cc94d807903be480408d8b4d02ca14bc149411b80ca046c97b41658d820a640b241df80160a1c103862b03fe023432986c1253601e42448555272204144ee8f5d0c7a077c99484a713ae08a488a8c8716410a1e0058df32536023403c86c106664d54297828722950cce244810520ce2494a7c820c85db0194035809d01564f1208dc06b013a02ac08d841e8427034420f418592324daa005c00b030a18a403c8354830b390c03c82c3030a01e4022887f03c318ac0f0400b80f20b0c046818504262074721800b11024454022841f06b2461c1d882072315002e1098185011a01e435e83af22da445402282ed040e480400542ed8d7a4d546f289250d42039c143c511050d084e0c28e4305da084a18ad1150a42107a176c18500f20b0c0228ce50d7a2d342888d9a830b023403c81851c860bb431482c305da22042aa810d020a014418a83b1277248d405281ff0daa1bbc33b43158aaa0e1475983ab062a494c03d879a862b107420f86ef0ca61f0c89242ed8c7a54020c2c079058601e404681851c8618a4082805100f202340c28e0b05da04143148489062a404c09383330d8a40f42908b20866718a42aa8b21222a45b48c5843f24a50c5667c86c50e5d0bb6314809b18424d945af41dfa0ce249481a86a120de194c1b4841c830b155424486bd20ce19741619501021a18f4106865325ed023603c808d253637cc36081850e0a4314768914b0a5e0b8c2fb8a24830b02343608df3253611d403c8185247e077c1768c7f0a22452c297905a85db01e423a808d253637cc0c281df0d820a668a5852f0a05077e360923f09124e44082906720de463c9dc806900d64e2c31586110c0a4ef42688ab11289061623a808d030a4a6c31481df00f218a43398a3084530b7c9828344830b02346f9929b00f24014087802502c9023603c81850e0a1ae47979363011a131411482698c4a091e2ee86a084531c1479786b9022a4d8a046c1850e0a01e435c9363218a11d411489a7068e41dc4328305034e07940468f15013a0b0c022906119ca452c0878b4d0b72177401680e909da0be42ad83df04661b2427282471aaa436c5f6424796ba2d5c32d851884531c1486282c3008a043c0748cfa83bf1cbc1128cf8830b077c0c2821380f218a40f0c511141e3e8a0efc079058607840ef85c5008a080c103931b15d1077e109818580f20b0c11481e100f204340828185040e4c6c8038629040e4c6c2448e7907124224a8881de830b078408694cd020a08a4314807908ea0614440824704b207fc9dc923f06b20eac2679047156228d2123d18b1d660ec20c2c22903c2433c55a8185096e0964133833905e508a603c82c300f2043480241e180f2) (ReplayFast.packedGroup 6 0xbf457f820501061624900925305d21b8e9d28bc686370dac6088a1b00162e7c0e6853b0452277c60c86a514ea45f20fcc00b13be30645f68649143608a43528b9f03f21d6454b41f986d6304450d8b9f039a2fb429e89df1832192423a86a512920f2c57f90ab13660e4c35c858905d22f1c0fc8ea11f024e9418e831b27663c546a8458994360dac60890ab17f613d45cf81cd04522d7442286b3180e146e2ae85d886d72b24286870306d642ec5ae436b86d62a5c17f8703058a286c0e090b10ab636dc1b58a9705fe08a450d81c106561e844ef8c1917f611fc3248967148a2fb21b5c70313be30644af836a871b143c3f4436b8016277c60c8bed0aa61ae48a0836b1cde2fec4d98393180e129424182e91436101c611838d079e46ac2c4812d1c8108a61148b5d06122b22114c30505d207e60fc850b03f213bc35d82e114360bac5cf8e6f099a131c60881cd17f60bd409e851b180e4abc29741f98d760b8416f8a1b05d62e7c4ef82290dc61b9460886f1039a0bcc17a81f903562b3c5fd84f51d52079c9d992b10aea301c2ae8fa0959f4e44a2d85f706be173a566d46922152b260058b9e93bf2b240058b9f13be2d746c4820715fe0adc1518b211dba187c10c8c1e93bf2b244a482938406082c4ef82929593252417486b9159e2b2437786db159a17147c282031c9a40d2567c2e90c3e1b74566cb5d183e086450d800b173e0b041038e0b15fe0adc1518db302723b82564c2e916ba1acc0058b9f06121ae450d86df227e40cc2778bfb1822073429d85d90aba301c2488ac7040e2bfc4f49372958f17143504ac585d239ba2f8c66507ee3c3c182882f05be209c2f84ac39082530a55ec64b09e127764ee8bd5054e2b9a55ac2a3164d0806104820100612abe031843322192aae8b8906e950b002c1774a8189d213ac248907890172a0440581c317910c1e54281c3060e2f32552ce4311192a86032806b08451fe62de901b0ff2206c6f34a9fa6ce4fc254ec6a7278d14b62a593d902964abc17c852d030e31b407e946a951b135c26f9066950f136c26a9066950729f459588d294ff51ec13590408e7f4e2c39f45d58d721b92059c0b5014202cc2ea922e818303049da4a7d88560fa4435446d876611b2504c03900b252840628e8e8113105404449e1941227844e84a019b0232aa4f0c2ab054627824f7c9ef06122802504c2a70546282253bc267056d299620b85b683970a8c0e54a61a29a4efc57f4a57816e46124e4cebb076e3b0a4dcc9c91371292e5258ada94a716045094a4b8272362a4e2c18b138a0622524cdf701664512522c703203d290e00c8a9e946b0bcc1448e3294674ecc8984a318146484a512c64f2039283694381c303822e5a114c6bb0451281e00c920088733ba421c8ef0940b0b0c022820305270a4c85a49f38c4a1b824efc5c50d7e277c3778b33206a3e124efc61f0dc1277615190ae93af11242ba49cda616321c17942938d3e171c36082930061272e9348e56937726ec98149c5834637da4ddd0a11e11269e3608f4c89cb13942318be68fcb1f9457649998d761c0c37049858a1211da47fc6bb11fd25960248030914f191c32f88a69297191c453d31909e1161e2ae8587114e43ca2f5c5eb009242d24a2c55d180124c651b805717f924963398cb91ee924662a2932092031a947b6451b8906146a476c6bb11da23fe3818e2891db4ce405580a70d76142c86284890aea1b9437886a122ba4b04a2d44c199c207fc86f43cd96e20f348824485890a2c542a18a64867b0cf423a431191e221d2175c31105d50e369d283e2821302b458d838d0212130224bd1f5072e12f2246ccdd07ed078624b81e0890b14ec67641e1891a12140f047ad8f5a027a46ec495267501a6034806504d9236e35f95130a5e03aca0493bc896312c461748bd86220b7a03fc55900fe3ef238dc10b0e35121e32d83f70e9e121c4384895a316411a444c23d017116fe08285be819f033c8244883910614cc29c8ac49107321429f8aba84f700b413d44bba5f212ec9c848678016007a246c497153912162998484815b1234056437d8a6a0df2430c70720490dbe3bf836e84f700a413d48459c862f823fac5390fe920e60cd92f2903b03348ab480b864229123f4c48f1ab903f603480fc8b13150461440238b12008c958429382460a4a3f3c0c322851f96323864515bd1f8e3f285b68c9b193461f47d38c762c1a3e1c65b10891e0626c949a8eef151c48045cb8b96191c3228ad287f315141fc47438d7a3f6a27dd29905e906f60de8fbf09f62fea2e4c0a700ce4a6c032809d0b911ce68b886768e33401c86f47138bea4fb236ad00f226a139a362c2ff2571177e5a08bdf1682177a0e5c2fd0395170632385c08d5f42fc9f8469ba872090c807469585f2541487f4677a0ce490a044cc57011118760ff820521bd0afe02082be8c0b123c8108e128bbf0a9c57745cb95b219345b345378b962af429b8aa48b97151429c8c4082db07fc300408582da02122e0c2a710c116fe08692668b6715649d544058c8e1012290cae518a91466125905c8a073e4c1db8f8689cb118462142b185621e02270c031169a039c273445f88be2922265c03f021d0c8e0868323125d12ee2dc92a689733774994924c86eb0dd41bc8aa086830414086803122e2)))) (q (q (ReplayFast.packedGroup 6 0x9dc32b80d51a4e017405d90ef0e52035469380d91d12036c76e809d163a179c0248487005a05543124487872e36f41f38ebd1b69121606d8edd04ee0354693805d01b23a24052809d06b241d424284c909a213147788e111b2210f442d80df20ce2592242c0a506b241d406d8edd04ee0354693805d01b23a24777813b090a13747088487086e3bac1fe90370ace11d2243c359013a216c06f8a8712c9121606c8e891dde04ec06d8edd04ee0354693805d01760284778857f087a06548768bab02a6055c28986d51cc911a67448d91026a438c6da43cd82a20bd21c3ca2f038e270216ac6a50c86217a164d0d125124332156c42d019211ac3ee91070e424292146c5bd01064a4c22a83cc84570ba47a341bb8d6a0c2432f93dc8047008c12281ba84332234994420987b6013a0a4c6731f49008e005822b029206ec1048c4b00464fea104c1490376194c95f822a829305240ddc013045505260dd8531045608248dd88450106052435d82e903fe40d45e383db0e010826619822b051a23cc328820916c20ab47c28c2f04324acc16442ad84560ab41af8332855b0e5480b807d25dd082614688f30a6208ac8dd86bb02960be437f823f04121c62146cc33051a1aec29891bb04560ba425886bb213a0114260428d908a08aa0ddcaa908d208ac9fd82070376020c329853117764a4c22a926084574dec243822b051a1f2c43382d5153614c4156838714f219b4242937b0a5b2a7c55e4387845629c48e1828d0f960ab443a88f126f50a362968a9b0c9e14c4146880f05a90a369bd84870a6216ec55391bb27ae156c96c828d003a39e2146c3870a622a9c54d864f0b764f5c2ad92d90dea46ec1038e7907b60a321c3caa7153608ac53885f126f60c143598387071e2e0c2e084848be34dec1158a710d6616ec1fb82ac8b7708ac538887310a24d22296ca79045629c418486b30dd64dec15593dd090f196c156422b84560b54243822b05aa1b9c29687cb0d56409c2de82ac8a5b2a9c2e28ddc890f4dec55686ad055908ae9bd85bb1da229e415584870f961aec54d853105d214b43708f470dde08ac917913d25260ab22ddc2e9090e4dec3e5852d11b64272296c6bb155a1ac42dd86e7055a23c443a85f0890f14c45538a9b0c9e203c9bd84870b8e0ba429645c78d761714334452da6f629e41558aad0cbe3e9499f8f46890f14c454d864f0dea203c53c86bb0c3e1b5c36c8aad10f20c1456682de88e71aec17489f2860f1adc36f428f928e338c7da91af01e5080e183929c82cb202c0b241bd8c764caa084c109159606f463c85430d4e002c5ec82ff196e0aac65a863b0eb106f60de8207040506f623985550406194c0058bd9195a32dc32181bd17120c243598487196906f665681bd196e190c147821502124fbc89441bd840611cc0de925088e732d41018207196e196c6288cad0b7a4a8461042898c8a11ca101ccb71676002c5ec82030f4a1c5c65c92548407002c5ec82a30212199c56541db8c8e32f474090228213042400981db195a042400589a90e12257c101836d19ee082e2ab810b2291080e65b81091946076c656800b0e12257c628846316e232d20edc10903b5072e0a3892b1c450426084820700162f640848cb7041626a459d8647051208cc10181cb060a0c2477c8b890b8e30c2144ccb700162f641798305193a1e9438b8cb903f10426656810918a21924144828f846632b40058bd9196e32d465c82ab1c2e3362144ccad0212314417c813d029632546e186e518f2120c65b87f9196904266568623021203dc2a989a9040a020c711828f26ee54140ff82890a590a3e0058bd9196e0aac178828f212a0af44924109996e32b40058bd913524ac417982f5192a08cc3c48147028a042463c853512022cec102823d0a59240632182ab0d4a0bf481141098aa626a428481088f1308fc07b47598dda1ea433346e586da4be467b46679762295215dc3fd206e0aec23a91e707264f049d18d788bdf179c1c9459b86a60fb465492d300e5044e2a581131e39163e25583988b13070c29f858e89e3199c1e9436ba4120e9c7c485ef1dcd0c0e0ab8d5884531b0445e41f98c8e13c20dec00b0e1103be56481f9184e44cc42c87a906d603bc0de8229060514b6125822c845308a454b8553040e0c141148a9706122d7417981f505ea051c4a49101221206e45304303837a07e4613913310b21ea464e820715fd06f60fc8c27183244cc181884e81df0dac0fc8c272266213c3558229152e1ba437582fd15fe081c60c809b143616245fd81bd25f60db44d98eb7203e020c2d5859b0a5a03bc3c48c068b13213c29dc81909750dae19081f9184e44cc427881904522a5c608870906d61ba417e8aff223e081c5f68c1904362fec2ab810b1606375a1b5c1f9184e44cc427836b182221643d4820714c2073450d436b83f20c843848c1104522a5c60c890112be2fb2114c1f9184e002c5cf82ff06d6304429f8229269d0dae11481f9184e002c5cf82ff269e150c29c8bfb042a301a18dd2e5170508a61148a75183108a60fc8c2700162e7c89988590f520bfc103935314c107e60fc8a9700162e7c1b58229182107e6855800b173e0dac60881f9152e08a611489df18321a9453a86c483f31ae41b58c1117f614ec0058b9f03f215644ef89490636) (q (ReplayFast.packedGroup 6 0x3a241598eeb00c609c477a82770d022072138ceeb06ae034474480d31dba024c7768ef102aa195c13882bb1dcd09c601c8a7d07d21f743ed91a90f621f1c138838085773bac0688e89032a034c76e80931dda0aec76a827107be29a215dc04301a6097c4c485e716410ace0688e89032a034c76e80931dda10bc0aa80bb014a0aec235941507ce3bcc77a82b31daa4ed435791070c450ace9ce93eb1b4617e415946af814a0d44336d4791dcd188e0aa80931dda034c76e94151dea211c1efc5ed0cf90aee0688e8901263bb421781550fba1f6488382bb1bde00ca15dc0d31dba024c77680a504ee3bd415d83df069e211c2f68b088577034c76e82711daa09dc3368ef4812f3bc415d86231dd60d8404b8d2701a63b7413b82711dea3b549f5866d80f60a4204bc0970e561cc439087e1090e3b7406b866c812f3bc415d86231dd61abc76e80d7012d1abe1b082771dea4fac1f3829d1079025e3118eeb012e024c776842f02aa02ec336871d0e4a20043f095288cdb3a2401a81550d5d188e0498eed085e055431187dd0fb61c843e3866d1dba034c06b8d271d1200d4357d22323b61b52336c0931dda09d413b82711dca3bd476a866d1dce08e458e466d91a6145c3364381a4521abc1c0462382aa024c77680bb08d60fac1f48d271dce034c76e82770d690aee77882bb1a4e034c0688edd090e3a240498eed02aa02ec311813b0dab3644333c4d11ddd188e3ee87d90e4200cc0008058890f05540498eed282a3bd4060c0c11de50aee0498eed1de210bc0aa80bb00ba121c708819f0575121e02e80931dda3bc421780bb014a028c04e84871d1254fc76e84b11dd60d843339167043e39943118ee48d6b3bd411c8ef28c4700d476e815501263bb405d809d163a1ad4911871f0e4a1ca43f085bb282a188a35ac0ed1d161b0426884d91dde41bc356c1391b69199e0aa80931dda02ec3ec846b282a2c74311c3ef1dea08e477344b1806a3b7402e80931dda10bc0aa80bb07d61f9c23582490fb23b548b3821f1cca0bc477244879de2065402e80931dda10bc0aa80bb05771f145d587d90a2611ac1f383eb057505560498eed02aa0f1477744859b6a0bee0b08eea82ab055477942bba08a3baa0aac155014a0aec773811520750aee04983c11dd9055640380938176036c06a80d91dba349c744805d006a055477a8485012601642588667163a244c17d8ee926de121c2f3889f0e5218ac76a82bb04e23bac21990ee85f7055477a80db1dba2c74060c0a501460bea049c1551dea036474480d51a4e036c76e80bb014a028c38f87210e52024c25886671dde188c6da86ad01820bec77940c1806a4dbc21c84b5008e03047798ed50bde179c1f38989048a01d2356c6671dde00d42ca86ad26de011c779847507ce01d412282490bce262476a46ad8cce1324777466787860ef47738ef304723ba2258c195032212c47788e111dde0ef40b1409382aa3bd406c8e89012606540c98ef10dfa3b920b1c4dd1dd105860a981571cca03a4457409381b63b7406a8d2702aa3bd424284c101263bbc391876d01b23a2466283e708aa03bc23a86450aee3c8c0b08163266113068a981cf848a09242e040938982073c77580930be1073e06d81551dea13041b088b31641024e06c8e89096202ec06d8edd01aa349c24287230eda1c74049827504e23b9476a8667039e055c336c2f11cc9199e06d8edd054203ba311c71f0e52056c77f9163048a17061488ed489833ba438e8747090a055477a84c1086610e47758595099a38448b286971cc9130638e87b7074248248f6834f1dce3bac1fe93ea890b0354693805d01b23a2406d8edd0276364409a8eef1b6a039c26884cd098e134c77484391de2065424280d91d1204ec7778d91014204d46da84d1098e039c23481551dea029404e936f008e41b444691e0890b02ec04e906f01de0d3c14f90f682ab0354693803501b202ec0aa84c11dde1704778862326de121402c8651899a3642242c6231dd210ec2e08ef101b63b7413b80d51a4e017406c8e8901761c7424287c5031e3992311c4c11dde17042f8c4c91de117062608eef02aa036c76e82770cae0354693805d01b23a2405d843d032a3c9487787c5220e1c84394876706d64dbc2e085f11b6a056c77f82a3039d17c606c8e89032a0354693805d087a036c76e827709823bbc0aa8f250e42195c883836b26de170404e804509a2384426284cf10b6419c06f923f0061170606c84d11b210dae9118d9109a20dac77444c182aa3b9c06d8edd04ee0354693803500ba036474480bb0786476c38e84c11de210f40ca87c4898302ec06d80d51a4e036474481551dce00d41e191db0e3e1ca476e80a3090a39940ab916300e23b54122928c890b1c7c394871d02aa3b9c06d8edd04ee0354693803500ba036474480bb090a4c343e28ee5032238442dd83ed1dd6465c0a99163098116ee03a824909830bc476a44858142028c04e843b086e3ba477593470a4a092c83c415581b63b7413b80d51a4e00d402e80d91d1202ec2428ee90876055477783bd23b61c743e28195031e06447788e651c2203b404e921f0d822a3481a4487809200d458e85e7090e3acc12280751dfe0f9c6da84b50bdd055606c8e8902aa12c60ca81911de213347084155890a3ba421d80db1dba) (ReplayFast.packedGroup 6 0x179c1e48db5025638440adc1a502ab002c0f140938782349c0148e890126055490a948682ab00a474480ed07de0554122924b0e621f844358577001629220aac0291d124854001824081273b74693815507de0db422a809300d6107c494415587de1cac3ee883d2342091412485c11de9024e76e83ef00ba00a47449107163a05546da804524323ba40ad91d10d82024c26c84d120ce48fc270415b9c2226fc0ad902f1dea3c04459415b833e17c20aac13902563bbc708921909a23ba2076c431085e3bd47bd8ef081a30fbc6754029837204ec6c88eef09a206e46c880d1036203440dc813b1dde194421c8ef1032a04d46da8d9101ce031423486c1098e2db40148d2700ca00fc80380651dd2419c85691e504ca40d476a8edd1dce4dbc06093b48053039c5b684c70d82399477880c5037200d40ab80ed00da39940838af502aa061c014806b0ab23bac779859b0bba0e6c7734155a0ce41bc81a83691dce166c77540ed81da14bc77884b525f24dbc9c140ed92b614ba068c1b902763bbc32884391de2065409a8db51b22039c062800300ce06ac7458e5b01da349c02e80d102a6070c89a82f10a26382476a8bab0aca09f44028ef50fbe475c2258eed100e3bac1f5846a81db019c0bb81fb1c121e0c04340d1898e3a2c07380350d82019c7749067008a3f9c81a91e51dce4dbc1228d97241103068839208812f056c0b04093899213744df403389920aec774400382aa024c77680bb006603b477780971a4e034c0688edd1d12161409d81631dce087c00180c123b63b9439183270326501a10fc431085a10ac77a8ee91dd6135426d8409273d030604b8d2702c63b9c02180ed1dde0344744813b01263bb42c280d31dba00cc0aa80bb0006476ca8487250d021f8477a8ef308d647fc1f38f650be5000e0b18ee7012e349c0688e890066024c776809d006e36d40018ef501823ba48ba82b31c21000e0018007000203b477780971a4e0344744813b01263bb42c280d31dba00cc0aa8277282a216c3ee8e11220e13741d08ee882c703b477780971a4e0344744813b01263bb42c280d31dba05541388a090e4a1f84243409781da3bbc01980931dda0bec7738097137e186c0b140978522027405280330146087c7448e2f1dba055404b915285f70a4404e80a50066028c10f8e891c5e3b740aa82fb22a609141248ed5009226242f38b1c868b10ac77542fb813a00cc0768eef137e04e46da82b381ce137c26b8aaa852300cc0498eed07ce0fac1f78eeb267a3b9a10fc03501da3bbc019815501263bb42c291db02761c7c39187250e521db43f091831cca087c773829107ce0fac159429182aa024c77680bb01423af4039846b1b6a10ac17d421f81da3bbc01a815523b61c943f0871f0e52024c7768585006602841f78d6914fa3af4242416182c236d2076c2911a4e03b4774803302aa029405080a3013a0d1474485991c5e3b7410f8b1d06de3b9c1b58eeb0aea144c757436f9d12024c776838106de1caa1c0c09d014a028c7178edd01263bb405d883d054e11b43ee836fa20e48621b5c35b0b3201242f3940b1b7a163c1cb8697099a2f5c1b7421f813a029401980a301da3ba414883451d1238bc76e8d2701263bb41f383eb07de087c775434581260aec77642db9cca0acea108eea852303b401981550176034432882711dce010c1488059006e3bcc6da84b50bde01ec48f42918e3a0a4415942bb899a45d470842b382aa03ba148c7b7006603b4068865104e23b9c74480d31dba024c7768ee9085a05543408ef51de60a4477291ff0bda17cc8bf84ab262a3baa148c305064e4c341a2890884e33ba40aa80bb0072016438e80931dda1edc90c40ed899200ce0498eed014a3bc401985810afa3a2477780d71dba03b47748b1d099e131494541cf898a21ba076c0a1014602940498eed1de216047448f151a4e035c76e80ed1dd6073c1f383ef043f3b9c1ad8b1d0bce27ea0e7c0a1014602940498eed0b023a2478a8d2700ba035c76e8155039e09141248ed505223bd42af902e839f028405180a501263bb42c08e891e2a349c06b8edd085e055441e872b220e2c7490c83a71dce17b42f3862481db024c77685811d12035c76e80a10146029478a8d2702aa03b4a79929081db028c04bc24504924a3476a403381263bb47788155012e3ba41388d2701da3a2406b8edd006a00cc77584b1053a1f9a019c0d71dba00cc0498eed085e055405d821f08d61f6c39481cf1079087e0498eed014a0f9c1f7866c81db06540498eed085e055405d80a501da1f74401846b07ce0fac1f78eeb1dce493c9d740ed806a06e40aa80931dda028404e91070e42488c8ed8d91026a11a47778db501ce1b04263894f069e41ba019c0931dda10bc0aa80bb1dea03b476e80d71d1200cc775835707d611ac8d487dd0fb6087c3e384f080673bd40768edd01ae3a240aa80931dda00cc33188690fba19bc10fc155220e5482019c0351d12065402e80931dda10bc0aa80bb0066443438e87d9220e488c8ed846b026a3bbc1f38db506d6011c25a931281db01740498eed085e055405d80a501420a6c13b94150fb61f6439487c5043e459c0cf8ee51cca12c470880351dd603b42dd83e707de049c77382db2902419c8184271812e3ba4778815501263bb406980d11dba))) (q (ReplayFast.packedGroup 6 0x3ba426e8ef10afa022a04fc0111dde010c776849b0052000c1dc84890182039c04f85850afa3a2477881a90372474426f8d2703ca012c01a80af02a63b9c0d881ab1dd5030606080431dda38440148f4322ea41c4071ce8922ca218c73240c180223bbc0218eed077210b41cf802900064ce40608e1109d615cc2b880b904de183474480c90e6634b40ce8e651dca05cc1898f608183004499c8eef00863bb4001809f0b0a15f47448ef1035247442b881eb01720c5c836409f80223bbc0218eed0772022e0148a128097486401e83ef0f5900460218eed00220f9c025401180863bb425a8ee70782126c0148a130072528438e871f0e8e1ebc04f837f1dd2004426484d11de2157c08c8e10809712d4773800307de349c0858086808711d402580430cfe022a057c3bd0113466c911404b87ce126c01484b51dce00e402580891dd24dbc04f87b50e4a024e91180591a4e031c0c08edc81131104898404b9dce000c0258e8880870f9c24d800300863a240448eef01160ff4775809314e63ba2049c02900060ef41ab8cd720a23bc2045c489218d022624d8003096a3b9c025c04b14e64dba025c0c5007200a402c871d0e3e1d1c3d7809f06fe3ba400884d110963842021c5550052010c25a83fd1dde3bac82984af0a523bc44318e650a2e28e450884fd148213cc51940438dde44c421f80f920ed00a600180291d12010c77680891dde26fc09c81a51b6a4744360804b03d642e450784891f7244c2025c00300523a2404489bf034a3bbc09c8db501ce47440458e650d82012c6938035017a010c776859d0b563bc412d815502a6410c049906d242a390c76e8fe7043a361477a8ee704ee166c2c98eeb1dd20ffc1b08cd48127168c2d5859d25f212242088fb91e09022e11480ae811300a474480431dda169c0ea80291d12010c77685a7146611d42ac8ef30026081c4f5404b80863bb404484031dd6105c0148e89009605d4732817b1b6a038c0bf8153025604e47088eef22360584266918d246e3bc47728edd086a145c13a80c70e190226044804308ea3bb2044c0291d12012c0bd8db500863bb42d381391ddd012e0218eed00523a24001804b03ca169c77789bf027206e46da404b80863bb48e98ee700523a240c681a30352069c0d28e651de23b94708805f025636d40c088531dba0f9c20180c704ea3bac1a984350e6a32a2021c0430112012c0148e890006022c0f285a10aa23bbc04386ac8117010c044804b00523a240d381a5011638440f3812b236e394c6da4043800602240148e890282022c02181e2811700a474481a51c22012c4df812b0b5236d4429901f21a5010e0a085770112024c774842d009611540148e89100e03240ad808b27ea0f9c021846b1dce03043ee415b8096050438384148283024c77480291d12000c04481e5034a38440d18e6500be069c772818d20ee2194216804b08aa201c064812b1b6a214c72983e71dba40bc13a8ef5221a19ec883923a8113024c774842d009611540148e890006054c0bd817502fe36d473280e3100e032409581391c223bbc0d2808903d605840ad8ee706a21334778819b1dca0e8402f87b9220e1d4c8869549028209bc77a85171e2a112c775419b82fe46346f8833b09a6131c59080410bca10548f2416183361334778415b8192056c8c692371dca3d2c76a8b210bce42b20adc00322d5022602580291d1205ec6da81391dde05fc00185a90dea02248b58ee68113012c0148e8902ea39940bd8db502723bbc2cc8ef10b5215dc0448eeb0a2e2a0a044c0291d12012c0bf86f502f605d420680888127012c22a80291d12000c049815b1b6a214c0bd90d30ca606e44df816108161bd42d481d58016079a0dcc00b11310586869817b10a6471488a885c8127012c0148e890006024c6da815b825604e43338e1081270d64429817b21a6106420d82a5034a26fc25a8207132d012e0498ee702c238440dc80b5137e04ac6da84b500960d644cb907507621314563404b9a4e00a474481b9034639940d48ef11dd2115440381611c22090477580931dce26fc0958db5096a011c07281a71dca056c05380ed016a030c12e815303aa3d2c0258ed484bb043c45680eb0a5509061f58d56837305840dc89be843f0fac82541b982b6058470880291d12000c0958db5242a06e405782f4837300a474480931dce056c22a81611c2204ac6da9215096a011c0dc85a10b3249dc430810f0bd2099c89141b982b600a4744834302c23844001812b1b6a4854772819d1a4e030c0f2815302e6268473280e503723bc42178f4b1daa097400941b98186017400184c91dd210b47a58ed5050a39b43388ef51dd60a0c88892e882c305840ad80291d123a2c17a81a5024e009419b83351db505860148e8902c2056a0b1c35d06be4e3a0b0d21520d9056e0498ee71a4e00a4744803502b6054c0b08eef137e0f1409c8db523a206c40b18b2083634fe41ac8eeb29523ba20b1c15b01263b9c0b08eef0272058c6da41ab80d641ba0b1c5e70216265a0b0c2c302c238440ad81531a4e024c773803508aa039c02384d309a2131c8338ee9100e32cca548eea82c3056c0a980931dce04ac6da8b21096a4c246938ee90bce36f4312835b0bda339c775415b800600a4744816102b626fa0b0cef30006024c77380291d12) (q (ReplayFast.packedGroup 6 0x97c53f8edd1daa10e4916406d807a349c0bd8e8902ee39940c7805f02a600442bb80291dda03340e8876f0fc201b4774842d21da201c039846f053e0afc76e406d807a349c0bd8e8902ee39940c780110aee00a40a98eed019a07443b787e10aa6000c036916b260e01cc15f9227164101ce1f38409068a11aa036ceed078a3bcc77784b5261100f600881530aee00f477380991d1201b4732806700e63bb40498807078a0d647778c491b79024e05e80292446024c3918ef10eda0b72039c06d1cca0264744803d1dce00440398eef096a3c9c20885e9072501ce03380bd02a615dc014800300e6387c77483bd24461c7c39187290eda07448e681931de23b942218f551d263b548b18edc80e700d405e83e7082201cc820872d1de21db48e6406d813201b4008855323f5026601a803d1dce011c0a98011005205cc73280991c22474412d80af1dda058c0c6817f07ce0fac1f18eea831b3bb41e28667100d02be05e8577005216742d390371de23bbc77580af1072145c774826f113a110476b40998052065c04c859d1de245943a487532846144c28b90371dd502660728197005247c47768035017a00a4393871d25d201cc9118eeb07ce0f141ad89a51ddd00f605e801101323bbc0cd8e11007a0db40a985770052000c76f8eed0b4e3a240c68ce883370264777803d06da00440a985770052000c2668ef11dbe3bb42d38e89032a07440c6c76b0ed21c84394922300e64dbc1f38e1e8133054c0c68e110132058673284ef007a00442bb8029078605fc76f8fdf24460f9c7768eeb0e4610fc3b691831d1216748e886c12902096c82284e28133054c0b98e8901323ba41da816107ce0fbc1f68eed1dd6334c77885251855058601e802902fd02660b98e89031a384401e8153002215dc014809907ce01cc396876d03a206540b0409982e63a24033803d02a600442bb80290006066c03987270e5a1eac3b681d1013206540c98ef11dca11349a38f551d823bac9b5953a83370fbc0d38eec831b00442778961007a054c0cd87bd0e5a06346b480731dd23bb41f381a78882000c23c419b82a600442bb802920e21db48b28ce91cca05cc744418d86a20ed401e85770052480c90783a5074247b47768ef10bda026421d8eeb0b3a3bd47448f57048a486c76e82491b463b520bfd223017a48820b0c4dd1de105060149223164244546934093819a00a401a92230e3e1c8c394876d00e64ba48c183e705b5010e83992188067000c1f383ef010e349a008c029000600cc773801102c23a240498eed29421c743db874724323ba42688e1122ca010c73240938282058474480331dce000c01c8a731dd2024c38e87b72412414c21c40938052024a0b0c1410052058400581df137905860198ee70052054c0b08eed02fe3b7c693417f8782054c0bb8e6500be063c07780cd0052000c01c94a122561c7439183210eda074422e87c504de0a8415e8edc82c3000c062817f1cca05840c6871d0f56414423a847d26463bc42208eeb1dd20f9c7a2418d80663b9c01c8029028201620b0c0331dce00e40a9802902c105fe0198ee70072054c014817702c3349c0b080730e561c840a0922282c3000c1f383ed12fa28c482f8eea828300cc773800307824dbc5398eec81c718ac77940119dde004450780e30d863bbc0198ee70052000c797870520a23bb41df94a10e3a1c8c3db87470fe248642838ee90b0a13747448e11035245940f481731cc9038e3618f2f0dde1bc43828ef11dde00cc7738029000600e41e1808b1d12038c2be8eed067a404c01f817b2179038e0148eef00663b9c1e18a12811715fc6a591da806700cc014847508be3bb2019c14101c600440198eed08223bcc28880470dae4f82019c14101163ba401483bb02c23a240198a531de10586014808b1dd23d0c83880c9077610b407180470022063408787bf02f61c940aad2231a4d05060458ee90052000c77783bd02aa0f9c0a0907102c23bb4216817f01923a240c691070f7e1f74392846b244615f46938ef102f606a400581e8831b0f9c0458ee9008e0044014800323da0e847758007262a0164693871f00861ca4732807322ca054c0c0d0571c2105fe21683bd24161f7488387210742001c8ed41618052104c1fe8d2702b702bc775415581163ba41de80110052000c80b835b1dd602bc8f68d270f7a214c93681770eda3a240a98e65239a063c77891f3167e3bb2071c08b002203ac07380e31dde13a435c8a0e82831c8c01483bd1e86488c77684131a4d038e0088a430a221ae42f088e8818327a43398ef48117011c008918701163994060809f01be039c70880e301f3171472640e3832e0d64014888118fe3bac77891650a2e202204fd337008e027c8c340c18022011c1ac8395230e1564a778011008e461c1ac8c4881170044045409f86b239e2045c047230e019c07483591892011c087404382e617f2008c02900863bb40088eef078a284c04f8ee901820d6425780431dda0044777808b1c220f1401480030b0a15f47448ef1089a06a463f907501c639948b290710e46488c693817b03c9038e023806701d223ea060c0431dda0044777808b1c220f1424d80291dce2644a50871d0e8e03042c280e2818300a4a5087230fe21412045c0111dde010c77683c500223bbc0218eed013e) (ReplayFast.packedGroup 6 0x390c9e0903482af0e4c158834c82ab38247e0414194ae457c06d922f0f76160a08ec00b20861c248988475205a3f3a08ccec7076e3afa087c61f060d03fe3328e2725aa470a076c0ed1516358207cc0f9086a10f47ea40f99fa610dc7f040ed939e2a6427c8ab281c739cc1818eac819b1ac49ee40c180562d92028c051073102f68aa8e69157d02ce937948f093102be32d85590ca60a3204fc50b0ba902664c992b0812f1154344408b856a36543dd40899f2228d2039c551260d01b612c8a3480b328bc02b8bf2808f0ba415482fd0642091415b8cc903b5010e32c82ab0d0900fe17e82a306124f72012c02500562a2201ecfcd1afe0fb47f74033803e32e42ef8f4880531ecc3a280fe8023476c88e8f228007000c1614007a3c6426a001c011007a001c77380031c22039c0148eed00664be402c84cb1a4d00a60218ee9088200a477980031c22010c77484d9200100a60218ee9000e01b401e801106c60fcc456400380863ba401e8029000600b407580e91cca00fc0238eed01261cdc0a04047800603a473280071dce00a439b94a0807f03ac01680431dd2001c773806d1dde0efc04c4003800e3b9c0368eef078601cc73280891d12001c773806d1dde00f400885770052000c02387230eda460c6938065007e5124043810f015a05b2044c0731cca00a48b290710e46001c773803d002200a400194a124463bb469385ab2892407c0434073800e01b401e807310c626446ce407380e63bc40cf806d1dde001c77380110aee00a47448039008e022c38e87230e8e1db408e81d3058a0c8400f4073800e01b401e80110a460fcc6ce40478072476a021c0110086001c97c4043807a011c693803f030201b40888073000600f40238d272892194c1cf80071dce004401484eb0ace15bc0fd90411cca010c776404780da0e7c01e80110aee00a40238eed0112384427585670ade167443e8e89013e3992044c00700da3bbc77383b50052025c77580bd0866496c2f680c080e701cc7758003007a021c69380071dce01b477783b500520222039c003007a021c69380471dda0e7c00885770052025c708807308721674744809f2932399204fd2e72305025e0238eed00da3bbc0038ee7076a00f4008802924461c743db920f1de216740d991971d12025c0b04073800600f40438d2700da3bbc0038ee7076a00a490487bf0e4a488a023c06d1dde001c77383b5007a00442bb842d0066030c9dd846a800f01b4777803d0052001c77480471dda474c693815b008e4f7c7764047800e3ba40368eef007a00a400183b9008e1f7439080731dd605542048086808f001c7748047013e01b477783b9085a00442bb80c908d60f9c80b409f807a22b2039c06d1dde0ee4a7840479dd201b477783b9085a00f400885770006011c1ad80ad1dd649b469380c3043d011e257849b1dd201b477783b9085a11540088577005214143f687ef0f6e1f748f68eeb00d6159c023406b9c4a16ba023c449264e4ec41f38d27018611aa003c0af00da00f400880071dda39bc04f84af034e52140714007800e349c0578047007a004402c83e707d63bac0358447196640ec04f909323cd0166014806d1dde0f1491187250fc21c8c3b680bd007a00442bb846b085e10c42158ef11dea3bac762806b0982399476e918301da3a22003c06d1dde00f401480032892021c8e9840907ce3bb4775842b01920f1403987dd0fb61c843e38059000e445412f83d3164208e40c240af8052037c07380e91c2239940cb80af1a4e04643a887e100e700f48e98eed0006021c0368eef002215dc06483c500e502be1ac80e71c2203a4732819701d6037c0368eef00520464838872324460f1404cceed1de6024e220900080db00f40088093013201b47738047096a0d6404f9187202e154432780f929cd01b60578003002202646938035017a01740498577005201b477685a70b2a11047448ef1032a0334775843506a60fb40ab8e6500ce058c0e9817f0f9a1cc4059873c82ff0c84775803d07a2144c43e81ad1dca0c9c6ca8edc82c702f401a81571cca019c1f6819500061da43b387291e2202ce6d8826f053a02e40598edc82af055c2cd40cd8126073c779406d812601b421785f0815f02bc7768093002213242848ef1085e01b47738047040e461a057c0030022024c22085fb1e4d02660088003007a021ca248653012602bc7938ef11dda10bc0368ee7096a4c247794093802215dc0148ee901263bb4403842d019201b477384b501320f9c156846b0bda1f743908ef32446349c20d85510bce4c1c31340af8b22165c20a409980da3b9c064803d002215dc014800324da405c693835b24463bac39283eb2a99024e0498ee7007a474c69384b5008e00442ca8ef10b4e3a242cf8029044a0dcc08783fd1cca515477581570a2e270a049c0110b4e3a242ca80c508723ba401483b70072016438e87b7241101b601e80110aee00a401994a122de21aa01ec0110aee00a40a9803d1a4e05ec0bb8e891cca063c0368ee701263bb406681d10ed61c84a50409380da3b9c01e8d2702f63a240bb8e65031e00440a985770052000c01c80c503a21dac390805907864dbc777844108f2105c793406d807a349c0bd8e8902ee39940c781530022000c03684131c3e15dc01480c503a21db45c684132a2a))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc1538976836303a40b98d9c835b0b0c6f6816c8357002ca4541a785fe47645d841a18912366a0cdc203054e065e0cb89b713a2071c4ed419788ae20ec52e4193870e27f20c7d34b041506363d0881907824f2a01cc9e90ce618847f18ff71f9a10b490483510f72441c3d787dd10d615dc0c6849b00720dfa0c6c511141e3fea0c2c6a523690606233864327024df20b1c65b03f104be155812e808718ec02140d3943206044e980d302c6279c005803f13f1058e06980ef0302274c153816303f2210440c93f1008e061450b861f1ee20adc11541858302274c07781f910921ea442090d902c6114411982eb1c5627e20c0c00b01de27e40bfc2071ac6011a0b1ca1d001627e4077816185561f4a0adc4ff09f201620abc50f0912425c1f9854f211e4f542ed914082ab20642eb4143940a171465341418912419c1a0413d85e60bd416181f52616053c022887a807f1acc01f404b8766012a012c019004904ae17e812a80f3124c03c412f8c8a4e5a095c647252d047631d874e822f390c5b5410392be468c02340eb8a1a15b458b9400811b0b7c17081f3011a4032071ce1315ea179c06bc2c1019f2334378913e81371aec17490bb213a041c010d1ad00424792023c0d7008e2d5c04d83091836033c60580e31f3242a45488877215620445fa90fb1429038e02380ef16ae0aac0678c0b01c62a4417f8b81182d038e2ad8dc51289033e023809b18362d5c18480ef019e2a440718bf51bb6150c7f2863900e60c52071c04716ae0c24077893910f24f4c60a40cf808e026c60d90ab17ea011c04d8c1b0e062d5c07780cf15f22cb460b40cf96ae0c243598321203e211460b8be7180253141e788711f761fdc119943324e9011e0678ac5008d037e38182e911fe266416180d191b611ca023c0cf064203bc60580d105d224ec02382c315f20aac10281ff01ea037c54882ff277e1e843ae8f69027a0bd467d8305182e33249ac40df85d20b0c07a86bb127242ac0278a1517ea4e9427a89bb18022d3459e40cf864203bc60d86a30d56033c3638c0b0e12034442c885112761ea495188a905563ea457c90f5152253dc27240d1981624e401185330a7e14f46008a9117ce052c2459259223e538491283db05f2481c08140cf8d56033c951913701a2035e0058b98819f03bc35586c7109a404406780d7060a2fc2067c6e701de1aac363884d2022215438b8577126e2a442a28c170cb60fdca3b8b070d0606842178275019d035e95882f3180208cca2f8c1681a30bfc54880d111e9034e32d80ee81a31aac363830512724ac406882f318020df45fa85092722477497c835f03fa2c6a068c3050df21aac36388550e2e213c86c80d115f2495407740d185e608cc17a8145028e4ac46008553127208fc11e8c1720522f9c3298083049614648188426819723c43ca40c7846e0b3c1a440b38b4e28ca03dca47025637e41e08dea806b38b40958dd0805f003c1618a851c8618ac2ee8ca6801f003c017814b25fa390c00582c1210621140658bc6805f011401e800b006a0b04017840707ca007c67185df1d2a388409789e314b6282c52c8b2d13ed00be00793b7006a0304160803d1c862234314807b005e2734590407b801e00d40608e43058200f473c89f480e302cc03d83d91c1100d6122800f276e144c01e8e430582081c0ff862b1e8e031c06890ad04c208f46ac803501a624bc018899706e614bc06f8e731c76065c0a187570e5a20f403889af023a038a069c62b001e00f4721802d01ae21ec1138b2081a30b0472182f305f203a401882c91641003e160800e8067327417e8e1d0f41003e01e800b006603446c4800f1b3a03ac4f28d9f04a9003e00781f5008a390c300827b01a5035e0058d89007a2792069c00b01a2362401e825481a300cc00781f51c86034429780cb0c01034601e80d1277a0952068c033001e07d4022803d1c8627342f686bf1bda0b8449782f111b60a648a585c50c0e42b49008fa51e8e356471d8f871f26140c7398277018e01741a88197104100ce00781f51c864d7c01980cb83ea00f4046866b04a9023633589cc8067003c0fa8e43008a4d7c0058d89007a09ec12a400f808a00f4721800b05e6541417c80cb03f6218c074810b001e02346c48e33052e27946f28d9f0065023601e8e431fce27d2007c15305e600f4005820726ee18ac1c98f291e8e35647568f8722c600d4158872b1e562c8400f874b001e0b641628e3b011a045a01ece4300160adc8af8a57007a0b0c07a804504ca096410381ff05e60be451a862b1c1203a40a08d59017600c47ce834f01a6035c43e815315ea0e4c7c389af0ee63b7c15880d1073a2f8a06bc2c3008a390c0ff80e9029621ec6ce867308ca3e9432089e881a70b0c17c80e903fe01141168d9d061e032a01ec00b056e295c8af8e43150a05040aa80d701a6207c17982f905a20b3c10382c114ee00f42518157259200b49238cdb084615545214157840a07fc1608e430932116c30e93db043100f600582b7048a390c8af8a57150a0554069881f040e18ac06b82f3059e0b140a082c1139608dc10281ff05a20be4051829b08be49740ad83ab007a054443d8776807b272c11b802d27b60f7433c803d02ae058456b825128c5058651487d3144d00f67008d7f1da6397c01e917a82b7) (ReplayFast.packedGroup 6 0x1fa404585530e06043c08588810122049c0c5930f08b102460c4809108b1042e0a9812d024e042a096c67300c601740028d5f1ae235dc24e8318824f154c381817526ea1f8c448408b81160e4a085c08f0012017c031810a823f468c08f410b9cfe36843a08e7680230044085898d0e06022c1c9811f92be047a045c5e320650046085898d0c7200440458177012a04b415b8126825b015c44782a3110d049e031805d1a86351c1db92cd1a89025602e80611212237c496892705fa0a8ca7f8a9c8117154c02f805d00c202540c38d0303ba22940458d01045e341204ac0110aa6041c381850d012900464c687030a1a49042a9857702a6018c02e812d024e05cc2db84011ae200441e18d5e825b154c0bd8a64824f017c02e8d111a1634141e181ce812b214c887401180020254031805d1ae2004468f411f80c6017403088e7122e266c4ca812b205618ca061c6331369021e29f853d117d01d6031805d00c2467496b863280d718cc4d8404b90ce1aac025864b272216e4813404b848a174443386c100960b9c7db88bc8097091402582fd061a01ac2b08a6680d7219c02582fd061a192c10885b91bba1b0c02582fd061a1b2c42788190e124f2c88f83d700d62ee43e08ba280d7086c5828ba48097008c325934e80774be4284912904560094244804b007616bc8e880748077012c0128509007611dc89493f721c64aea025c025042a44a411580c2807700ec10a865322524be42848489009645841fe81ed20fa01aa025c02504560854894804b010e030e2b7887d12ad021e01d92f9082614241159129091216bc0dc8075928e04fa025c03b0ca6153c21190410a9e00ec3298423045608548ee92f90a12009495d8e15226a4c7401d80ad00cd00ee01d80250096474403a84b5018650bc27581a9010e49344318956810f012c11581e680eb012c11592f903cd012e01282ef0076021c11580250912012c03a84b5278212dc061942f023e04b49268126825b0cd450f90b708f23cec9689424824f049c9fb83cc824f01ac2b783cc823f08ac012822480eb012c115802525f20892025c03b010e08ac0128cc1009650bc97c811f008e469403a88670c92114a08fd42f25f2346c115824508ea047c753404b810e346c01d822b004a0914752804b1d4e0fac03a811f823e3a8c1dc858d1d520f24750411f8af2030e1ac942c8097012c23a822b004a4be49e093f7048d01d64338bee8097493423a403b804a08ac894812705de079c1128da9010e346c08f8ea300963a941ab803b048a11d475380c307d601d4395910723aa253a025c025045644a4093812d044a079c1778087023e3a8c68d849b289e3a840258c2b1d4d04b61778e3923ce288a08fc22b2252079c012824509a213249668e071d56067c6d480e11a3601747528435023e47bc05d80db143e3a5474f8e7104ea439a08fcea51c0e3aac0cf8da901c2346c01d81591d4e030c9c483eb04de01d4395874b1962047c1858d291ba9049e89480870456009424492e126024f04096819902a2049c0d2813e824f4b849e0822b260212240128087225204b40cc8126834b0cd417a4199816a25f49d7813f1d1608940d282ef02b305646d48ea71d56346c73081991d4904fe27582f709cd04b689480870456009412481b3035206bc17782251b523aa468d8e611c0e04b409f4249a6024b849e0822b004a091e0a88956810f08ac0128247010e287c12f82f2848f009462942418d66047211cc0db08ea194c19e422b8216002c0128557119a15ea112c8670439063e1ab84330751046692892cb2281019ea478030804b019c10386c109121ce40c78067040e0094360848900164e4439c85b925f204640f3862704823ab208cc00b09121b041038067004a1ce497c81e7272219dc1b29067265216e4160877f25c238e427786270482046476480470fe608442074067840a089411c80670582269a033c6c100ce494411c822502460b943298555134e268c115423980ce194c2aa848925121b04833926720d60274550879b049d019e112848925121b041038025072e08e425f810500ce0b0413389e48483087455f8ff11f2d08e624492890d821bcc11c810500cf41bc0338cfb00d108e62a4855709124a241038b87044a009411c8aa5045200f49a642398016079c03282bf243a4de44469079024641642ff82370ef6034a112c4892512081c11c855513f612243608207272208e42aa85570a9209042a782250bee0b0c00582d303ce36ec83c8b3f0e5e08dc0694241808a04145524239891208e425f8e430b7d08e62448207284e002c94483970ca64154115824f0b7d08ae01291290e1108a6360812311ba0bc417240398c4200e44f486731fde3f341f48ff6844b48fc86186110b9d05067e583c11fe9009601282250bc24e42012c025119a142c36082e911da0502012c2250a161b0424486f10aae152486286df272245c433b86c10bfe17dc38980250eea13ea112c50b28b61bc485d421f80320124a14886d02a10876143824682770b0410c4133933a04cc09d4219892a18444d3420b85d2003a0fec6bd075907ee051915a827704ec70741eb89fe119c2c441e99d1643f427541e58922403a0f1c5e71b09056e0ad8c0d09ea2fda0efc4670c610756073931f11d1074e50182ab149d07466c3896e839f)) (q (ReplayFast.packedGroup 6 0x49cc77d403b805a00744d6803b12ba0044033800500c60184468898b05fe15142a38f5b2596266a033c703131500ee002808700762344027c06300c20bfc94087610eca20c403f403b8c7e2572016c01d001624744868921001600140088075259e245200ec0110016018c030854b0ca64c1c00e8915123a248431d86330cb6436442091f71211007624880110a96194c983806300c200ec00e804f0d161a4435886b302d6020401680972512008c47e91fd120500b601d801d009e1acc358816b01021aa4348868b0022152c329930700b6018c030807d0122008c8fe80b0803b0044005805b00be01740158019005a053c805943512ae01c400e404f8076156c008854b20aa194c983800b00b6018c030806b0046025c03e942900ce2e0c29282f10dfa53847998091009d025e28580ac80d70014031806100d623444c589ad090201f417f81c70eca3d6c40a899b012e162a035c06300c201ac416863280d7233c4c382ff038e042a01dc0110a960014329930725b214a41ed807d00d6030c01d88cf130e0bfc0e3853f02174a043ad87650ec6404440a87a70df6445c2c540c38a960044329930725b214a41ed807d00b6018434586910d521ac4359816b0102024401180b10cb606f2058c011000a233c4c388fd2502171c3b28faf132901ae2a580050022194c98392d90a520f6c03e805b00c601ac35486b10d661bdc0b580810122008c31788cf130e071c8599280812350a456040818022001402d82ff11724274022888c80fb001402d806300c223444c589ad05fe14fc7ad8201133501ae2a585290022001432993070076233c4c392810eca20544a181eb115500ee1ed854b00c6018431d86331f76196c86c830510822e0ca148011000a194c98380810016017401d8427071e502a01dc455067e16d434383271a45004600288d50076004429f8543131e08544b540118016248c4da800511aa0bfc02f805d00c201ac477812b0f1a1d8c008406b80d626c203bc2ab283d01ae005892300c6018400288d505fe3d6c103899e8077001446a800b1246017c02e897f0a720bfc00889b50016248c02f806300ba01843b0875b0f164264095927511de25ac048803b131d00460b781c111690016008878510560014031806100d626d2008c005002223bc005892300ba01840854011800a017c02e8061023e052c4d880111a06343c4da92170cb6345a008c0050016047c4d880c3106221d4008892300b601f403b80b10ab615a42b58e8d0172241411e8582823f00144bf811f0ff620c44d880c3800a018c03080c2824f020c02d814b212a4bac68791df03ae0f64444411f80220014005805f00c649d401d896a8023001408f88ef0022241402d812712fe15340a592fd040a072c11f849900ce4fe459e4127800a263c0058923116a047c477805f00c63bf42ae87f7101a08ac87d896a822f0bf402e8061022d047e005800512460bf44c7805d00c222d415194a50f421e1c085c12b1369004600580051246263c184810b12fe004447794ad15c10046002800b12460c24085897f058a2112002c00b0022001208bc6471c69042e02f80631dfa44bc7af4005800a004a047c05d00c226b4095891c811718cc48e407f8c6a1a34376404f8cbe05aa00ec2e91a0d0016085808b000a007403f89d7009d01fe02f805d00c2028405a81451a064bac7bb82f4809f022c0858005003a156414a805f00ba01840278d031a264bac0c4823d242e4ffc68b80fd00fe0c7c37c8d0880ff506c9d991bc809f001488f808b02a6023c004805d00c2013c17893771a7e34cc6fb86750db6346467a81311a79013ea6c804f014602dc08b404f828e022c0858005052a013c03f822c809f00742ac911f00ba0ff421f893504724ddc02285b3237a46249d2941b0d6e1b348018d2e803b0a54031805d00c24d4469c8d0f047a0bc48908d5b1aee40fc02740058216047c045805d003a0014085805f00c6018469c8d0f05e2356c09493b30316347c2988557025a35cc093888f1136224c44b88ab064a18fc139412d80be018c02e80610df235dc2228d6f0b0224544a9896d130e0c9431f8e748253022c02e80631a1e018469c82f11ab60514085812c824f018c02e8129026e33f42668d70803b049c00e412d80ba018c0308d3922ee15d46bb804f8df235ca00ec08b1a1e018c02e80611a72051c11e823f00b6013c02e806300b6007419981bf06ca05ac3398d67044e34aa093c10b023f43741f1410b8116016c0a58d0f00be018402e8d03047e042c2a6814b265e1ae4334410b84124bba04ac26d138a0b045e3408b9256052c045409180be018c77e408b810602542ad90ab0216024408f89ad12f225a43ea808a823f017c031805d233a01d43e78ccd12e9042e02f8953130e262c2b1896c812b025402f806300c2042c4c3898b12da18cc41987fd24ea42ac02c410b81060244085897500ea25e2085c06300c2157412f8f30812b020c12f814b0f2e0f841f180b706ce506c719409180c625744ac8f0d02962542045c933124e250c03a80ee8023004404587030aa61052045c70329ee154c3c7809123be50dc966808b286e4b3469b870300ba01841c8944f185634d469d85ad07663914493409184c22632045c5270a4a4642008c7030016047c286898d002218e43f480950caa) (q (ReplayFast.packedGroup 6 0x1d403b92351c86086411086090062540480c951280ef1b0491a8e4304324ef426c906f058501d63b9807500ee18941d880ab052501de3b985ff0c0613649de40758ee61b04314862b0b8a180c5ee8e431cf101c61c5806280d7287c0444067903e0bca031c50f25bd018655a8bc280bf0a9c1558ae280bb08146e340118c8e071ca65801080b709844c4403b828e2372019c2b7197d00463d088a8801b296c0198a5114b20d2c2de8011001a28aa008ca5b0066294452c834b0a5a278c32186a5015e273c47880110f2a0bfc0058a0a8023296452d803314a20d2c29689e3015e273c32986430dd614c4008905524f2282c2a1853905561c5451b8a41060a081418d4011883a004401140338696002c505803313ee081c01f89e28067296c0198a590696002c50582ab093e04242e2803b1456081c4f182fd272228dc35385411295013e0278e268077002c01d404f904a20a486c88751e1d00ee505803b040e0bf44f1403b9416081c4f18a5b0556296459689f70076004404c8a3714821a9c29a81da80770d2c505820713c6296c4e7803b146e003c042403b8d4e150c202403394b618ec52c402d86f60554420812e803b18ac01e8f728023296c52c801d14a200445158029815e03da00ecaf51c26123c103800b150a179c25585df056e528c49240118696296452d8a510b7a00369508a1c80131a94023820700162e8435280470d4e24c458082a3056e19743148cce800b16a40f340018012213c3e88011001a00044ac864900c601744a1837707ea11844d6400180220014000400d8022000400289ad0002003419086c300ba0184899884f0eba1e1c09588eb0ca600744c38709250240b4467401d80020034190801f00be0184899884f00ba1e1c09588eb0fee2064008864300c60074467812712ea49d425d8962803b00443218001001a0c8400f9133109e11fc29d896280230004006832100222654899884f0f0e023c10388ea8023000472a801100020034190801f003a05ac02f8063133644cc42787f7294600a44bc92750cba25a2014c05b106d007603180610c6d0036005800c8023000403180611efa44ca006c92100c60184004884f21b2022a004d13300010016899928525fd0006002800b00c6018449080010f0a20ac045400180160014004800111b20c0402e80610c8e0a9c1294005800a000400482ff0022017c02e88870382003446b93250f421d74940816f02d2239429c854301ea238c6bc88e0801b0004002801105d2003473788e4801b0004002801105d2221c00481c105fe016c02f806325021d6c3b190990f4e3bf419588e3060a04f4836400580120bfc02f805d00c20a8c002800d04a61b9c0b787630f4e4532002c0050012070444582a300ba018445883090c8e00ca006c78b0f4a4532002c00905fe000400880050016016c02f805d00c21aec00682a902560adc3c587a506520c141748e6b05c20b7c09e9134801b002417f8011000a017403082a3049a1e343b18ac50901002600580051176000445b805d00c20a8c00488b90612007437380328013003400580051176000445b82a30012230c353801100c6017403082e911a20adc08b8d411e823c840118263260d003600580051176002446186a7000222dc298800c803b001400588bb000222dc00488c30d4e003608b88d08013001446880050012232400588bb000222dc15182fd00ba0184095878b0f4a529444240098016001445d8001116e0a8c008805d00c21c0c2a7850f217622e41848fd10065000600680090022002c02f80630052000448a896d0a7200b402c801d0ebe1d6c3c890990a3a147c731855b0d261a6435c850b004a139c47c8111059500760068001001200a44b685390016245417f805f00ba00740b7402d92da002c48a82ff00be018c02e84830fea00760e088a08003004438180290012017c0318061005a20cc3fe804f000200ec29c9275003a0bfc73a8f5b0c76266a00ec0110e06002c00e890e80770024005806300c224444b882ff1eb614c42a2905512a10006004802900221c0c01688330ffa013c3eb88350eca20c4005803b122225e40008a2512a100ee004802900221c0c01688330ffa013c415800b00be018c29c92750a3e1a3c00e890f12d20bfc31d885e805b0044381800900be018c030802d009e18cc31b803b02d6043c4bc850f24ea25a2027c05f00c625d429c92750a3a258c2ad80251b6d00ee0318061007500b603180612132081c016803b8c66319a016c009001624744ba899505fe14e416a89ac80530034002806300c2232401487fb1062233c31988d0805300443818009000a231402f806324ea230c00ec54f02310036004800500be018c00688c51dfa1fec4188005040e232c97f88ce801b0024005805f00c6003417f89111dfa1fec418891d00164bfc1038916801b14fc004800b00be018c02e800d12223bf43ff876502de070c447400d8a7e002402f806300c24a043ad90991dfa081c4b88f5b12e900261228011000a0074016803b009e00244678959130e0bfc2a286450e06151c98392cb1cce037c352807711f9002603180610c7618cc32d90d91585000631d800d0012000402f806300ba018417f854507f22a749548f5b02e205bc23081c100520e0a027c08700ce18ec03a804f117d019e46789592502) (ReplayFast.packedGroup 6 0x2c0410780090582191c12b86ed02ce370202ac01501de190c069800b02a600745d081c105fe0aac4a680490a860cbc298853917fa1e84604848b1032246c5988109035a008200ec2e913320072024c6430d4a0aac0d340279f5a2e72010c2b7039e3d1a00ec01500160ba406981e7141a3ab200dc01513d1005e00a80d30016006c00b90a7141d006e28886c1091200948b486050f39005e7d182c10b9206d493f82d31e0e4ecca9f87ea802b00841058027003a008400b80150016006c0248f270e5e47ac10385c5056e14844f0805d0dea16a402a405d8b4201565b687928093006c01082e9002e0054024862b002a005c00e801b0042009c360872f0b2a012c22283390cf101262e285e50c321cbc7588d0c8037005c01082e9003a009c00a801b0c521cbc2ca90591c863f9a00dc01d002e00841748027002a189c39785a70b3e015402e801b03ea07dc0248ddd24ba1a5202ec021003a009c00b801505d2189c397859f0b4e015410691091d661b0425c869b0ced01560108027003a005c00a82e90c4e1cbc793859520b2169c0ff865304c209ac9fb84b924ba4b22028c1351ba1012e30b861305a636ea013c021002e00540138de8803b0084174800b002e005400e82c108b237a422a805103ce0154025821d0c56081c0cb870b040501569708a0e80a3007400b80150042116417484751bd2002c31585e5257d012e00b80151391007601082e9002e005428880252722002c288916903ce0b046f084750e5e10942ee801c8043005c00a800b0d92140401080b3042501262d28f27082a4a52010c02100aa008400b80151cde0122010c2c30096011400b80150a021b243608051004211d417686e30e010086360802080a3050c17684748097012c00b80150d92002c028805d040e4e640cd890680bb002c02882c3002e00543648503245e241c00584750336189417681ad11b5014600b801500aa01240288a45002a005c36482c30a02169402486bb1332055c0684055802e005436485011e4e17942814051802a005c028404b802e005428086c9014602dc02581fb1e4e17ec23c8017002a140436485a5144a01469aa88ff0091012e05b80a3002e0054364847d016e028c00b80150a021b2479385fb08f2005c00a85010d9216948d1809b009318ac2814041801e0b0a00ec21d032e012c55f40178d82005c2f086a1002e390c64f40179b0a012400b848923c9005e0128d84802b005c3608041002a00741219439018203c40a386a10bc243fa00ac0151c860d6402881f727210146015801b00a2529a00ac3591c861b04017909d03ee0054984404186b21b0402a80a5076207fc012801d0082367c50340558d82015405a831d2586053411f801c80ab0d6402e8e430d82002c02a82f305f2160c704844708820194161820703fe0b341678049206a290c1cb80f1028e125c2aa86530d421ce414784ef084616e42ff913d046e00347188e911b8208444e38a4d149e074c0ae815f0f8501961ac800f00bb390c174909d040e2f1c0b6834680ab390c11e80b90d8208fc00e8041040e0ebc39c40419c8601741038a06803b390c81a4017802e0d94618401780ca01d400e8e43002e0ba43608055014202941d884c5022a5444a218d9f008214448b480250b7e38e487f9068808316e4166800b014a028c27782cf1c860ba497c9413007a003c02085a90b423b5c37a863900ee01ec00640778d960844428807b094101062dc80dd046e01040068e31006243047488dc104224f6c0a3828b138e05749f4405580ea0ba4017801d1c863824227844d085201d416782cd002e0ba41628055148e003c00083c1019205047818fcd00f637ac0cf82812a15015678b844f089a111c21482c5148e05047fb8fe9033e015479b82f11d06039483f87551e150156000828103e218b411d877d00aa43ba034d2ad09cd019603a80171562009e174802e803b1b0400e84d1098a0b9401383b1016e1cea00ec01700ea0ba4558801d075e18a200ec01d0761005e03a82e9246a0204042801d004e005c054822329361364091938f2946510c01885b900ca0814005944b0bbe27743a689e080cb3d641e18f6e804f1344a888609293500762ff86030f01005e03b844108fa007491a80770882020404280690dde1bcc00b80b90ade16c47da82f4802f009c00b8065237608344d58478803b01dc220801d1c8602e200ec075246a01dc00584410102021403480a7024a526c11086090c1e184457485eb09aa0b04020801d036e01fc91e401d85d2002c7da8a0113c200747ba86f91e9d01a622085fb00d202e4092949b044218241028ae8810b002c04280a9245d021600582b70016020491a8077010a4e3c26c949b04460af2042d2350b9a1824a4d8123040a00c2040c0770882390c704407f820e315c0c185591a9901f657485c5041901de06d80d901aa48d403a82c500ee01f40158019092a048c04994a329360c1409d820d04520914012826d0842194c0638dc11182518c1ba89c080fb01dc04e923500ea01fc44684c5013a0ba41608fe700f901fe03b8075040a02747f382c10142028c17486c100fa1314834821f10ae144203ec0db01b20354970862b11821fac076925d141d01de04e923500ea08843048b3315d2377416682c101b2035405082f502a22c3492e847480eb)))) (q (q (ReplayFast.packedGroup 6 0x4fc200dc02d004a006c30f85c51b5e009c485887e804f00c40138a8f05fe00bc07782ab1702303a013c0ef006200bc0198027006a0c245878af7040e011c0208c0e806b00d40114033804a1a94353804701c60162018c02f0612009c01280d3039a00c401980432156008c8be82071bb5010e019802f01a60734184803106561e7c80887a101de531454a853f030a013a019c02f0642034c0e6830900620cac3cf9011004e03bca62801303ce03bc0e68321152a2bf429f9419055200ca018c3210062004c52f4031805e0bfc103804700622a54077804186225312018c207008e00bc06981cd06120c8407782ab065a1e943cf88f120223d7c4228c04805f03bc5aa802f00620c8417f8a6b040e21140238b5b16a651cc0578b4e80632d5406981cd006203bc013804116a21a9c40987a1277d01060698031005e03bc01a8a6b040e01240234035a1560092018c02f004608ac902402f81de2b441548b5501a6531c3d28717266607e2013d1b3040e4aaa00dc02f008e29d40138b59181a00bc023800b173600c400d83090d4a1b141158a9280370c2435286b3004e009457d82fd0c961b144c18a930036300a018c023004e2d640058b9b061200bc02386a5181a1acc0188afb14ea1b14549884501a6300c0e6815b0a3500c6352864b161d00be0128027127e1ae401786f10062142c24492c728b634741c481d5066100c60138b59004a1c145cd830901de008c5fb86a7197a081c57d402f80160094077802716b21acc6068b9b061200bc9cd81df023a3072017c027173603bc069802717ee1a9c0118b590612009435c86b3181a00b40e6815b0bb2156c2ae8c03279e044c549828917d1009e005804310e200c401780ef004e00d4020804f840e011a021c02f01de009c0c28047040e00c2013c5ed13d203bc00280270dd2010c24f804f05562d0a021ca9505fe2e7201ac00516b63f745ce4027800a0154077802d004a009c2ac8035101e3d8c5ce4027804a00b44c6805501de009c7b1800b173a2e545cb94731721009e23a80ef005a00949e7870500a2009c0218c0f28e22faa028c025005a4f3c2f689e90ce601447cf404380aa010c07740558bda27a433980ef005a00945ad8035169e26345aa847528e6118c5a98f9f279e014636c8ff6808318ec35280ca806b03bc0188207015e011a018c0ef006200d415482fd064200bc2f6867313d20102025c98d002501064a582b719a100d6077803110f20c240028ad08063002c56e80ef0cbe00145a181f91086209c2e18b9c805f00bc37380ef00162cd4184804f173900be298802d004a001437a8703004642ac902402d81de00943778031005e18940169062805f00c4002800b004a1adc01a802f0d3e17d401c86dd080e13a201cce43058618f4670804500b62752017c02f001600c45ce800516b60c2401286b70d42011c3528e430c7212245fc928f0922301429a8b0f15fa08140ff8742806b009435b86ef0dbe00b6819850b01a6008c0188047005e002c3778639173a303c5fc8049005a2a540818bea806300bc00580051b121bcc377802525962e745ad8afd007e195c7eb89e8805f002c0028d890de61bbc31c80250cb600bc02392cb039e127c01a861f006100d65cd8b59165a2bea018c6ef021e1adc2e29511278500be54f865b000a002c31c802529862af45a18add0d66013c329802117362e4440d86b70f323a645cb815702f9009e5c88463172d007e0058005003d0096002886700162e84077802505fa2c040bf8c24804b00145af80ef00162e841558b811849008641788732752336200ed4c50cb624f200dc50b2621005e30f9032802b317c32d8c6080030004877400980021c42002c00905d200bc0024009802a001436080090586041c04681f31c8643342fb8ae880131b0400a8009000a0b0c00b8207004a189c10285f72295005e16180151c862cbc02281f300fa433200ace43134e00240028fe70c55002600286bb00120b0c103804503fe005417180e71c8600c49478624802b00240ff82c3008a001472189cd0bee42d2004c00b056e00540048047000a002c16282c3008a262410691ad03de000c31280ef039e17b47908d6d04f21dc43be823504764fc440c884102c500267218292800b00243618041002a03bc00282ab0012005c069913302c221643d48bb115290016004801501de001410380470c86002c01340058582005c004801501de034c00582b7039e00d46e8805102720b3c1698e9d1ede2cdc0f385a10b3200147b986f50c721be4a2e401780120054077800b002e006c0e787d31739006e004800b002a005c0778207008e190c013401780121b0c02080090d8600f4160801501de0aac00486c3002e154c06980351ba2014416782d302723a7459b86cb0fd621542d485990e2e1bd47b9863922b1002600a80ef0016002400d801d05562e8200ec0090036005c2a98015129a034c005801d058200f401a8dd100a20b5c16782d302723a743f580b30b52166495882f302061bd40918b6d09a207d41308fe7206a1e5c157804b0071007600480410037005400586bb05d2266484e86e1004201140808e3d03fe2d34446801b029100260048015003a2a62004c01501de034c0058153003a2e8415582ff03820cbc02a87a10f461ea402387870ef2081c11882b70042) (q (ReplayFast.packedGroup 6 0xbe201fc0470a16001435c8043034212240208359007e40ea020c0470082516c3788625227d011e28580050d72010c0d0848903fa0ebc023945b0de2400489f40478d72010c2448105021a4f42021c0410d72142c97091990e7d01062858041019e179c97040418d72142c0028489021a04140d0918f0d4100fe05a90e31ea500f626a84c3002100ee884805a8073287c19a847c806b3e7400dc3bb003500ce029801a80630f0c00d402f88ce006a016c5130ae900060a780008053052c000402789220002010c5c5007100761ae801c803f182c21980f8801f002c002800f18a500762578996802f002c16181b11ded005650089e08023116400d400180360004005802c801b1b2400d400180220014000801b0642009a000c01b000200446468001000a00445ba83090d66007c0068015006630e46458461023900560008011000a2dd418486b31902119c08e8c8a8023004400f800d040e005c07180150d660c2400d801d164e2c7c233811d16490076006801f01c600541848321000a004400b8023040e00bc0d585c50c3e1adc17e803f0746195c3d0861521a2332ca4f4015800a007c008801716e62dec1038ad50c8e2da401186a7079627b2008c0050022005400e820715a90076002801516f62ddc32f82ab0c8e127c5bc40158022005400e8207164500760108015861221e400a8b27007e199464b4015840e0046002800116ea00446444001800a00045bc8d6316f500060008029002a2c9c00e8b24802b007c00690ab007e0e8c00a87a11032231c00d4001801a007c1908001006230fc4bd85590ca6020c01982050396325c07f8c93251e23dc07e80948067194c2ac93068063000400f800d0066154c01840338c8600cc00d82ab1282196c62f8181190500ce00f90ab001900c638190550c86007461e4001803e00341f38649000214f42a08031215600544a04031803e0034252838d19090006006801f21561924018894100020dec00a400180360aac32483090d66123423094891b9a43e442088490cc6198440c87d10f520dc41f883fb065a0f540ca80bf0f8e0002018c031147d00a63258643164d007e00f8035005200cc006803b18c6155c38d403b8066323c01a8b290052310432486a50a82002c5e2870f188d00d60198c8f0052310401a8c6306f600341028649130207fc01e90b50b72174c01d8817021240444158955193100ee0df8ce1007500f60058b7d0d6600cc6478029188200d4631837b288a326474c881720220fdc64d403584560032019c20719362ca40148981001a3264009865b006600d488c8bc50e1e0aa406693dd02121a2c65e909312e500d664d8c9916fa2ca4596800b178900ce00683050066004c006803d224d00ce00294448053326c0068029191e081c327801303922f1464c865b1652495441f9011298a00145be4029801a00a464c402586f2006a010cc93165a3242008c30910f23232006c01f0036004402b800c8023006c008802100ae28ea010c02500360084018811b145a0f1c51e4025804a004400580050036009e013803180ae006a017c05f00c1009e51d89ff13da276451f83a3061206348d840258016001400d80110042009451d89ff138627b43528309147e190c15586c5123228e45228a20804b00940088e430016009c81981e6804f0014013850b20c61bc404f86cf019e1224a2d8e15034233bc08690e3070a23dc5bf40278a1604ca012ce4300220094379865322810096012802709663452013c1ff004a0b0486286f10d9a0d02012c011004a08140ff8dc70a1612f416186d30e7d009610281ff1b8e009428591f4804b0c8c36b92508023081c00f800b0022009c29b8aa3004a0712013c0110016001400d801f004e00bc5949445178a0d546204027856e2c9c61f8abb16f62f0c55a802700de0c240188b0e805f004400582b70036008402f802515c61f9453d8ba500de118448c85151b7232ea012c00b00be004415b800500360084012802f061229bc56a8b630b9601bc48c80318f9232ea017d12d10f21e9438b8b0b291230ea012c01b0c3e005c23a92631ed50046017801f00220094a1e898505710096008800b0062017c0124031910601c425340258042004400582b7000a0094018807114da11c459681bb192100c69cd8022804b187c00b8f4705820092008c011005f002c00d802d80ae27fa008c00b056e001400f8011005e177c0168a85199100be327800b056e00bc0188b27162621e41c58f85164500c6018939b18c100c61518cbd10f2333c664861f0dba11dc62e402f800a4e6c96240118c9e002c002801f0d4e00b4017830916f629bc56a801100e62dca017c6a7005e298c593946f1fc900be353946f161d00b65948c9b288a32f2013c64d164d0096011882303c100860108abb004a008455b800b14f6358c55c4021800a002c01282ff177e2d145e086b300422f0a012c207004a0c0417f800b15c5009653182fd001629ea00dc025003639bc00280250d72006c28680270e0600b4017849500620c1417a86f503d251f429180730142068c70f85ae80630b040058005004a006c28680d3080e292ca8d8a00805f002c00280250d72006c28690330d42101c273871300f249aa013c01b005a2634012401b800a002c0778027173a006c0238b430d66008632d80211036) (ReplayFast.packedGroup 5 0x80c0b281971372076432f8048801b003c0008003001600146c482c10dc21c0c7c98b21280a00d2000c00f1c86003435c923f0002444c73c800f0582000c819800b000a0f9400980a319c6022400780032066004c01f8023000a002c2038d89046e3a440ec80bc8003003c00682c1000640cc01f80230d72001400584071b1212540798001028e079c00a80a5089a0cd41d7808909ce08dc7488b3709de059410189ef005e161a00ac00f001a1ae4015923f1c8600647ed82c1024200140058407092a03cc000800320660ec401685c500fa139c2778015001600140364015801e002c0019033000a101c24a80f3028e079c000803f0046362411b8e9103262afc8aa8483004a46aa006c00f0006002c0028d891c860b0c35c85d5247e131483780e912ae457c5904003801e000c36e82c3008a1b440298e430016001400a8017003a1a842ff863d004200341b98f272026255a00bc00f002a187c00186dd05861b4402980170dae002c0028d891c86338435080390dea00ec71982f3052e54449414015801e000c36e82c30dae390c00a803109ee00e60228179009900c600780030da209a200ac003002a189200ec69f095a452a00ac00f0dba0b0c02286d10dae17942ee86f50d4212a48a54003801600142038002802307944ab4003801e000c3698079007e390c0f180150de600740088031092a444c025800f00061b4c01f81e3002a00740088031004e01e472184952226011a018c07900d1007600786f300061b4c03c86d90016001400e80310aa200e480982f503d20794049403188ea4fdc820895703ca139a00ec00f131a40b423a4015801e000c16086d300f21b6400580051b12390c37a85e514ee18943898e4d0d42009c889801508aa00740758031007a257c4ee81d1248a27c45278241149900f68dc91508063009c7268046803b002c002803908ea404c17a8295281d00560078e4300061b4c03c86d90dea179431287131c9a444c350803f03c600f4a00800f0016000c01f80230da6179431287130d42009c7268a770c720b0472180130082010c0f38233002a2804028804f03b2408c0cb400380b2000c00782c3003a390c312904f0d6e18f40f1400380ae002c0028d890006244c117803080b3002c0028d89040e179c15b801708f62784489803180623cf202bc00b00ab00140358066802f003c0058005002e42ac03181e680a712d40f14015801e002c36e82c10e262ba4102801480a3003c74a86dd007e3a6c0f180311d2d013e0f386a5157e32fa024c8a7054e330c44a8cc6808f420c0218243281d00fe01f800e808700ac84281f52a0a503a020d505281e))) (q (ReplayFast.packedGroup 3 0x54c00a80e121361d24832803701f5004600580051c7e3bda004c00f0006003400580051b122c841608dc120661ae420380010142029405d8a1f1502255c59b86db005209fc88f802d09da1a74a40867d08ea007c00a819d01c20b1c004400d801e1ae4007800d000640cc002800b080e00046c4801109da50d44ab869700aa079c7488dc11146080c0628013002a426c3a8874b0f7e005c0c7821703222aba00bc22f1ecd00561178e2c8027386c7718f130322426c14f874b155d0046007800b001a000c161903303ce035c0118005080e00046c48e430d3a125424980270022444c73c804122be42b474888c1046e) (q (ReplayFast.packedGroup 1 0xb0481980091c3600cc00d8f17000e3cd477b40079b8203847488237000d00260078003001a002c0028d8916420b046e09033080e00240088e91046e) (ReplayFast.packedGroup 0 0x160154007800d000a002c20381530002000c6c48b211146)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37803 : (runProg 6 (evenMask 217) (s37803,get4 s37803 0) p37803).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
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
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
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
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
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
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h28 h52 h63 h64 h76 h82 h84 h90 h93 h94 h100 h107 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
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
  have u68 := (R u4 Z141 4)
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
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37803 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3750,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 Z897 82),(R Z4831 u76 76),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1953,(R Z5681 u100 100),Z1953,Z1953⟩,⟨Z2648,(R Z7172 u52 52),Z2648,Z2648⟩⟩,⟨⟨Z292,Z3955,Z292,Z292⟩,⟨(R u7 Z1148 7),Z4986,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z5817,Z2083,Z2083⟩,⟨Z2888,Z7387,Z2888,Z2888⟩⟩,⟨⟨(R u90 Z472 90),(R Z4358 u120 120),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u62 Z1520 62),(R Z5256 u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2261,Z6919,Z2261,Z2261⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7609,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z696,Z4644,Z696,Z696⟩,⟨Z1735,(R Z5490 u117 117),Z1735,Z1735⟩,⟨Z2463,Z7038,Z2463,Z2463⟩,⟨Z3524,(R Z7743 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3783,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z958,(R Z4851 u76 76),Z958,Z958⟩,⟨Z1973,(R Z5700 u100 100),Z1973,Z1973⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z7238 u28 28),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4023 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1191,Z5006,Z1191,Z1191⟩,⟨Z2159,Z5841,Z2159,Z2159⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z7445 u28 28),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4459 u120 120),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1606,Z5286,Z1606,Z1606⟩,⟨Z2332,Z6942,Z2332,Z2332⟩,⟨Z3353,(R Z7633 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z725 7),(R Z4695 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z5596 u100 100),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨Z2493,Z7062,Z2493,Z2493⟩,⟨Z3615,(R Z7763 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3827,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u93 Z1060 93),(R Z4881 u76 76),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2010 71),Z5730,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2781 62),Z7266,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4082,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5037,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R Z2188 u122 122),(R Z6309 u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7469,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z621,(R (R Z4498 u100 100) u117 117),Z621,Z621⟩,⟨Z1651,(R Z5310 u120 120),Z1651,Z1651⟩,⟨(R u62 Z2365 62),(R Z6982 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3413,(R Z7691 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z770,(R Z4741 u76 76),Z770,Z770⟩,⟨(R u4 Z1831 4),(R Z5628 u117 117),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2516 57),(R Z7105 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3656,Z7808,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3874,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u82 Z1109 82),Z4927,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2042,(R Z5765 u120 120),Z2042,Z2042⟩,⟨(R u63 Z2833 63),(R Z7297 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4215,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1390 u89 89),Z5237,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R u107 Z2235 107),Z6892,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3119 u122 122),Z7584,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z666,Z4571,Z666,Z666⟩,⟨(R u65 Z1698 65),Z5454,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2415 63),Z7011,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3455,Z7715,Z3455,Z3455⟩⟩,⟨⟨Z804,(R (R Z4781 u76 76) u120 120),Z804,Z804⟩,⟨(R Z1921 u117 117),(R Z5653 u100 100),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u82 Z2596 82),Z7145,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3696,Z7831,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3757,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 Z909 82),(R (R Z4835 u76 76) u120 120),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1957,(R Z5685 u100 100),Z1957,Z1957⟩,⟨Z2655,Z7194,Z2655,Z2655⟩⟩,⟨⟨Z296,(R Z3990 u76 76),Z296,Z296⟩,⟨(R u71 Z1163 71),(R Z4991 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5823,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7413 u28 28),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z484,(R Z4423 u100 100),Z484,Z484⟩,⟨(R u63 Z1560 63),Z5262,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u107 Z2269 107),Z6923,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7614,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4662 u120 120),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1746,Z5501,Z1746,Z1746⟩,⟨(R Z2477 u64 64),(R Z7043 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3530,(R Z7747 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3789,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),(R (R Z4856 u76 76) u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1977,Z5709,Z1977,Z1977⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7243,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4034 u76 76) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1197,Z5014,Z1197,Z1197⟩,⟨Z2163,(R Z5850 u120 120),Z2163,Z2163⟩,⟨Z3018,(R Z7449 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z547,(R Z4472 u100 100),Z547,Z547⟩,⟨(R (R Z1628 u28 28) u64 64),Z5290,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2342 u125 125),Z6964,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3373,(R (R Z7650 u28 28) u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z740 71),Z4704,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1791 u3 3) u43 43),Z5602,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2499,(R Z7072 u28 28),Z2499,Z2499⟩,⟨Z3619,Z7771,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3832,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1079,(R (R Z4886 u76 76) u120 120),Z1079,Z1079⟩,⟨(R u71 Z2018 71),(R Z5735 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2789 62),(R Z7270 u52 52),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z4095,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R Z1363 u28 28),(R Z5044 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2220 107),(R Z6493 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7477 u52 52),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z632,(R (R Z4504 u100 100) u120 120),Z632,Z632⟩,⟨(R Z1655 u94 94),(R Z5439 u117 117),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u126 Z2380 126),Z6987,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3424,(R Z7696 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z775,(R Z4746 u76 76),Z775,Z775⟩,⟨Z1871,Z5633,Z1871,Z1871⟩,⟨(R u121 Z2542 121),Z7120,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3665,(R Z7813 u52 52),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3878,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,(R Z4934 u120 120),Z1118,Z1118⟩,⟨Z2050,(R Z5770 u117 117),Z2050,Z2050⟩,⟨(R u63 Z2839 63),Z7337,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4235,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 Z1424 90),Z5242,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u107 Z2239 107),Z6896,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u62 Z3192 62),(R Z7590 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z673,(R Z4579 u120 120),Z673,Z673⟩,⟨(R u65 Z1704 65),Z5465,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2429,Z7017,Z2429,Z2429⟩,⟨Z3470,Z7723,Z3470,Z3470⟩⟩,⟨⟨Z808,(R Z4802 u76 76),Z808,Z808⟩,⟨Z1925,(R Z5658 u100 100),Z1925,Z1925⟩,⟨(R u82 Z2605 82),Z7149,(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3712,(R Z7835 u52 52),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3762,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z918 20),(R (R Z4841 u76 76) u100 100),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1962,(R (R Z5690 u100 100) u120 120),Z1962,Z1962⟩,⟨Z2659,(R Z7217 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4002 u76 76) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),(R Z4996 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5828 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z2939 57),(R Z7421 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z493,Z4439,Z493,Z493⟩,⟨(R u93 Z1580 93),Z5266,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6928,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3322,Z7619,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z710 7),Z4675,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1758,(R Z5587 u100 100),Z1758,Z1758⟩,⟨Z2481,Z7047,Z2481,Z2481⟩,⟨Z3575,(R Z7751 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3806,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52),(R Z4862 u76 76),(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52)⟩,⟨(R u7 Z1987 7),(R Z5713 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2741 u61 61),(R Z7248 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4039 u76 76) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1210,(R Z5018 u120 120),Z1210,Z1210⟩,⟨Z2173,(R Z5858 u117 117),Z2173,Z2173⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7454,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z553,(R Z4486 u100 100),Z553,Z553⟩,⟨Z1637,Z5296,Z1637,Z1637⟩,⟨Z2348,Z6970,Z2348,Z2348⟩,⟨Z3380,Z7675,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z748 71),(R Z4715 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1814 u100 100),Z5609,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2503,(R Z7080 u52 52),Z2503,Z2503⟩,⟨Z3635,(R Z7792 u52 52),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z155 4) 20),Z3860,(R u20 (R u4 Z155 4) 20),(R u20 (R u4 Z155 4) 20)⟩,⟨(R Z1099 u18 18),(R Z4892 u76 76),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u71 Z2023 71),Z5745,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2816 126),(R Z7276 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4111 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1374,(R Z5210 u100 100),Z1374,Z1374⟩,⟨(R u107 Z2224 107),Z6529,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3105,(R Z7486 u52 52),Z3105,Z3105⟩⟩,⟨⟨Z647,Z4523,Z647,Z647⟩,⟨(R u1 Z1663 1),(R Z5444 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2388 126),(R Z6993 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3430,Z7705,Z3430,Z3430⟩⟩,⟨⟨Z780,(R Z4771 u76 76),Z780,Z780⟩,⟨Z1893,Z5638,Z1893,Z1893⟩,⟨Z2560,(R Z7126 u52 52),Z2560,Z2560⟩,⟨Z3672,Z7819,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z268,Z3882,Z268,Z268⟩,⟨(R u7 Z1132 7),Z4959,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2058,(R Z5776 u120 120),Z2058,Z2058⟩,⟨Z2848,(R Z7357 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z431 65),(R Z4322 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1487 93),(R Z5247 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2253,Z6900,Z2253,Z2253⟩,⟨(R u126 Z3202 126),(R Z7594 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z677,Z4627,Z677,Z677⟩,⟨Z1715,Z5471,Z1715,Z1715⟩,⟨(R u107 Z2438 107),Z7023,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3500,Z7729,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z823 1),(R Z4807 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1945,(R Z5664 u100 100),Z1945,Z1945⟩,⟨(R Z2635 u52 52),Z7155,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3729,Z7843,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z926 20),(R (R (R Z4845 u76 76) u100 100) u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1968,(R (R Z5695 u100 100) u120 120),Z1968,Z1968⟩,⟨Z2663,Z7223,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z315 7),(R Z4018 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1177,(R Z5000 u100 100),Z1177,Z1177⟩,⟨(R u121 Z2128 121),(R Z5833 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2947 57),Z7437,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z4448,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨Z1585,(R Z5273 u117 117),Z1585,Z1585⟩,⟨(R Z2316 u61 61),Z6934,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3337,Z7627,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z719 7),(R Z4682 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1762 u100 100),(R Z5592 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2487,(R Z7051 u52 52),Z2487,Z2487⟩,⟨Z3609,(R Z7759 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3823,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1047 u29 29),(R Z4876 u76 76),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1995 7),Z5726,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2772,(R Z7253 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z333 71),Z4063,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5032 u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2183 u122 122),(R (R Z5869 u117 117) u120 120),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7463,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4492 u100 100),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1641,(R Z5304 u120 120),Z1641,Z1641⟩,⟨(R u62 Z2358 62),Z6976,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3386,(R Z7685 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z758,(R Z4736 u76 76),Z758,Z758⟩,⟨Z1823,(R Z5614 u120 120),Z1823,Z1823⟩,⟨Z2507,Z7100,Z2507,Z2507⟩,⟨Z3644,(R Z7801 u52 52),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3864,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u82 Z1103 82),(R (R Z4899 u76 76) u117 117),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2035,Z5761,Z2035,Z2035⟩,⟨Z2826,(R Z7288 u52 52),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z369 71),Z4203,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1384,(R Z5219 u120 120),Z1384,Z1384⟩,⟨(R u107 Z2230 107),Z6888,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3115,Z7572,Z3115,Z3115⟩⟩,⟨⟨Z657,(R Z4539 u117 117),Z657,Z657⟩,⟨(R u65 Z1689 65),(R Z5449 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2394 126),(R (R Z6999 u28 28) u52 52),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3449,(R Z7710 u52 52),Z3449,Z3449⟩⟩,⟨⟨Z794,(R Z4776 u76 76),Z794,Z794⟩,⟨Z1899,Z5645,Z1899,Z1899⟩,⟨Z2587,(R Z7132 u28 28),Z2587,Z2587⟩,⟨Z3689,Z7824,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z288,Z3886,Z288,Z288⟩,⟨(R u7 Z1141 7),Z4981,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2079 u100 100) u120 120),Z5781,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7372,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z453,Z4343,Z453,Z453⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5252 u100 100),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2257,Z6909,Z2257,Z2257⟩,⟨(R u63 Z3231 63),(R Z7603 u52 52),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z685,(R Z4639 u120 120),Z685,Z685⟩,⟨Z1726,(R Z5484 u117 117),Z1726,Z1726⟩,⟨Z2455,Z7027,Z2455,Z2455⟩,⟨Z3510,(R Z7734 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4826 u76 76) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1949,(R (R Z5668 u100 100) u117 117),Z1949,Z1949⟩,⟨Z2644,(R Z7165 u52 52),Z2644,Z2644⟩,⟨Z3737,(R Z7849 u52 52),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3753,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 (R u82 Z899 82) 90),(R Z4832 u76 76),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1954,(R Z5682 u100 100),Z1954,Z1954⟩,⟨Z2649,Z7189,Z2649,Z2649⟩⟩,⟨⟨Z293,(R Z3974 u76 76),Z293,Z293⟩,⟨(R u7 Z1149 7),(R Z4987 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),(R Z5819 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7390 u52 52),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z473,(R Z4359 u120 120),Z473,Z473⟩,⟨(R (R Z1521 u26 26) u29 29),Z5258,(R (R Z1521 u26 26) u29 29),(R (R Z1521 u26 26) u29 29)⟩,⟨Z2262,Z6920,Z2262,Z2262⟩,⟨(R u126 Z3302 126),(R Z7610 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z699 u94 94),Z4654,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1736,(R Z5495 u117 117),Z1736,Z1736⟩,⟨Z2467,Z7040,Z2467,Z2467⟩,⟨Z3525,(R Z7744 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3784,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z961,(R Z4852 u76 76),Z961,Z961⟩,⟨Z1974,(R (R (R Z5702 u100 100) u117 117) u120 120),Z1974,Z1974⟩,⟨(R (R Z2714 u84 84) u120 120),Z7240,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4026 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u20 Z1193 20),(R Z5009 u120 120),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2160,Z5845,Z2160,Z2160⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7446 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u107 Z535 107),Z4463,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1608,Z5287,Z1608,Z1608⟩,⟨Z2334,Z6945,Z2334,Z2334⟩,⟨Z3355,Z7636,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z733 71),(R Z4698 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1788 u3 3),Z5598,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2495,Z7064,Z2495,Z2495⟩,⟨Z3616,(R (R Z7764 u28 28) u52 52),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1072 u117 117),(R Z4883 u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2012 71),Z5732,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2783 62),Z7267,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4083,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z5038 u117 117),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u107 Z2216 107),Z6405,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3071,Z7470,Z3071,Z3071⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4499 u100 100) u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1652,(R Z5431 u100 100),Z1652,Z1652⟩,⟨(R u62 Z2367 62),Z6984,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3415,(R Z7692 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z771,(R Z4743 u76 76),Z771,Z771⟩,⟨(R u4 Z1833 4),(R Z5629 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2518 57),Z7106,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3658,Z7809,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3875,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1112,Z4929,Z1112,Z1112⟩,⟨Z2044,Z5766,Z2044,Z2044⟩,⟨(R u63 Z2834 63),Z7300,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4223,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1391 u89 89),Z5239,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R u107 Z2236 107),Z6893,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3120 u122 122),(R Z7586 u52 52),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z667,(R Z4575 u117 117),Z667,Z667⟩,⟨(R u65 Z1700 65),Z5456,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2417 63),Z7012,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3456,(R Z7716 u52 52),Z3456,Z3456⟩⟩,⟨⟨(R Z805 u76 76),(R Z4782 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1922 u117 117),(R Z5655 u100 100),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2598,Z7146,Z2598,Z2598⟩,⟨Z3707,(R Z7832 u52 52),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3758,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u90 (R u82 Z910 82) 90),(R Z4836 u76 76),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1959,(R Z5687 u100 100),Z1959,Z1959⟩,⟨Z2656,Z7195,Z2656,Z2656⟩⟩,⟨⟨Z297,(R Z3991 u76 76),Z297,Z297⟩,⟨(R u71 Z1165 71),(R Z4992 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),(R Z5824 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2933 57),Z7415,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4424 u100 100),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u63 Z1571 63),Z5263,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u107 Z2271 107),Z6924,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3319,Z7615,Z3319,Z3319⟩⟩,⟨⟨(R Z704 u94 94),(R Z4663 u120 120),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1755,(R (R Z5503 u117 117) u120 120),Z1755,Z1755⟩,⟨(R Z2478 u64 64),Z7044,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3531,(R Z7748 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3801,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z968 u84 84),(R Z4857 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1981 7),Z5710,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z7244,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4035 u76 76) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u20 Z1200 20),Z5015,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2164,(R Z5853 u117 117),Z2164,Z2164⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7450 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4474 u100 100),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5292,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2344 u125 125),Z6965,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3375,Z7663,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4710 u117 117) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u107 Z1802 107),(R Z5604 u117 117),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2500,Z7074,Z2500,Z2500⟩,⟨Z3620,Z7772,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1084,(R Z4887 u76 76),Z1084,Z1084⟩,⟨(R u71 Z2019 71),Z5736,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2790 62),Z7273,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4099,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1364 u28 28),Z5049,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2221 107),Z6497,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7481 u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4506 u100 100),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1656 u94 94),(R Z5440 u120 120),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u126 Z2382 126),Z6989,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3425,Z7698,Z3425,Z3425⟩⟩,⟨⟨Z776,(R (R Z4747 u76 76) u117 117),Z776,Z776⟩,⟨Z1874,(R Z5634 u117 117),Z1874,Z1874⟩,⟨(R u121 Z2547 121),Z7122,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3666,(R Z7815 u52 52),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3879,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u82 Z1121 82),(R Z4954 u100 100),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2052,(R Z5771 u120 120),Z2052,Z2052⟩,⟨(R u63 Z2840 63),(R Z7343 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4239 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1427,(R Z5243 u117 117),Z1427,Z1427⟩,⟨(R u107 Z2240 107),Z6897,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u62 Z3193 62),(R Z7591 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z674,Z4583,Z674,Z674⟩,⟨Z1706,Z5466,Z1706,Z1706⟩,⟨Z2431,Z7018,Z2431,Z2431⟩,⟨Z3471,(R Z7725 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R Z809 u76 76),(R Z4803 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1928,(R (R Z5659 u100 100) u117 117),Z1928,Z1928⟩,⟨(R Z2607 u122 122),(R Z7150 u52 52),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3713,(R Z7838 u52 52),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3763,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u20 Z919 20),(R (R Z4842 u76 76) u100 100),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1963,(R Z5691 u100 100),Z1963,Z1963⟩,⟨Z2660,Z7219,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z306 7),(R Z4007 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),(R Z4997 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5829 u120 120),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z2940 57),Z7427,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z496,Z4442,Z496,Z496⟩,⟨(R u93 Z1581 93),Z5269,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2295,Z6929,Z2295,Z2295⟩,⟨Z3326,(R Z7621 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z713 7),(R Z4678 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1759 u100 100),(R Z5588 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2482,Z7048,Z2482,Z2482⟩,⟨Z3601,(R (R Z7752 u28 28) u52 52),Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z35,Z3808,Z35,Z35⟩,⟨Z1023,(R (R Z4864 u76 76) u117 117),Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R Z5714 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2743 u61 61),(R Z7249 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4042 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1222,Z5019,Z1222,Z1222⟩,⟨Z2175,(R Z5860 u120 120),Z2175,Z2175⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7457,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4487 u100 100),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1638,(R Z5299 u117 117),Z1638,Z1638⟩,⟨(R u62 Z2351 62),(R Z6972 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3382,Z7677,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z749 71),(R Z4722 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1819,Z5610,Z1819,Z1819⟩,⟨Z2504,Z7096,Z2504,Z2504⟩,⟨Z3637,Z7798,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z157 4) 20),Z3861,(R u20 (R u4 Z157 4) 20),(R u20 (R u4 Z157 4) 20)⟩,⟨Z1100,(R (R Z4894 u76 76) u117 117),Z1100,Z1100⟩,⟨Z2024,(R (R Z5747 u117 117) u120 120),Z2024,Z2024⟩,⟨(R u126 Z2818 126),Z7279,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4114,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1375,Z5211,Z1375,Z1375⟩,⟨(R u107 Z2225 107),Z6884,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3106,(R Z7488 u52 52),Z3106,Z3106⟩⟩,⟨⟨Z652,Z4527,Z652,Z652⟩,⟨(R u1 Z1666 1),(R Z5446 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2390 126),(R Z6994 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3443,Z7707,Z3443,Z3443⟩⟩,⟨⟨Z783,(R (R Z4772 u76 76) u100 100),Z783,Z783⟩,⟨Z1894,(R Z5639 u117 117),Z1894,Z1894⟩,⟨(R Z2581 u52 52),Z7127,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3674,Z7820,Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z269,Z3883,Z269,Z269⟩,⟨(R u7 Z1135 7),(R Z4962 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,Z5777,Z2071,Z2071⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z7360 u28 28) u52 52),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z436 u89 89),(R Z4323 u100 100),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z5248 u100 100),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2254,Z6904,Z2254,Z2254⟩,⟨(R u126 Z3207 126),(R (R Z7595 u28 28) u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z679,Z4631,Z679,Z679⟩,⟨Z1720,Z5481,Z1720,Z1720⟩,⟨(R u107 Z2440 107),Z7024,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3501,(R Z7730 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z4809 u76 76) u117 117),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1946,(R Z5665 u100 100),Z1946,Z1946⟩,⟨Z2640,(R Z7156 u52 52),Z2640,Z2640⟩,⟨Z3732,(R Z7844 u52 52),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z930,(R (R (R Z4846 u76 76) u100 100) u120 120),Z930,Z930⟩,⟨Z1969,(R Z5696 u100 100),Z1969,Z1969⟩,⟨Z2664,(R Z7225 u52 52),Z2664,Z2664⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4019 u76 76),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1182,Z5002,Z1182,Z1182⟩,⟨Z2136,(R Z5835 u120 120),Z2136,Z2136⟩,⟨(R u121 Z2955 121),Z7440,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z517 u3 3) u43 43),Z4451,(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨(R u93 Z1590 93),(R Z5274 u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2318 u61 61),(R Z6936 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3341,(R Z7628 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z720 7),(R Z4683 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1763,(R Z5593 u100 100),Z1763,Z1763⟩,⟨Z2488,Z7052,Z2488,Z2488⟩,⟨Z3611,(R Z7760 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3824,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1049 u29 29),(R Z4877 u76 76),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1996 7),Z5727,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2774 62),(R (R Z7255 u28 28) u52 52),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z334,Z4071,Z334,Z334⟩,⟨(R Z1232 u120 120),(R Z5033 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2185 u122 122),Z6057,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z3048 121),Z7464,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4494 u100 100),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1642,Z5305,Z1642,Z1642⟩,⟨(R u62 Z2360 62),Z6977,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3388,(R Z7688 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z761,(R Z4738 u76 76),Z761,Z761⟩,⟨(R u4 Z1825 4),Z5615,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 Z2509 57),Z7101,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3645,Z7803,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z194,Z3866,Z194,Z194⟩,⟨Z1105,(R (R Z4901 u76 76) u120 120),Z1105,Z1105⟩,⟨Z2036,Z5762,Z2036,Z2036⟩,⟨(R u63 Z2827 63),Z7289,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z370 71),Z4204,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1386,Z5220,Z1386,Z1386⟩,⟨(R u107 Z2232 107),Z6889,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3116,Z7574,Z3116,Z3116⟩⟩,⟨⟨Z663,(R Z4542 u120 120),Z663,Z663⟩,⟨(R u65 Z1692 65),(R (R Z5450 u100 100) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2401,Z7003,Z2401,Z2401⟩,⟨Z3451,Z7712,Z3451,Z3451⟩⟩,⟨⟨Z798,(R Z4777 u76 76),Z798,Z798⟩,⟨Z1902,(R (R Z5647 u117 117) u120 120),Z1902,Z1902⟩,⟨Z2589,(R Z7133 u28 28),Z2589,Z2589⟩,⟨Z3690,(R Z7825 u52 52),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z289,(R Z3895 u76 76),Z289,Z289⟩,⟨(R u7 Z1143 7),Z4983,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2080 u120 120),(R (R Z5783 u117 117) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7375 u52 52),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R Z461 u26 26),Z4351,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R Z5253 u100 100),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨Z2258,Z6910,Z2258,Z2258⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7605,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z689,(R Z4640 u120 120),Z689,Z689⟩,⟨Z1729,(R Z5485 u120 120),Z1729,Z1729⟩,⟨Z2458,(R Z7029 u52 52),Z2458,Z2458⟩,⟨Z3512,(R (R Z7739 u28 28) u52 52),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z853 65),(R Z4827 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1950,(R (R Z5669 u100 100) u120 120),Z1950,Z1950⟩,⟨Z2645,(R Z7168 u52 52),Z2645,Z2645⟩,⟨Z3738,(R Z7851 u52 52),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 (R u82 Z907 82) 90),(R Z4833 u76 76),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1955,(R (R Z5683 u100 100) u117 117),Z1955,Z1955⟩,⟨Z2651,Z7191,Z2651,Z2651⟩⟩,⟨⟨Z294,(R Z3975 u76 76),Z294,Z294⟩,⟨(R u71 Z1158 71),(R Z4988 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2093 57),(R Z5820 u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7393 u52 52),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z476 90),Z4363,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1553,Z5260,Z1553,Z1553⟩,⟨(R Z2264 u43 43),Z6921,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u126 Z3303 126),Z7612,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z701 u94 94),Z4655,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1743,(R Z5496 u120 120),Z1743,Z1743⟩,⟨Z2472,Z7041,Z2472,Z2472⟩,⟨Z3527,(R Z7745 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3786,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),(R Z4853 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1975,(R (R Z5703 u100 100) u117 117),Z1975,Z1975⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7241,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4030 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u20 Z1194 20),Z5010,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2161,(R (R Z5847 u117 117) u120 120),Z2161,Z2161⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7447 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4470 u100 100),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1609,(R Z5288 u117 117),Z1609,Z1609⟩,⟨Z2336,Z6959,Z2336,Z2336⟩,⟨Z3359,Z7639,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z736 71),(R Z4699 u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1789 u3 3) u43 43),Z5600,(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨Z2497,Z7069,Z2497,Z2497⟩,⟨Z3617,(R (R Z7768 u28 28) u52 52),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3829,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1076,(R Z4884 u76 76),Z1076,Z1076⟩,⟨(R u71 Z2013 71),Z5733,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2786 62),Z7268,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z4091,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1341,(R Z5039 u120 120),Z1341,Z1341⟩,⟨(R u107 Z2217 107),(R Z6409 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7471,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4500 u100 100) u117 117),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1653 u94 94),Z5435,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u62 Z2368 62),Z6985,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3417,(R Z7693 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z772,(R Z4744 u76 76),Z772,Z772⟩,⟨(R u4 Z1836 4),Z5630,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 Z2535 121),Z7107,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3661,(R Z7810 u52 52),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3876,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u82 Z1114 82),Z4930,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2046,Z5768,Z2046,Z2046⟩,⟨(R u63 Z2836 63),(R Z7322 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4227,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1393 u89 89),Z5240,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u107 Z2237 107),Z6894,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3121 u122 122),(R Z7588 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z669,(R Z4576 u117 117),Z669,Z669⟩,⟨(R u65 Z1701 65),Z5457,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2423 u43 43),(R Z7014 u52 52),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3458,Z7719,Z3458,Z3458⟩⟩,⟨⟨(R Z806 u76 76),(R Z4800 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1923 u117 117),(R Z5656 u100 100),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u82 Z2599 82),Z7147,(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3708,Z7833,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3759,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R u82 Z913 82) u84 84),(R (R Z4838 u76 76) u100 100),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1960,(R Z5688 u100 100),Z1960,Z1960⟩,⟨Z2657,Z7198,Z2657,Z2657⟩⟩,⟨⟨Z298,(R Z3998 u76 76),Z298,Z298⟩,⟨(R u71 Z1167 71),(R Z4994 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),(R Z5825 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2935 57),Z7416,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u90 Z486 90),Z4427,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u63 Z1572 63),(R Z5264 u117 117),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u107 Z2274 107),Z6925,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3320,(R Z7616 u52 52),Z3320,Z3320⟩⟩,⟨⟨Z705,Z4666,Z705,Z705⟩,⟨Z1756,(R Z5504 u117 117),Z1756,Z1756⟩,⟨(R Z2479 u64 64),Z7045,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3533,(R Z7749 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3803,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,(R Z4860 u76 76),Z969,Z969⟩,⟨(R u7 Z1984 7),Z5711,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2735,(R Z7246 u52 52),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4036 u76 76) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u20 Z1201 20),Z5016,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2166,Z5855,Z2166,Z2166⟩,⟨(R u57 Z3020 57),(R (R Z7451 u28 28) u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z550,(R Z4475 u100 100),Z550,Z550⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5294 u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2345 u125 125),Z6968,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3376,(R Z7665 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4711 u117 117) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1805 107),(R Z5605 u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2501,Z7075,Z2501,Z2501⟩,⟨Z3632,Z7773,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1097 u18 18),(R (R Z4890 u76 76) u117 117),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u71 Z2021 71),(R Z5739 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2792 62),Z7274,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4103,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1372,(R (R Z5051 u117 117) u120 120),Z1372,Z1372⟩,⟨(R u107 Z2222 107),Z6513,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3102,Z7483,Z3102,Z3102⟩⟩,⟨⟨(R u93 Z637 93),(R Z4508 u100 100),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1658 u94 94),Z5441,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2384 126),(R Z6990 u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3427,Z7701,Z3427,Z3427⟩⟩,⟨⟨Z777,(R (R Z4748 u76 76) u120 120),Z777,Z777⟩,⟨Z1877,(R Z5635 u120 120),Z1877,Z1877⟩,⟨(R u121 Z2548 121),Z7123,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3670,(R Z7817 u52 52),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z247,Z3880,Z247,Z247⟩,⟨(R Z1126 u94 94),Z4956,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2053,Z5772,Z2053,Z2053⟩,⟨(R u63 Z2842 63),Z7346,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4244 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1433 90),(R Z5244 u120 120),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u107 Z2241 107),Z6898,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7592 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z675,Z4623,Z675,Z675⟩,⟨Z1712,Z5467,Z1712,Z1712⟩,⟨(R u107 Z2432 107),(R Z7020 u52 52),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3472,Z7727,Z3472,Z3472⟩⟩,⟨⟨(R Z810 u76 76),(R Z4805 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1931,(R (R Z5660 u100 100) u120 120),Z1931,Z1931⟩,⟨Z2613,Z7153,Z2613,Z2613⟩,⟨Z3725,(R Z7840 u52 52),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z922 20),(R (R Z4843 u76 76) u100 100),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1965,(R Z5693 u100 100),Z1965,Z1965⟩,⟨Z2661,Z7220,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z308 7),(R Z4010 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),(R (R Z4998 u100 100) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5830,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z2945 57),(R Z7434 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z499,Z4443,Z499,Z499⟩,⟨(R u93 Z1582 93),Z5270,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2297,(R Z6930 u52 52),Z2297,Z2297⟩,⟨Z3328,Z7623,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z714 7),(R Z4679 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1760 u100 100),(R Z5590 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2485,Z7049,Z2485,Z2485⟩,⟨Z3602,(R Z7754 u28 28),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3809,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1044 u29 29),(R (R Z4865 u76 76) u120 120),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1992 7),Z5715,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2744 u61 61),(R Z7250 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4043 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1229 u84 84),Z5029,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2177,(R Z5864 u117 117),Z2177,Z2177⟩,⟨(R u57 Z3033 57),(R Z7459 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4490 u100 100),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1639,(R Z5300 u120 120),Z1639,Z1639⟩,⟨(R u62 Z2354 62),Z6974,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3384,Z7678,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z751 71),(R Z4723 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1820,Z5611,Z1820,Z1820⟩,⟨Z2505,(R Z7097 u28 28),Z2505,Z2505⟩,⟨Z3641,Z7799,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),Z3862,(R u20 (R u4 Z160 4) 20),(R u20 (R u4 Z160 4) 20)⟩,⟨(R Z1101 u18 18),(R Z4896 u76 76),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2030,(R Z5748 u117 117),Z2030,Z2030⟩,⟨(R (R Z2821 u117 117) u120 120),Z7283,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4115,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1376,Z5214,Z1376,Z1376⟩,⟨(R u107 Z2226 107),Z6885,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3107,(R Z7568 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z653,Z4530,Z653,Z653⟩,⟨(R u1 Z1669 1),(R Z5447 u100 100),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u126 Z2391 126),(R Z6995 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3445,Z7708,Z3445,Z3445⟩⟩,⟨⟨Z787,(R Z4773 u76 76),Z787,Z787⟩,⟨Z1897,(R Z5640 u120 120),Z1897,Z1897⟩,⟨(R (R Z2582 u18 18) u52 52),(R Z7128 u28 28),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3675,Z7822,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z270,Z3884,Z270,Z270⟩,⟨(R u7 Z1137 7),(R Z4979 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5779 u117 117),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7370,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z440,(R Z4324 u100 100),Z440,Z440⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z5250 u100 100),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2255,Z6905,Z2255,Z2255⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7596 u28 28),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z680,(R Z4635 u117 117),Z680,Z680⟩,⟨Z1723,Z5482,Z1723,Z1723⟩,⟨(R Z2451 u127 127),(R Z7025 u52 52),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3503,(R Z7732 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z4810 u76 76) u120 120),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1947,(R Z5666 u100 100),Z1947,Z1947⟩,⟨Z2642,Z7158,Z2642,Z2642⟩,⟨Z3733,(R Z7846 u52 52),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z943 u3 3),(R (R Z4847 u76 76) u100 100),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1971,(R (R Z5698 u100 100) u117 117),Z1971,Z1971⟩,⟨Z2665,Z7227,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z318 71),(R Z4020 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u20 Z1183 20),Z5004,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2151,(R Z5839 u117 117),Z2151,Z2151⟩,⟨(R u121 Z2956 121),(R Z7442 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z518 u3 3) u43 43),(R Z4455 u117 117),(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨(R u93 Z1591 93),Z5275,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2319 u61 61),Z6939,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3351,Z7629,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z722 7),(R Z4684 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1764 u100 100),(R (R Z5594 u100 100) u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2489,(R Z7058 u28 28),Z2489,Z2489⟩,⟨Z3613,(R (R Z7761 u28 28) u52 52),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1051 93),(R (R Z4879 u76 76) u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1997 7),(R Z5728 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2777 62),Z7261,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4074 u100 100),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5034,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2186 u122 122),Z6289,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7465,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z599,(R Z4495 u100 100),Z599,Z599⟩,⟨Z1649,(R (R Z5307 u117 117) u120 120),Z1649,Z1649⟩,⟨(R u62 Z2362 62),Z6978,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3390,(R Z7689 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z764,(R (R Z4739 u76 76) u100 100),Z764,Z764⟩,⟨(R u4 Z1827 4),Z5625,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2512 57),Z7102,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3647,Z7804,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3868,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1106,Z4924,Z1106,Z1106⟩,⟨Z2038,Z5763,Z2038,Z2038⟩,⟨Z2828,(R Z7290 u52 52),Z2828,Z2828⟩⟩,⟨⟨(R Z386 u68 68),(R Z4206 u100 100),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1388 u89 89),(R Z5235 u100 100),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R u107 Z2233 107),Z6890,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3117,(R Z7578 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z664,(R Z4543 u120 120),Z664,Z664⟩,⟨(R u65 Z1694 65),(R (R Z5451 u100 100) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2404 63),Z7009,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3452,Z7713,Z3452,Z3452⟩⟩,⟨⟨Z799,(R Z4778 u76 76),Z799,Z799⟩,⟨Z1919,(R Z5648 u117 117),Z1919,Z1919⟩,⟨(R u82 Z2590 82),Z7141,(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3691,Z7827,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z290,Z3915,Z290,Z290⟩,⟨(R u7 Z1145 7),Z4984,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5784 u117 117),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7379,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z462,(R Z4355 u117 117),Z462,Z462⟩,⟨(R u62 Z1515 62),(R (R Z5254 u100 100) u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2259,Z6911,Z2259,Z2259⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7607,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z691,Z4642,Z691,Z691⟩,⟨Z1732,Z5486,Z1732,Z1732⟩,⟨Z2459,(R Z7032 u52 52),Z2459,Z2459⟩,⟨Z3519,(R Z7741 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z856 65),(R Z4828 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1951,(R Z5670 u100 100),Z1951,Z1951⟩,⟨Z2646,Z7169,Z2646,Z2646⟩,⟨Z3739,(R Z7852 u52 52),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 (R u82 Z908 82) 90),(R (R Z4834 u76 76) u117 117),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1956,(R (R Z5684 u100 100) u120 120),Z1956,Z1956⟩,⟨Z2652,(R Z7192 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z295,(R Z3983 u76 76),Z295,Z295⟩,⟨(R u71 Z1161 71),Z4989,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2100 57),Z5821,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2902 u64 64),Z7412,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4422 u100 100),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1559,Z5261,Z1559,Z1559⟩,⟨(R Z2267 u43 43),(R Z6922 u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u126 Z3306 126),Z7613,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4659 u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1744,Z5497,Z1744,Z1744⟩,⟨(R Z2475 u64 64),Z7042,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3528,(R (R Z7746 u28 28) u52 52),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3787,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R (R Z4855 u76 76) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1976,(R (R Z5705 u100 100) u120 120),Z1976,Z1976⟩,⟨(R (R Z2716 u84 84) u100 100),Z7242,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4031 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u20 Z1195 20),Z5013,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2162,(R Z5848 u117 117),Z2162,Z2162⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7448 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4471 u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1614,(R Z5289 u120 120),Z1614,Z1614⟩,⟨Z2339,(R Z6961 u28 28),Z2339,Z2339⟩,⟨Z3372,(R Z7645 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z739 71),Z4703,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1790 u3 3) u43 43),Z5601,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨Z2498,Z7071,Z2498,Z2498⟩,⟨Z3618,Z7769,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1078,(R (R Z4885 u76 76) u117 117),Z1078,Z1078⟩,⟨(R u71 Z2016 71),(R Z5734 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2787 62),Z7269,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z4094,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1358,Z5040,Z1358,Z1358⟩,⟨(R u107 Z2219 107),Z6445,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7472 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4502 u100 100) u120 120),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1654 u94 94),Z5437,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2377 126),Z6986,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3422,(R (R Z7695 u28 28) u52 52),Z3422,Z3422⟩⟩,⟨⟨Z774,(R Z4745 u76 76),Z774,Z774⟩,⟨(R Z1839 u52 52),Z5632,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2541 121),Z7114,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,Z7812,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3877,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u82 Z1115 82),(R Z4933 u117 117),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2047,Z5769,Z2047,Z2047⟩,⟨Z2838,Z7325,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z415 65),Z4231,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1421 90),Z5241,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u107 Z2238 107),Z6895,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u62 Z3191 62),(R Z7589 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z670,(R Z4578 u120 120),Z670,Z670⟩,⟨(R u65 Z1703 65),(R Z5461 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2428 107),Z7016,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3469,(R Z7721 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4801 u76 76) u100 100),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1924,(R Z5657 u100 100),Z1924,Z1924⟩,⟨(R u82 Z2602 82),Z7148,(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3710,Z7834,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3760,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R (R Z4839 u76 76) u100 100),Z917,Z917⟩,⟨Z1961,(R (R Z5689 u100 100) u117 117),Z1961,Z1961⟩,⟨Z2658,(R Z7200 u52 52),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z302 7),(R Z3999 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1169 71),(R Z4995 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),Z5826,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2936 57),Z7418,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4431,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1574 u29 29),(R Z5265 u120 120),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2280,Z6926,Z2280,Z2280⟩,⟨Z3321,Z7617,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z707 7),Z4667,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1757,(R Z5506 u120 120),Z1757,Z1757⟩,⟨(R Z2480 u64 64),Z7046,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3534,(R Z7750 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3805,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 (R u4 Z976 4) 20),(R Z4861 u76 76),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨(R u7 Z1986 7),Z5712,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2740 u61 61),Z7247,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4038 u76 76) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1202,(R Z5017 u117 117),Z1202,Z1202⟩,⟨Z2171,(R (R Z5857 u117 117) u120 120),Z2171,Z2171⟩,⟨(R u57 Z3022 57),(R Z7452 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4482 u100 100),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5295 u120 120),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2346 u125 125),(R Z6969 u52 52),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3378,Z7674,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4712 u117 117) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1808 107),Z5606,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2502,Z7078,Z2502,Z2502⟩,⟨Z3633,Z7777,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1098 u18 18),(R (R Z4891 u76 76) u120 120),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u71 Z2022 71),Z5741,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2815 126),Z7275,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4107 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1373,Z5209,Z1373,Z1373⟩,⟨(R u107 Z2223 107),(R Z6525 u52 52),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3104,(R Z7484 u52 52),Z3104,Z3104⟩⟩,⟨⟨(R u93 Z644 93),Z4514,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1659,(R Z5443 u100 100),Z1659,Z1659⟩,⟨(R u126 Z2386 126),Z6991,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3428,(R Z7703 u52 52),Z3428,Z3428⟩⟩,⟨⟨Z779,(R Z4749 u76 76),Z779,Z779⟩,⟨Z1879,Z5636,Z1879,Z1879⟩,⟨(R Z2556 u117 117),Z7124,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3671,Z7818,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z267,Z3881,Z267,Z267⟩,⟨Z1129,Z4958,Z1129,Z1129⟩,⟨Z2055,(R Z5775 u117 117),Z2055,Z2055⟩,⟨(R u63 Z2843 63),(R Z7355 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u65 Z428 65),Z4247,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5245,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2242,(R Z6899 u52 52),Z2242,Z2242⟩,⟨(R u126 Z3201 126),(R Z7593 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z676,Z4626,Z676,Z676⟩,⟨Z1713,(R Z5469 u117 117),Z1713,Z1713⟩,⟨(R u107 Z2434 107),Z7022,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3475,(R Z7728 u52 52),Z3475,Z3475⟩⟩,⟨⟨Z811,(R Z4806 u76 76),Z811,Z811⟩,⟨Z1937,(R Z5661 u100 100),Z1937,Z1937⟩,⟨Z2632,Z7154,Z2632,Z2632⟩,⟨Z3727,(R Z7842 u52 52),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z924 20),(R (R Z4844 u76 76) u100 100),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1966,(R (R Z5694 u100 100) u117 117),Z1966,Z1966⟩,⟨Z2662,Z7222,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z314 7),(R Z4011 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),(R (R Z4999 u100 100) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),(R (R Z5832 u117 117) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2946 57),Z7436,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z514 u3 3),Z4447,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1584,Z5271,Z1584,Z1584⟩,⟨Z2310,Z6931,Z2310,Z2310⟩,⟨Z3335,(R Z7625 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z716 7),(R Z4680 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1761 u100 100),(R Z5591 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2486,Z7050,Z2486,Z2486⟩,⟨Z3606,(R (R Z7757 u28 28) u52 52),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3821,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1046,(R Z4866 u76 76),Z1046,Z1046⟩,⟨(R u7 Z1993 7),Z5725,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2745 u61 61),(R Z7252 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4055,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5030,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2180,(R Z5866 u120 120),Z2180,Z2180⟩,⟨(R u121 Z3046 121),Z7461,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z559,(R Z4491 u100 100),Z559,Z559⟩,⟨Z1640,Z5301,Z1640,Z1640⟩,⟨(R u62 Z2356 62),Z6975,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3385,(R Z7680 u52 52),Z3385,Z3385⟩⟩,⟨⟨Z754,(R Z4734 u76 76),Z754,Z754⟩,⟨(R u4 Z1822 4),(R Z5613 u117 117),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2506,Z7099,Z2506,Z2506⟩,⟨Z3642,Z7800,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),Z3863,(R u20 (R u4 Z161 4) 20),(R u20 (R u4 Z161 4) 20)⟩,⟨(R Z1102 u18 18),(R (R (R Z4898 u76 76) u117 117) u120 120),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2033,(R Z5750 u120 120),Z2033,Z2033⟩,⟨Z2825,(R Z7285 u52 52),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z368 71),Z4195,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1377,(R Z5218 u117 117),Z1377,Z1377⟩,⟨(R u107 Z2228 107),Z6886,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3114,Z7571,Z3114,Z3114⟩⟩,⟨⟨Z654,Z4535,Z654,Z654⟩,⟨(R u1 Z1672 1),(R Z5448 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2393 126),(R Z6996 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3446,Z7709,Z3446,Z3446⟩⟩,⟨⟨Z788,(R Z4774 u76 76),Z788,Z788⟩,⟨Z1898,Z5641,Z1898,Z1898⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z7130 u28 28),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3677,Z7823,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z287,Z3885,Z287,Z287⟩,⟨(R u7 Z1139 7),Z4980,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2078 u100 100),(R Z5780 u120 120),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7371,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z444,Z4342,Z444,Z444⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5251 u100 100),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2256,(R Z6907 u28 28),Z2256,Z2256⟩,⟨(R u63 Z3230 63),Z7601,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z683,(R Z4638 u120 120),Z683,Z683⟩,⟨Z1724,Z5483,Z1724,Z1724⟩,⟨Z2454,Z7026,Z2454,Z2454⟩,⟨Z3505,(R Z7733 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z4811 u76 76),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1948,(R Z5667 u100 100),Z1948,Z1948⟩,⟨Z2643,Z7159,Z2643,Z2643⟩,⟨Z3735,(R Z7848 u52 52),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3782,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z956,(R Z4849 u76 76),Z956,Z956⟩,⟨Z1972,(R (R Z5699 u100 100) u120 120),Z1972,Z1972⟩,⟨Z2694,Z7234,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z319 71),(R Z4022 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u20 Z1189 20),Z5005,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2157,(R Z5840 u120 120),Z2157,Z2157⟩,⟨(R u121 Z2961 121),(R Z7444 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R Z4456 u117 117),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R Z1604 u127 127),Z5285,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2320 u61 61),Z6940,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3352,(R Z7632 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z723 7),Z4687,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,(R (R Z5595 u100 100) u120 120),Z1765,Z1765⟩,⟨Z2491,Z7061,Z2491,Z2491⟩,⟨Z3614,(R Z7762 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1054 93),(R (R Z4880 u76 76) u120 120),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2007 71),(R Z5729 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2780 62),Z7265,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4079,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5036,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2187 u122 122),Z6305,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z3059 121),(R Z7466 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4496 u100 100),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1650,(R Z5308 u117 117),Z1650,Z1650⟩,⟨(R u62 Z2364 62),Z6979,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3412,(R Z7690 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z765,(R Z4740 u76 76),Z765,Z765⟩,⟨Z1829,Z5626,Z1829,Z1829⟩,⟨(R u57 Z2515 57),Z7103,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3651,(R Z7806 u52 52),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3873,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u82 Z1108 82),(R Z4925 u100 100),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2041,(R Z5764 u117 117),Z2041,Z2041⟩,⟨(R u63 Z2830 63),(R Z7292 u52 52),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z387,(R Z4207 u100 100),Z387,Z387⟩,⟨(R Z1389 u89 89),Z5236,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R u107 Z2234 107),(R Z6891 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3118 u122 122),Z7581,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z665,Z4566,Z665,Z665⟩,⟨(R u65 Z1695 65),(R Z5452 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2411 63),Z7010,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3454,Z7714,Z3454,Z3454⟩⟩,⟨⟨Z800,(R (R Z4780 u76 76) u117 117),Z800,Z800⟩,⟨(R Z1920 u117 117),(R Z5650 u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u82 Z2593 82),(R Z7143 u52 52),(R u82 Z2593 82),(R u82 Z2593 82)⟩,⟨Z3692,(R Z7828 u52 52),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z291,(R Z3927 u100 100),Z291,Z291⟩,⟨(R u7 Z1146 7),Z4985,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5786 u120 120),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z2882,Z7384,Z2882,Z2882⟩⟩,⟨⟨(R Z464 u26 26),(R Z4356 u117 117),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u62 Z1516 62),(R (R Z5255 u100 100) u120 120),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2260,Z6913,Z2260,Z2260⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7608,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z693,Z4643,Z693,Z693⟩,⟨Z1734,Z5488,Z1734,Z1734⟩,⟨Z2461,(R Z7036 u52 52),Z2461,Z2461⟩,⟨Z3521,(R Z7742 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z4830 u76 76),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1952,(R Z5680 u100 100),Z1952,Z1952⟩,⟨Z2647,(R Z7170 u52 52),Z2647,Z2647⟩,Z3741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37803 ok37803)
