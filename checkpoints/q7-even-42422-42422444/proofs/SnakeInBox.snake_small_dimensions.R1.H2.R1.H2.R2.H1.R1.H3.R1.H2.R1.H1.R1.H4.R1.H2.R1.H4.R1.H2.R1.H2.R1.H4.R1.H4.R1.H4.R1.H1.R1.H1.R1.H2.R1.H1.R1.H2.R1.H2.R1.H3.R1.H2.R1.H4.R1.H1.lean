import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s40591 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309887) (lf 7969885243834116915238) (lf 57349)) (node (lf 35736342749209) (lf 1026943869671735392) (lf 35736342749209) (lf 35736342749209)) (node (lf 15503843527) (lf 9150539935839179931724) (lf 15503843527) (lf 15503843527)) (node (lf 9445746397716005191888) (lf 936849886958714892) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 352267) (lf 3539301) (lf 1044949475510583358) (lf 352267)) (node (lf 2617548809) (lf 1026932871938015256) (lf 2617548809) (lf 2617548809)) (node (lf 8117504253868195217548) (lf 6051162634893771505672) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 61030076604459) (lf 1044931880505704468) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10805715085) (lf 119852807421963) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 8412697168098940895260) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726246480931749908) (lf 7969732104954111623176) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 991351) (lf 7969849206241004863510) (lf 991351) (lf 991351))) (node (node (lf 85232590831888008332066826) (lf 125353386082358) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691323553) (lf 1035933474257109046) (lf 106115691323553) (lf 106115691323553)) (node (lf 1810525) (lf 6493920523659648335884) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 7969849211738563002400) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1138823) (lf 3227975) (lf 7969903260431649685546) (lf 1138823)) (node (lf 123708011454623) (lf 1117019160485757030) (lf 123708011454623) (lf 123708011454623)) (node (lf 14564237449) (lf 8265123246295321624660) (lf 14564237449) (lf 14564237449)) (node (lf 15504007363) (lf 8781623033578455236620) (lf 15504007363) (lf 15504007363))) (node (node (lf 112711552868493) (lf 3482023) (lf 1044957173836922968) (lf 112711552868493)) (node (lf 11745452195) (lf 123152416636952) (lf 11745452195) (lf 11745452195)) (node (lf 14027448523) (lf 6493920521460625080328) (lf 14027448523) (lf 14027448523)) (node (lf 7315497005) (lf 7969930269934786052116) (lf 7315497005) (lf 7315497005))) (node (node (lf 10134659219) (lf 85770967105564) (lf 10134659219) (lf 10134659219)) (node (lf 105564995961004) (lf 954857684640120876) (lf 105564995961004) (lf 105564995961004)) (node (lf 16577667223) (lf 8781415865796572561416) (lf 16577667223) (lf 16577667223)) (node (lf 136905775325369) (lf 1044957169407737878) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 51129237069837) (lf 1026926277217255488) (lf 51129237069837) (lf 51129237069837)) (node (lf 6644342851) (lf 1008926169741606966) (lf 6644342851) (lf 6644342851)) (node (lf 15101305037) (lf 7010438364923710062604) (lf 15101305037) (lf 15101305037)) (node (lf 3293463) (lf 7674593222366639472676) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 1044943977012838448) (lf 2483134469)) (node (lf 11476967587) (lf 85769020735512) (lf 11476967587) (lf 11476967587)) (node (lf 99740291179273090748661770) (lf 8486511200076538052698) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1062977070778040516) (lf 6125012668180596998164) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 385031) (lf 3391869) (lf 385031) (lf 385031)) (node (lf 130304007577771) (lf 774704904928591900) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436448785) (lf 7010438362724686807048) (lf 5436448785) (lf 5436448785)) (node (lf 7449927727) (lf 6493992586751244533782) (lf 7449927727) (lf 7449927727))) (node (node (lf 117108525670547) (lf 85769020735499) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711688377) (lf 8043699245025388494892) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769369) (lf 1071957875511640072) (lf 66526963769369) (lf 66526963769369)) (node (lf 1941725) (lf 1044949473094664218) (lf 1941725) (lf 1941725))) (node (node (lf 121506840682645) (lf 112157300195339) (lf 121506840682645) (lf 121506840682645)) (node (lf 55531042086981) (lf 8043699256020504772672) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025195679) (lf 6493974566855176880140) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178785) (lf 7674701308757696561188) (lf 3178785) (lf 3178785)))) (node (node (node (lf 188423) (lf 3244383) (lf 936853188446388286) (lf 188423)) (node (lf 125905692565637) (lf 123151745204248) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388872717) (lf 9150621013826612281444) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407277777063) (lf 8781370836397368541204) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1433759) (lf 123154362793995) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 864776897476165660) (lf 4228259887) (lf 4228259887)) (node (lf 6107586579) (lf 6493974564656153624584) (lf 6107586579) (lf 6107586579)) (node (lf 958547) (lf 828759098526138390) (lf 958547) (lf 958547))) (node (node (lf 18143619768341) (lf 1008900883859898412) (lf 18143619768341) (lf 18143619768341)) (node (lf 4228309023) (lf 9150566939844758159404) (lf 4228309023) (lf 4228309023)) (node (lf 52232909840411) (lf 8191264170624869285896) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293443) (lf 7453250305681208459296) (lf 3293443) (lf 3293443))) (node (node (lf 4228112407) (lf 1117009265149542484) (lf 4228112407) (lf 4228112407)) (node (lf 14295801989) (lf 9150566950839874437184) (lf 14295801989) (lf 14295801989)) (node (lf 12986944728738332016672) (lf 1044926382410612748) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244331) (lf 7674638259462424887334) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548869) (lf 3440961) (lf 8781559997477323096102) (lf 548869)) (node (lf 53328528777241) (lf 123152416636939) (lf 53328528777241) (lf 53328528777241)) (node (lf 15637995717) (lf 981896876067078220) (lf 15637995717) (lf 15637995717)) (node (lf 9445746397715736690848) (lf 1044939576550342668) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 1400971) (lf 3457383) (lf 1071984267817238596) (lf 1400971)) (node (lf 162730271342600) (lf 981901273039798296) (lf 162730271342600) (lf 162730271342600)) (node (lf 8707854109071898083468) (lf 7231754255613330292744) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13355929156955920744490) (lf 7231979442191768993812) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 11879456905) (lf 125353386082328) (lf 11879456905) (lf 11879456905)) (node (lf 4362477615) (lf 8412724189696705167388) (lf 4362477615) (lf 4362477615)) (node (lf 990910679573217476) (lf 7010510420318724866056) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 974903) (lf 7674737329858134196246) (lf 974903) (lf 974903))) (node (node (lf 10537361555) (lf 7113981963) (lf 10537361555) (lf 10537361555)) (node (lf 141300197695665) (lf 981896874993221686) (lf 141300197695665) (lf 141300197695665)) (node (lf 6241869853) (lf 7305577262904345001996) (lf 6241869853) (lf 6241869853)) (node (lf 3260687) (lf 1044943975939096608) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204363) (lf 3162443) (lf 855785096081817648) (lf 1204363)) (node (lf 123708011454609) (lf 136348502524010) (lf 123708011454609) (lf 123708011454609)) (node (lf 15638077577) (lf 9150566961834990714964) (lf 15638077577) (lf 15638077577)) (node (lf 59930162274341) (lf 6124994653782087483412) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 112711552966797) (lf 3473779) (lf 112711552966797) (lf 112711552966797)) (node (lf 33538393350187) (lf 1117018059967332376) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893198023) (lf 7453151213295266594824) (lf 13893198023) (lf 13893198023)) (node (lf 130307430383788) (lf 1071984264596013076) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 14161207443) (lf 918820090991050763) (lf 14161207443) (lf 14161207443)) (node (lf 3691405331) (lf 1035922479140749356) (lf 3691405331) (lf 3691405331)) (node (lf 14966907031) (lf 7453277314084833198088) (lf 14966907031) (lf 14966907031)) (node (lf 136904835801273) (lf 828750302701420570) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85835946946058649289785356) (lf 1035933474257109003) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 13624713411) (lf 1117012562409111606) (lf 13624713411) (lf 13624713411)) (node (lf 14832738461) (lf 7969669056758351577100) (lf 14832738461) (lf 14832738461)) (node (lf 3162395) (lf 1044928583044513828) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9463472261) (lf 3490133) (lf 8781560002974881234992) (lf 9463472261)) (node (lf 15235113123) (lf 918828887084204056) (lf 15235113123) (lf 15235113123)) (node (lf 120410416439491) (lf 1026940568922259546) (lf 120410416439491) (lf 120410416439491)) (node (lf 1062977070777794724) (lf 7969687075554907602964) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 81605370723245044590002182) (lf 3506557) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 981870486713974812) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573325) (lf 7674521149379438624776) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040706222) (lf 6494001593950499291158) (lf 16040706222) (lf 16040706222))) (node (node (lf 14295474325) (lf 1116978478823964700) (lf 14295474325) (lf 14295474325)) (node (lf 1556634) (lf 918828889097732140) (lf 1556634) (lf 1556634)) (node (lf 15101272277) (lf 1044939576281907208) (lf 15101272277) (lf 15101272277)) (node (lf 210014640652382) (lf 6493992592248802672672) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 990879889489084564) (lf 1117004867103031372) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11953940561512599404548) (lf 918839884214009920) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 14967070879) (lf 7969714092754625363980) (lf 14967070879) (lf 14967070879)) (node (lf 3326241) (lf 8191291207615796346916) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1237127) (lf 3375457) (lf 1071961177267748926) (lf 1237127)) (node (lf 3691307043) (lf 136347495350296) (lf 3691307043) (lf 3691307043)) (node (lf 114912724082885) (lf 792710508083281932) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407143297191) (lf 7674593213570546450452) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187857) (lf 85763786211339) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 8265060165114212745244) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 7674566185375712411656) (lf 14295916691) (lf 14295916691)) (node (lf 811091) (lf 7674638250666331865110) (lf 811091) (lf 811091))) (node (node (lf 48930482233367) (lf 94567328989228) (lf 48930482233367) (lf 48930482233367)) (node (lf 105565935485086) (lf 9150593961442522431532) (lf 105565935485086) (lf 105565935485086)) (node (lf 12765561280206010400794) (lf 1044949471886704648) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3514795) (lf 7674638256163890004000) (lf 3514795) (lf 3514795))) (node (node (lf 10805829783) (lf 1026940568519524363) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311429) (lf 9150593972437638709312) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025179345) (lf 7231889365801174908940) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440941) (lf 855785095410728998) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 1044953871946547238) (lf 286739)) (node (lf 53330676293657) (lf 1035953265466703883) (lf 53330676293657) (lf 53330676293657)) (node (lf 14027382921) (lf 1008918473831350348) (lf 14027382921) (lf 14027382921)) (node (lf 7181475939) (lf 1044943974596919308) (lf 7181475939) (lf 7181475939))) (node (node (lf 80999653353768227677749252) (lf 3457387) (lf 8781623065464292442182) (lf 80999653353768227677749252)) (node (lf 58826892337187) (lf 116555346771992) (lf 58826892337187) (lf 58826892337187)) (node (lf 6376005711) (lf 1044912088490803208) (lf 6376005711) (lf 6376005711)) (node (lf 7315742821) (lf 1044939577087213588) (lf 7315742821) (lf 7315742821))) (node (node (lf 14027202705) (lf 9060565016) (lf 14027202705) (lf 14027202705)) (node (lf 4362477613) (lf 8486529180390187106332) (lf 4362477613) (lf 4362477613)) (node (lf 990910679573102740) (lf 7969741112153366380552) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2023655) (lf 7674755344256643710998) (lf 2023655) (lf 2023655))) (node (node (lf 14698143899) (lf 136348770959414) (lf 14698143899) (lf 14698143899)) (node (lf 1153027620231119024) (lf 112157300195382) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6241820749) (lf 8191020978444014092300) (lf 6241820749) (lf 6241820749)) (node (lf 3195157) (lf 1044949473497317408) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597587) (lf 3391821) (lf 1071957878195994672) (lf 1597587)) (node (lf 8265006124671624773776) (lf 85765531074584) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1044949476048404616) (lf 9150593983432754987092) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 107598678076771388835266596) (lf 7010438369321756573716) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 7527046286980976582794) (lf 3424633) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 774704901438930972) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 1044916486537379848) (lf 16040714439) (lf 16040714439)) (node (lf 909415) (lf 828750302432985110) (lf 909415) (lf 909415))) (node (node (lf 46730922074131) (lf 981870486713761803) (lf 46730922074131) (lf 46730922074131)) (node (lf 1343636) (lf 7822284272944942678060) (lf 1343636) (lf 1343636)) (node (lf 1108007568621060246) (lf 8781442887394336833544) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1121531562716496056) (lf 828753601236353050) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 85837127663780156267462668) (lf 1116998269764829248) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14161600707) (lf 1117015860944044086) (lf 14161600707) (lf 14161600707)) (node (lf 6510338139) (lf 7305604284502109274124) (lf 6510338139) (lf 6510338139)) (node (lf 3293467) (lf 7453277329477995986980) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10000375941) (lf 3342681) (lf 8191327243009885143088) (lf 10000375941)) (node (lf 6778363941) (lf 1026915279751708696) (lf 6778363941) (lf 6778363941)) (node (lf 981896882577490058) (lf 1117012562409242714) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13208400242012121219142) (lf 7010483405318030360596) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1433745) (lf 3408255) (lf 1433745) (lf 1433745)) (node (lf 792728653582860428) (lf 85769020948508) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085556881) (lf 8781325793804024987656) (lf 123709085556881) (lf 123709085556881)) (node (lf 7449747505) (lf 7305658333195195957270) (lf 7449747505) (lf 7449747505))) (node (node (lf 30238247673875) (lf 864785690750451723) (lf 30238247673875) (lf 30238247673875)) (node (lf 4362575917) (lf 8412670155297269645356) (lf 4362575917) (lf 4362575917)) (node (lf 16711950553) (lf 7969876220142187741192) (lf 16711950553) (lf 16711950553)) (node (lf 17249018081) (lf 6494001599448057430048) (lf 17249018081) (lf 17249018081))) (node (node (lf 1302559) (lf 1035944471588290644) (lf 1302559) (lf 1302559)) (node (lf 15369543875) (lf 8412670166292385923136) (lf 15369543875) (lf 15369543875)) (node (lf 53332690018385) (lf 7453223273088327909388) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309863) (lf 1044957170347261988) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1677795333) (lf 3490145) (lf 972886383511928902) (lf 1677795333)) (node (lf 88859811120685952352403462) (lf 1008911876090232856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886871749) (lf 792721503199559712) (lf 130305886871749) (lf 130305886871749)) (node (lf 9076843046387410583718) (lf 8781397857995132813332) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5435957261) (lf 3624075275) (lf 5435957261) (lf 5435957261)) (node (lf 11879702699) (lf 9150503880653881835548) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 6125057697579801018376) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 855785094336987158) (lf 2023651) (lf 2023651))) (node (node (lf 48929945329673) (lf 105562176487478) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738356162593) (lf 1035922479409578028) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245066907) (lf 1044957168468213768) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 882806692772347936) (lf 3227913) (lf 3227913))) (node (node (lf 12819095707) (lf 119855827992666) (lf 12819095707) (lf 12819095707)) (node (lf 1468216364241534982) (lf 1035933474525855808) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 141302345490593) (lf 1044928581433901068) (lf 141302345490593) (lf 141302345490593)) (node (lf 3359031) (lf 936849888703545382) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 7010555475006696325162) (lf 1138821)) (node (lf 87046201075363972919787536) (lf 1117018060974129252) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14564335813) (lf 9150611993433217990732) (lf 14564335813) (lf 14564335813)) (node (lf 7181459491) (lf 1044946173620207628) (lf 7181459491) (lf 7181459491))) (node (node (lf 95117487743109) (lf 3375473) (lf 1071984268219891786) (lf 95117487743109)) (node (lf 10994736874783047434250) (lf 119853881704472) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449731147) (lf 5903624711100845686792) (lf 7449731147) (lf 7449731147)) (node (lf 893005) (lf 1044942875622146068) (lf 893005) (lf 893005))) (node (node (lf 1812111379) (lf 136348502523928) (lf 1812111379) (lf 1812111379)) (node (lf 4362477585) (lf 9150620974244193681436) (lf 4362477585) (lf 4362477585)) (node (lf 14967054535) (lf 6494019600652427411464) (lf 14967054535) (lf 14967054535)) (node (lf 1693419988264583256) (lf 8191291199919214952470) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 18143888236565) (lf 981890280943468608) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 1026937269984591926) (lf 1597507) (lf 1597507)) (node (lf 14832853205) (lf 6051207673089068548108) (lf 14832853205) (lf 14832853205)) (node (lf 3162391) (lf 6494001601647080685604) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409359877) (lf 3211601) (lf 7305793455477668479024) (lf 1409359877)) (node (lf 2617548835) (lf 981870486713761816) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 1035944469642133588) (lf 1663051) (lf 1663051)) (node (lf 130307766132933) (lf 7969669061156398088212) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 647185) (lf 3539321) (lf 647185) (lf 647185)) (node (lf 90673421238057828838834188) (lf 8043555121041219354652) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53331750412365) (lf 6124994647185017716744) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449960551) (lf 8191075027137100775446) (lf 7449960551) (lf 7449960551))) (node (node (lf 83418980732527781374738436) (lf 1026906483658555403) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437260579116744491030) (lf 8486367059599694495788) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1777753) (lf 936849886690279432) (lf 1777753) (lf 1777753)) (node (lf 761917) (lf 855785094605422618) (lf 761917) (lf 761917))) (node (node (lf 121506840682651) (lf 1008918473160097803) (lf 121506840682651) (lf 121506840682651)) (node (lf 8338874188302428700867) (lf 126450951569462) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6376087583) (lf 1044919785340747788) (lf 6376087583) (lf 6376087583)) (node (lf 3440925) (lf 855785095276511268) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221666949) (lf 3473755) (lf 1071984266475061296) (lf 13221666949)) (node (lf 125905692565667) (lf 105557411676184) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921869) (lf 1035951066711900256) (lf 44535388921869) (lf 44535388921869)) (node (lf 128108608643271) (lf 7674566191972782178324) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1695883) (lf 3539327) (lf 1695883) (lf 1695883)) (node (lf 1062946280693858444) (lf 8043645193033766928412) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107603027) (lf 6493947543058389352456) (lf 6107603027) (lf 6107603027)) (node (lf 202317522141232) (lf 1044926383081701398) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 10256632915856673923078) (lf 954857684640038923) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1564735) (lf 8265123224305089069100) (lf 1564735) (lf 1564735)) (node (lf 16711885013) (lf 8191246156226359771144) (lf 16711885013) (lf 16711885013)) (node (lf 3162371) (lf 7969741125347505913888) (lf 3162371) (lf 3162371))) (node (node (lf 6375612447) (lf 116557561544788) (lf 6375612447) (lf 6375612447)) (node (lf 14295867589) (lf 8265123235300205346880) (lf 14295867589) (lf 14295867589)) (node (lf 53332287299617) (lf 7010510422517748121612) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457321) (lf 7453250308979743342630) (lf 3457321) (lf 3457321)))) (node (node (node (lf 79174032212100) (lf 3391845) (lf 7969876249829001691198) (lf 79174032212100)) (node (lf 126455045701766) (lf 1116998268757737496) (lf 126455045701766) (lf 126455045701766)) (node (lf 121510062301325) (lf 5460866824533992112136) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638257893) (lf 1044928581970771988) (lf 15638257893) (lf 15638257893))) (node (node (lf 3288604689) (lf 112155286503435) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 8486457122796149047324) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 7010501413119470108680) (lf 48933972254741) (lf 48933972254741)) (node (lf 991349) (lf 972878684648833046) (lf 991349) (lf 991349))) (node (node (lf 10330573015638421438472) (lf 119855827861558) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1441187618913386528) (lf 954868679756480566) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 999920078253867162) (lf 5903624713299868942348) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195149) (lf 999900283084193824) (lf 3195149) (lf 3195149))) (node (node (lf 14966841503) (lf 1117012562409111563) (lf 14966841503) (lf 14966841503)) (node (lf 12027736546106338197510) (lf 8265096220299510841420) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 141302345441489) (lf 1044931879968833548) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244349) (lf 1071957877524906022) (lf 3244349) (lf 3244349)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 8191246172719034187814) (lf 90117)) (node (lf 53328528793625) (lf 1035951068658057312) (lf 53328528793625) (lf 53328528793625)) (node (lf 1892551) (lf 8265123241897275113548) (lf 1892551) (lf 1892551)) (node (lf 8302034753247350751392) (lf 127555697999884) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 614411) (lf 3359079) (lf 8191327250706466537534) (lf 614411)) (node (lf 3288653833) (lf 1035940071326973976) (lf 3288653833) (lf 3288653833)) (node (lf 8707800064226900869260) (lf 6124949611188743929864) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13355938164705535475786) (lf 8781442893991406600212) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 11879456909) (lf 123151744958471) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 8486484144393913319452) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400518164) (lf 1044925282630533128) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147495) (lf 1044939577221431318) (lf 8121147495) (lf 8121147495))) (node (node (lf 10404368998033136959498) (lf 126452897726518) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 141300197744817) (lf 105560230330422) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510321755) (lf 828743704692031500) (lf 6510321755) (lf 6510321755)) (node (lf 3162383) (lf 8191210140623480274976) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204359) (lf 3260743) (lf 8781559999676346351658) (lf 1204359)) (node (lf 106113677893777) (lf 1117019159478976523) (lf 106113677893777) (lf 106113677893777)) (node (lf 15637979273) (lf 8412697198885266473044) (lf 15637979273) (lf 15637979273)) (node (lf 15504007331) (lf 1071984264059142156) (lf 15504007331) (lf 15504007331))) (node (node (lf 95118293049477) (lf 3506545) (lf 1071984269159415896) (lf 95118293049477)) (node (lf 783720904639398026) (lf 1117015860944044056) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027448519) (lf 828743704423596040) (lf 14027448519) (lf 14027448519)) (node (lf 15906676941) (lf 1044949472692011028) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403094675) (lf 85765531074571) (lf 10403094675) (lf 10403094675)) (node (lf 97318457409680) (lf 981879282806997036) (lf 97318457409680) (lf 97318457409680)) (node (lf 14967005383) (lf 828759097586614280) (lf 14967005383) (lf 14967005383)) (node (lf 141303956185305) (lf 1071984264730230806) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 18143888187405) (lf 1026926274868150283) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 1026940568519524406) (lf 5033746499) (lf 5033746499)) (node (lf 15101304989) (lf 7231799293808627335180) (lf 15101304989) (lf 15101304989)) (node (lf 3326231) (lf 7969741127546529169444) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 8781541988576371720240) (lf 4630618117)) (node (lf 15235063971) (lf 1116978477548142616) (lf 15235063971) (lf 15235063971)) (node (lf 113813212455107) (lf 1008926170412744794) (lf 113813212455107) (lf 113813212455107)) (node (lf 1062977070778040484) (lf 6272586620770541846548) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 385055) (lf 3416479) (lf 385055) (lf 385055)) (node (lf 95119232770189) (lf 9150359765465805717532) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223377) (lf 7231799291609604079624) (lf 6510223377) (lf 6510223377)) (node (lf 16040902862) (lf 7010501420816051503126) (lf 16040902862) (lf 16040902862))) (node (node (lf 14295408787) (lf 85771235967004) (lf 14295408787) (lf 14295408787)) (node (lf 16644571321) (lf 8265060173910305767468) (lf 16644571321) (lf 16644571321)) (node (lf 1549291054346960920) (lf 7305766411889671651336) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 17181802716) (lf 1044953871141240858) (lf 17181802716) (lf 17181802716))) (node (node (lf 121506840682637) (lf 112159515033676) (lf 121506840682637) (lf 121506840682637)) (node (lf 55530505150469) (lf 8265060184905422045248) (lf 55530505150469) (lf 55530505150469)) (node (lf 15101321423) (lf 828750301761896460) (lf 15101321423) (lf 15101321423)) (node (lf 3211553) (lf 7969849213937586257956) (lf 3211553) (lf 3211553)))) (node (node (node (lf 319495) (lf 3277151) (lf 972881985465417790) (lf 319495)) (node (lf 15369281669) (lf 125351036895256) (lf 15369281669) (lf 15369281669)) (node (lf 51132727140365) (lf 1117018059967381604) (lf 51132727140365) (lf 51132727140365)) (node (lf 135805324288199) (lf 7010501419716539875348) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1695903) (lf 126452897726475) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 9150449837458353291292) (lf 7449485359) (lf 7449485359)) (node (lf 1745107) (lf 828750301493461000) (lf 1745107) (lf 1745107)) (node (lf 974947) (lf 7010555464011580047382) (lf 974947) (lf 974947))) (node (node (lf 13745439023113) (lf 1026915279751708683) (lf 13745439023113) (lf 13745439023113)) (node (lf 11732417495893667069982) (lf 8412724198492798189612) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12765570287955625001034) (lf 8781559980984648679432) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3318163) (lf 828759099197227040) (lf 3318163) (lf 3318163))) (node (node (lf 6375596055) (lf 1008926172358901850) (lf 6375596055) (lf 6375596055)) (node (lf 15369543813) (lf 8412724209487914467392) (lf 15369543813) (lf 15369543813)) (node (lf 12986944727638820388896) (lf 8781397853597086302220) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3309867) (lf 7969786164642314584102) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155659) (lf 3473729) (lf 7969930279830390702118) (lf 155659)) (node (lf 35736342732817) (lf 1117015860944044039) (lf 35736342732817) (lf 35736342732817)) (node (lf 13356277897) (lf 9150566957436944203852) (lf 13356277897) (lf 13356277897)) (node (lf 9445746396616225063072) (lf 7453367388276404027404) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 1663115) (lf 3359083) (lf 1044946177512521798) (lf 1663115)) (node (lf 162730942431240) (lf 1008922871206674456) (lf 162730942431240) (lf 162730942431240)) (node (lf 1695823) (lf 7453115184498247565320) (lf 1695823) (lf 1695823)) (node (lf 13355938164155175485482) (lf 7305766418486741418004) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14026940553) (lf 126452897726488) (lf 14026940553) (lf 14026940553)) (node (lf 401455) (lf 8486511165991677591580) (lf 401455) (lf 401455)) (node (lf 990910679573217428) (lf 7305658325498614562824) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7986798647) (lf 7969885235038023893014) (lf 7986798647) (lf 7986798647))) (node (node (lf 120407060603027) (lf 9329000502) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197695649) (lf 1008918473160097846) (lf 141300197695649) (lf 141300197695649)) (node (lf 6510321749) (lf 7453151215494289850380) (lf 6510321749) (lf 6510321749)) (node (lf 3293455) (lf 1044946174962384928) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335435) (lf 3195211) (lf 972878686393663536) (lf 1335435)) (node (lf 864779649745649808) (lf 136347495776267) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15638143113) (lf 8412724220483030745172) (lf 15638143113) (lf 15638143113)) (node (lf 13134604257418382426180) (lf 6272568606372032331796) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 6346382602072256233604) (lf 3252619) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 126450951569432) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 7674512142180183867400) (lf 14966972619) (lf 14966972619)) (node (lf 1957999) (lf 6051252714582900473878) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 954848891969896476) (lf 14161240211) (lf 14161240211)) (node (lf 12416491669) (lf 94565113970732) (lf 12416491669) (lf 12416491669)) (node (lf 16577716375) (lf 7674638242969750470664) (lf 16577716375) (lf 16577716375)) (node (lf 1153058410315186392) (lf 7010483408616565243930) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 85837127537679366701088780) (lf 105562176831552) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14161584323) (lf 1026943867054456886) (lf 14161584323) (lf 14161584323)) (node (lf 8265136760400524181660) (lf 6125012663782550487052) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3195163) (lf 828759099465662500) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10000343173) (lf 3178841) (lf 7969930285327948841008) (lf 10000343173)) (node (lf 1017906985415508131) (lf 954857684640038936) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 8043708269824413548682) (lf 9150612001129799385178) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1892455) (lf 6125039689778361270292) (lf 1892455) (lf 1892455))) (node (node (lf 1187979) (lf 3539325) (lf 1187979) (lf 1187979)) (node (lf 130304007577765) (lf 1008892084880850972) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101206735) (lf 7969669054559328321544) (lf 15101206735) (lf 15101206735)) (node (lf 131407076245678) (lf 828753600967917590) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14295408773) (lf 94567060127788) (lf 14295408773) (lf 14295408773)) (node (lf 12752076954) (lf 9150503889449974857772) (lf 12752076954) (lf 12752076954)) (node (lf 1777877) (lf 8781505937789120135176) (lf 1777877) (lf 1777877)) (node (lf 210014640652350) (lf 7674584212968361459744) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 990879889489084556) (lf 981901276059746388) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11953940565910645915652) (lf 9150503900445091135552) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1008928926708908190) (lf 1044923083875680268) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309861) (lf 1044949473765752868) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1368199) (lf 3408225) (lf 909834889216999492) (lf 1368199)) (node (lf 3691372583) (lf 918839882200645656) (lf 3691372583) (lf 3691372583)) (node (lf 121510062301387) (lf 101164465954828) (lf 121510062301387) (lf 121510062301387)) (node (lf 9076870068535266394310) (lf 7969741118750436147220) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1140957193) (lf 94567060045848) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 8412634117704157593628) (lf 4228243495) (lf 4228243495)) (node (lf 1794259) (lf 7969714090555602108424) (lf 1794259) (lf 1794259)) (node (lf 811059) (lf 7969786155846221561878) (lf 811059) (lf 811059))) (node (node (lf 48929945346057) (lf 1116987273641295879) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581121) (lf 8486529189186280128556) (lf 1581121) (lf 1581121)) (node (lf 122610379350171) (lf 8191327221019652587528) (lf 122610379350171) (lf 122610379350171)) (node (lf 3383707) (lf 7969786161343779700768) (lf 3383707) (lf 3383707))) (node (node (lf 12819112095) (lf 1035947770123173978) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182341) (lf 8486529200181396406336) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025179297) (lf 7453250294686092181516) (lf 123710025179297) (lf 123710025179297)) (node (lf 3457325) (lf 882806693175001126) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548883) (lf 3178821) (lf 8781623047872106397734) (lf 548883)) (node (lf 53330676293649) (lf 125351439925255) (lf 53330676293649) (lf 53330676293649)) (node (lf 15638143175) (lf 9150593979034708475980) (lf 15638143175) (lf 15638143175)) (node (lf 6778806339) (lf 7674755338759085572108) (lf 6778806339) (lf 6778806339))) (node (node (lf 81000833945388945089052676) (lf 3506539) (lf 1044957172628963398) (lf 81000833945388945089052676)) (node (lf 10994466657705893576714) (lf 1117009263874179096) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449747535) (lf 8781280757807751200776) (lf 7449747535) (lf 7449747535)) (node (lf 7315742797) (lf 7453367392674450538516) (lf 7315742797) (lf 7315742797))) (node (node (lf 7674638256168252833928) (lf 7113736203) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4362477585) (lf 1026906484061798428) (lf 4362477585) (lf 4362477585)) (node (lf 14967054547) (lf 8191102041038283653128) (lf 14967054547) (lf 14967054547)) (node (lf 2039929) (lf 7969903249436533407766) (lf 2039929) (lf 2039929))) (node (node (lf 14698111123) (lf 918839882200645643) (lf 14698111123) (lf 14698111123)) (node (lf 1153027620231119008) (lf 1117004865827602486) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6241820701) (lf 1044916486805815308) (lf 6241820701) (lf 6241820701)) (node (lf 3227925) (lf 1044953871543894048) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597603) (lf 3457357) (lf 7674701315354766327856) (lf 1597603)) (node (lf 1008911880453079184) (lf 864776894657298456) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1044953874094915720) (lf 8486529211176512684116) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 13134604257418382180388) (lf 7305586274501646270484) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 7527046286980775231620) (lf 3449251) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90673421238059478307651620) (lf 7084324429206577840156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040845519) (lf 8781316786604770230280) (lf 16040845519) (lf 16040845519)) (node (lf 7449927759) (lf 7010483406417541988374) (lf 7449927759) (lf 7449927759))) (node (node (lf 46731190509587) (lf 1008892084880637963) (lf 46731190509587) (lf 46731190509587)) (node (lf 12349374612) (lf 8043645201829859950636) (lf 12349374612) (lf 12349374612)) (node (lf 1108004269683425430) (lf 855785093397463048) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1153058409375531192) (lf 7231889373497756303386) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 85837127663781805736230924) (lf 1116998268757737483) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15235342531) (lf 1035953265466703926) (lf 15235342531) (lf 15235342531)) (node (lf 6510338127) (lf 7453178237092054122508) (lf 6510338127) (lf 6510338127)) (node (lf 3326235) (lf 7674638258362913259556) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11074117765) (lf 3359067) (lf 1044953872617635888) (lf 11074117765)) (node (lf 6778298373) (lf 1035922479140667416) (lf 6778298373) (lf 6778298373)) (node (lf 981897982089117834) (lf 8486529217773582450784) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13208400242012121219110) (lf 7231844334202947633172) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1695889) (lf 3441023) (lf 1695889) (lf 1695889)) (node (lf 1062946280693907620) (lf 1116978477548355612) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101206673) (lf 5903651732698609958920) (lf 15101206673) (lf 15101206673)) (node (lf 202317522370640) (lf 7674593214670058078230) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 30238650343447) (lf 918828887084204039) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362575901) (lf 8486457131592242069548) (lf 4362575901) (lf 4362575901)) (node (lf 2040025) (lf 7453376393276635529224) (lf 2040025) (lf 2040025)) (node (lf 17249018049) (lf 828753601639006240) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214846491) (lf 1035944469373550603) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289283) (lf 8486457142587358347328) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690018337) (lf 1044925282898968588) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375401) (lf 1071984265669754916) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1677860873) (lf 3514795) (lf 127556637884486) (lf 1677860873)) (node (lf 127005338427555) (lf 1026926274868150296) (lf 127005338427555) (lf 127005338427555)) (node (lf 112713566560397) (lf 101166210785318) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870068535266164902) (lf 6494019607249497178132) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2214731785) (lf 105562176487448) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 8043735265026314502172) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 6272631650169745866760) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 882806692101259286) (lf 2023635) (lf 2023635))) (node (node (lf 48930482233353) (lf 112159246352438) (lf 48930482233353) (lf 48930482233353)) (node (lf 1441187619047702576) (lf 9150620983040286703660) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 122610245001371) (lf 1071984263790706696) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 891813892027105312) (lf 3260681) (lf 3260681))) (node (node (lf 14966579355) (lf 119853881704459) (lf 14966579355) (lf 14966579355)) (node (lf 12027736546106338197510) (lf 9150620994035402981440) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 123709890961617) (lf 7010555458514021908492) (lf 123709890961617) (lf 123709890961617)) (node (lf 3424567) (lf 972878685722574886) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 7969786166841337839658) (lf 1204357)) (node (lf 87046201075363972785569808) (lf 1117018059967332363) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 15638077637) (lf 1035940071595622476) (lf 15638077637) (lf 15638077637)) (node (lf 15504023779) (lf 8781559983183671934988) (lf 15504023779) (lf 15504023779))) (node (node (lf 112709673787525) (lf 3408241) (lf 1044953874765119568) (lf 112709673787525)) (node (lf 96218878664867) (lf 1117012562409111576) (lf 96218878664867) (lf 96218878664867)) (node (lf 6375989319) (lf 6051198663690790535176) (lf 6375989319) (lf 6375989319)) (node (lf 892973) (lf 1044943975133790228) (lf 892973) (lf 892973))) (node (node (lf 1812127763) (lf 136347495104523) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 1116978477548781596) (lf 106114751783085) (lf 106114751783085)) (node (lf 16577716441) (lf 7453250292487068925960) (lf 16577716441) (lf 16577716441)) (node (lf 206716307144792) (lf 1044949472826228758) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 18143888236557) (lf 981890277923356683) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 1035944469373550646) (lf 4765294659) (lf 4765294659)) (node (lf 14832853197) (lf 6124994649384040972300) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 828753601907441700) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483101701) (lf 3244369) (lf 8781532981377116962864) (lf 2483101701)) (node (lf 2885984291) (lf 1008892084880637976) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 9150621005030519259220) (lf 58829979623499) (lf 58829979623499)) (node (lf 130307766132901) (lf 8191029990041315360788) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 253963) (lf 3187075) (lf 253963) (lf 253963)) (node (lf 90673421238059478307602444) (lf 8264916049926136627228) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436465229) (lf 6272568599774962565128) (lf 5436465229) (lf 5436465229)) (node (lf 7449960527) (lf 1044923084546768918) (lf 7449960527) (lf 7449960527))) (node (node (lf 10182981044251920580612) (lf 1035913685262712860) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11437512784544503578662) (lf 864785693569187884) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769429) (lf 972878683709308936) (lf 66526963769429) (lf 66526963769429)) (node (lf 1711431637323710524) (lf 7453367395972985421850) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 86322065875085) (lf 1026932874555457612) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 1117019159478976566) (lf 1613893) (lf 1613893)) (node (lf 12913153249393756454942) (lf 8781343810401557757964) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3473693) (lf 127555698196516) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221798021) (lf 3490139) (lf 882809992917844030) (lf 13221798021)) (node (lf 15369281699) (lf 112155286749208) (lf 15369281699) (lf 15369281699)) (node (lf 59928551710789) (lf 9150621011627589025888) (lf 59928551710789) (lf 59928551710789)) (node (lf 128108608643239) (lf 7969714097152671875092) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1302663) (lf 9059893259) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 8265006121918684200988) (lf 1433647) (lf 1433647)) (node (lf 5704933443) (lf 7453178234893030866952) (lf 5704933443) (lf 5704933443)) (node (lf 202317387923504) (lf 8781397859094644441110) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 10256632915856606773254) (lf 981879282806915079) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356211743) (lf 8412697176895033917484) (lf 35738356211743) (lf 35738356211743)) (node (lf 16711950553) (lf 8781541966586139164680) (lf 16711950553) (lf 16711950553)) (node (lf 3195139) (lf 8191102054232423186464) (lf 3195139) (lf 3195139))) (node (node (lf 2080595991) (lf 1117009263874179079) (lf 2080595991) (lf 2080595991)) (node (lf 15369609413) (lf 8412697187890150195264) (lf 15369609413) (lf 15369609413)) (node (lf 12986944728738600517712) (lf 7231871351402665394188) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522857) (lf 828759099599880230) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1138699) (lf 3424613) (lf 7969885257028256448574) (lf 1138699)) (node (lf 126455515504774) (lf 954875276826345496) (lf 126455515504774) (lf 126455515504774)) (node (lf 130306155323533) (lf 5534653800828964536328) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712016103) (lf 7453277320681902964756) (lf 16712016103) (lf 16712016103))) (node (node (lf 5436088337) (lf 116557292929048) (lf 5436088337) (lf 5436088337)) (node (lf 12819226795) (lf 954848890023739420) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400632900) (lf 7305649318299359805448) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958565) (lf 999900282413105174) (lf 958565) (lf 958565))) (node (node (lf 1269787) (lf 119852807667723) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 981890277923356726) (lf 106115691389105) (lf 106115691389105)) (node (lf 999920078253801626) (lf 6051198665889813790732) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244301) (lf 127555698163744) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 1117012563684425818) (lf 1318945) (lf 1318945)) (node (lf 1630403) (lf 8412670172889455689804) (lf 1630403) (lf 1630403)) (node (lf 123709622460577) (lf 855785093665898508) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277117) (lf 7674701309857208188966) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 8781541983078813581350) (lf 155653)) (node (lf 53330676293663) (lf 1035951066443415563) (lf 53330676293663) (lf 53330676293663)) (node (lf 14027382981) (lf 8412697194487219961932) (lf 14027382981) (lf 14027382981)) (node (lf 9445746397716005191840) (lf 7453340366678639755276) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 1155211) (lf 3408231) (lf 1044953873557159998) (lf 1155211)) (node (lf 3288637449) (lf 112157300195352) (lf 3288637449) (lf 3288637449)) (node (lf 8707854109071898132620) (lf 6272523563778688778248) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13355938164705535475754) (lf 855785094202769428) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 14026940557) (lf 123154362794008) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 981870487788011548) (lf 1450033) (lf 1450033)) (node (lf 121510599237781) (lf 6494001586253917896712) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147447) (lf 7453367393773962166294) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671595675) (lf 126450682740747) (lf 10671595675) (lf 10671595675)) (node (lf 141300197744801) (lf 1116998268757737526) (lf 141300197744801) (lf 141300197744801)) (node (lf 6241869909) (lf 7010429357724455305228) (lf 6241869909) (lf 6241869909)) (node (lf 3211535) (lf 1044939577892519968) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335431) (lf 3293511) (lf 1044949474168406058) (lf 1335431)) (node (lf 123705863938193) (lf 1117019160754192486) (lf 123705863938193) (lf 123705863938193)) (node (lf 15638143185) (lf 8486484175180238897236) (lf 15638143185) (lf 15638143185)) (node (lf 1035953273856082082) (lf 5903633724897170210836) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 112710479093893) (lf 3539313) (lf 1071984269562069086) (lf 112710479093893)) (node (lf 1417261) (lf 1035953265466703896) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 7010429355525432049672) (lf 14966989007) (lf 14966989007)) (node (lf 15906676909) (lf 1044953870738587668) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 864776899422322716) (lf 14161191059) (lf 14161191059)) (node (lf 105564995960976) (lf 1008900880973873196) (lf 105564995960976) (lf 105564995960976)) (node (lf 14967005335) (lf 7010555456314998652936) (lf 14967005335) (lf 14967005335)) (node (lf 141303956185273) (lf 6125039693076896153626) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 33537319477269) (lf 1026926277485690944) (lf 33537319477269) (lf 33537319477269)) (node (lf 5570617411) (lf 1035947767908483126) (lf 5570617411) (lf 5570617411)) (node (lf 14832804045) (lf 7453160222693544607756) (lf 14832804045) (lf 14832804045)) (node (lf 3424537) (lf 1044926384021225508) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 7969903263730184568880) (lf 4630683653)) (node (lf 11476983971) (lf 94561624227864) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 9150593986731289870426) (lf 120410416455883) (lf 120410416455883)) (node (lf 1044961022799544484) (lf 7010456383720266088468) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 647199) (lf 3441021) (lf 647199) (lf 647199)) (node (lf 130303739125925) (lf 918820090991263772) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396644407632502292496) (lf 7305586267904576503816) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16040902830) (lf 7674584207470803320854) (lf 16040902830) (lf 16040902830))) (node (node (lf 10537312389) (lf 1116978478555529244) (lf 10537312389) (lf 10537312389)) (node (lf 12819194011) (lf 8412634126500250615852) (lf 12819194011) (lf 12819194011)) (node (lf 1549304248956297240) (lf 7674701293364533772296) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 7986733119) (lf 1044957169676173338) (lf 7986733119) (lf 7986733119))) (node (node (lf 121506572181645) (lf 1117004866834595916) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042021381) (lf 8412634137495366893632) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101321375) (lf 7010483400919983849484) (lf 15101321375) (lf 15101321375)) (node (lf 3244321) (lf 1044939578160955428) (lf 3244321) (lf 3244321)))) (node (node (node (lf 581639) (lf 3318163) (lf 999903583229689918) (lf 581639)) (node (lf 1026915284114751620) (lf 126450682740760) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114947084) (lf 1117019159479009382) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 135805324288167) (lf 828753600833699860) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1695919) (lf 136348502523915) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 7822338307344378200092) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 7010483398720960593928) (lf 14698586323) (lf 14698586323)) (node (lf 974931) (lf 7231916392896497319958) (lf 974931) (lf 974931))) (node (node (lf 48929945346069) (lf 1035922479140667403) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953575599) (lf 8486511174787770613804) (lf 12953575599) (lf 12953575599)) (node (lf 12765570287955625000986) (lf 7969930263337716285448) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3350935) (lf 7231916398394055458848) (lf 3350935) (lf 3350935))) (node (node (lf 6375858207) (lf 1008926169741606923) (lf 6375858207) (lf 6375858207)) (node (lf 125908377247941) (lf 8486511185782886891584) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025212113) (lf 828755799320117260) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375405) (lf 1044931881713664038) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 286731) (lf 3506497) (lf 8191291208715307974694) (lf 286731)) (node (lf 53330676293661) (lf 1117015861950873696) (lf 53330676293661) (lf 53330676293661)) (node (lf 14564335815) (lf 8412724216084984234060) (lf 14564335815) (lf 14564335815)) (node (lf 1859683) (lf 7453376395475658784780) (lf 1859683) (lf 1859683))) (node (node (lf 1155085) (lf 3391851) (lf 1044949476047454278) (lf 1155085)) (node (lf 1400875) (lf 1026937269984591896) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 7674476113383164837896) (lf 5436465227) (lf 5436465227)) (node (lf 1941613) (lf 7674701299961603538964) (lf 1941613) (lf 1941613))) (node (node (lf 11879587985) (lf 126450682494987) (lf 11879587985) (lf 11879587985)) (node (lf 4362477613) (lf 1008892085552283676) (lf 4362477613) (lf 4362477613)) (node (lf 972894631594852500) (lf 7453232278088559411208) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712130791) (lf 8191246163922941165590) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698127515) (lf 136348502523958) (lf 14698127515) (lf 14698127515)) (node (lf 141300197630113) (lf 1026932871938015286) (lf 141300197630113) (lf 141300197630113)) (node (lf 6510321741) (lf 7674512144379207122956) (lf 6510321741) (lf 6510321741)) (node (lf 3326223) (lf 7969930276531855818784) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597579) (lf 3342667) (lf 999900284157935664) (lf 1597579)) (node (lf 1008894837821505680) (lf 136348770959466) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1044953874766020804) (lf 8486511196778003169364) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 13134604257418382426148) (lf 6493929535256949604372) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 7526974222789667537028) (lf 3375481) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 1117019159478976536) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 7969660047360073564168) (lf 16040714443) (lf 16040714443)) (node (lf 7449960551) (lf 6125039690877872898070) (lf 7449960551) (lf 7449960551))) (node (node (lf 945840594210685075) (lf 954848888546885643) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1507492) (lf 1116987273641377836) (lf 1507492) (lf 1507492)) (node (lf 1108007568621060294) (lf 7969786148149640167432) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1153058410315186360) (lf 7969714100451206758426) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 85837127663781805736280084) (lf 105560230330379) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15235326147) (lf 1035951066443415606) (lf 15235326147) (lf 15235326147)) (node (lf 1826911) (lf 6272586616372495335436) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 7010555471708161441828) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074084997) (lf 3227993) (lf 8191291214212866113584) (lf 11074084997)) (node (lf 1351717) (lf 981879282806915096) (lf 1351717) (lf 1351717)) (node (lf 927853687049044106) (lf 1035947768177016922) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61029808136231) (lf 6493974571253223391252) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187975) (lf 3359103) (lf 1187975) (lf 1187975)) (node (lf 130304007577741) (lf 1026906483658768412) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101206733) (lf 8191029983444245594120) (lf 15101206733) (lf 15101206733)) (node (lf 131407076245678) (lf 7010510428015306260502) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 954848892909928580) (lf 94561624227851) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1392794) (lf 8043735273822407524396) (lf 1392794) (lf 1392794)) (node (lf 16711885013) (lf 7453367386077380771848) (lf 16711885013) (lf 16711885013)) (node (lf 210014640521278) (lf 7969732118148251156512) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 990878240020267148) (lf 1008922874092453972) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13758931139) (lf 8043735284817523802176) (lf 13758931139) (lf 13758931139)) (node (lf 1843297) (lf 6125057699778824273932) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 1044953871812329508) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1630343) (lf 3440993) (lf 936856486981271620) (lf 1630343)) (node (lf 6912598055) (lf 954868679756480536) (lf 6912598055) (lf 6912598055)) (node (lf 130306155323595) (lf 936825696159399948) (lf 130306155323595) (lf 130306155323595)) (node (lf 9076870068535266394278) (lf 8191102047635353419796) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2214731789) (lf 94560952975371) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 8486421093999130017820) (lf 7449468967) (lf 7449468967)) (node (lf 1728707) (lf 8191075019440519381000) (lf 1728707) (lf 1728707)) (node (lf 679987) (lf 1044931880639922198) (lf 679987) (lf 679987))) (node (node (lf 18143619751945) (lf 1116987273641295883) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356260913) (lf 1026915280154820652) (lf 35738356260913) (lf 35738356260913)) (node (lf 121510733373595) (lf 1044953869933281288) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178761) (lf 1044931881311010848) (lf 3178761) (lf 3178761))) (node (node (lf 14966595743) (lf 1035947767908483083) (lf 14966595743) (lf 14966595743)) (node (lf 8412670172895966150788) (lf 1026926275271098432) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 141302345490641) (lf 7969759128750899150860) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506477) (lf 891813892429758502) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 1044957170481479718) (lf 77978150488493595035746308)) (node (lf 87045020344130017658339344) (lf 125351439925259) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14564253833) (lf 8486529206778466173004) (lf 14564253833) (lf 14564253833)) (node (lf 6778806307) (lf 7969903243938975268876) (lf 6778806307) (lf 6778806307))) (node (node (lf 81000834017446539126980612) (lf 3539307) (lf 1071984267951456326) (lf 81000834017446539126980612)) (node (lf 90068884478223274941366282) (lf 1008926169741606936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 5534689829625983565832) (lf 5302214727) (lf 5302214727)) (node (lf 7315742765) (lf 7674728321559367811092) (lf 7315742765) (lf 7315742765))) (node (node (lf 1204243) (lf 9329000472) (lf 1204243) (lf 1204243)) (node (lf 532529) (lf 9150611967044938924060) (lf 532529) (lf 532529)) (node (lf 14564352199) (lf 1044926382142177288) (lf 14564352199) (lf 14564352199)) (node (lf 1693419988264583256) (lf 8781559988681230073878) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 8043492070650799079562) (lf 954868683179196480) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1153027620231053472) (lf 981901273039798326) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6241755165) (lf 8781316788803793485836) (lf 6241755165) (lf 6241755165)) (node (lf 3277077) (lf 1044957170078826528) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 7969849220534656024624) (lf 7158066364012550996100)) (node (lf 1008911880453062800) (lf 918820090991050776) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1044953874766020744) (lf 1026937270387376212) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 130307766132963) (lf 7453160227091591118868) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 139275) (lf 3473785) (lf 139275) (lf 139275)) (node (lf 90673421184014633310388236) (lf 7527046286976412385308) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8781650092566125297862) (lf 5903633718300100444168) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 909391) (lf 7674566193072293806102) (lf 909391) (lf 909391))) (node (node (lf 46731190542357) (lf 1026906483658555399) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307680295) (lf 8265006130714777223212) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108007568620961942) (lf 882806691161735176) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 893021) (lf 7453250302382673575962) (lf 893021) (lf 893021))) (node (node (lf 88521223397525) (lf 954875280248963148) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161633475) (lf 125351439925302) (lf 14161633475) (lf 14161633475)) (node (lf 6510338079) (lf 7969687071156861091852) (lf 6510338079) (lf 6510338079)) (node (lf 3375389) (lf 7969786163542802956324) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 8781623053369664536624) (lf 13221601413)) (node (lf 10773348923200854310916) (lf 94565113888792) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1679437) (lf 1026943867457142880) (lf 1679437) (lf 1679437)) (node (lf 13208400238163494748198) (lf 7305631310497920057364) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1302667) (lf 3473791) (lf 1302667) (lf 1302667)) (node (lf 1062946280693907596) (lf 7527136358968959959068) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1008921229322190992) (lf 6125012661583527231496) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 202317522370608) (lf 7969741119849947774998) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 84022336846697872777953286) (lf 918828887084204043) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094009373) (lf 954857686116761644) (lf 4094009373) (lf 4094009373)) (node (lf 15101272277) (lf 7674737322161552801800) (lf 15101272277) (lf 15101272277)) (node (lf 17248821441) (lf 7305658338692754096160) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214846487) (lf 116555346771975) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311491) (lf 954868681233039424) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332689952801) (lf 6272640659568023879692) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408169) (lf 828755801064947750) (lf 3408169) (lf 3408169)))) (node (node (node (lf 9739988966106397196292) (lf 3539297) (lf 936859785516154954) (lf 9739988966106397196292)) (node (lf 95668720124038) (lf 1035933474257109016) (lf 95668720124038) (lf 95668720124038)) (node (lf 130305886871693) (lf 1071947978631921702) (lf 130305886871693) (lf 130305886871693)) (node (lf 9076870067985174806694) (lf 7453250299084138692628) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473609) (lf 105557411430411) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 8265096193911231774748) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 6493992579054663139336) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 891813891356016662) (lf 1859795) (lf 1859795))) (node (node (lf 10330573015638421454868) (lf 116557292929078) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1441187619047702560) (lf 1116987273641803820) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 120410684874907) (lf 5534689831825006821388) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326217) (lf 936849888300892192) (lf 3326217) (lf 3326217))) (node (node (lf 12819095703) (lf 1117012562409111559) (lf 12819095703) (lf 12819095703)) (node (lf 1468229558381068294) (lf 1116998268758081600) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 123709890961569) (lf 7453277316283856453644) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178813) (lf 999900283486847014) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 1044931881982099498) (lf 1335429)) (node (lf 106113677910173) (lf 1117018061242564708) (lf 106113677910173) (lf 106113677910173)) (node (lf 14027366537) (lf 9150621000632472748108) (lf 14027366537) (lf 14027366537)) (node (lf 15369789635) (lf 7969930265536739541004) (lf 15369789635) (lf 15369789635))) (node (node (lf 95118293082253) (lf 3441009) (lf 1044957173300052048) (lf 95118293082253)) (node (lf 11745468587) (lf 1026943867054456856) (lf 11745468587) (lf 11745468587)) (node (lf 7449731143) (lf 6124985639985762959368) (lf 7449731143) (lf 7449731143)) (node (lf 7315693645) (lf 7674755343157132083220) (lf 7315693645) (lf 7315693645))) (node (node (lf 5570224147) (lf 136348770959384) (lf 5570224147) (lf 5570224147)) (node (lf 106114751766673) (lf 864785690750533676) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967054487) (lf 7674611221371986198536) (lf 14967054487) (lf 14967054487)) (node (lf 141303956300009) (lf 1044953870872805398) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 33537319477275) (lf 1008911878707740736) (lf 33537319477275) (lf 33537319477275)) (node (lf 5033730115) (lf 116555346772022) (lf 5033730115) (lf 5033730115)) (node (lf 14832853149) (lf 6272568601973985820684) (lf 14832853149) (lf 14832853149)) (node (lf 3227927) (lf 7010510435711887654948) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630585349) (lf 3260753) (lf 7674737344151785357360) (lf 4630585349)) (node (lf 2886000675) (lf 1026906483658555416) (lf 2886000675) (lf 2886000675)) (node (lf 58829979607107) (lf 1117009263874359380) (lf 58829979607107) (lf 58829979607107)) (node (lf 128108474179749) (lf 1044917586854330388) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 385035) (lf 3219847) (lf 385035) (lf 385035)) (node (lf 97318390292645) (lf 8412490002516081475612) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510223437) (lf 6493929528659879837704) (lf 6510223437) (lf 6510223437)) (node (lf 7449960495) (lf 6125057705276382412822) (lf 7449960495) (lf 7449960495))) (node (node (lf 10182981046451145187332) (lf 1035913683047514123) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11437512784544503578646) (lf 9150449846254446313516) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287332377) (lf 999900281473581064) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105581) (lf 7969903251635556663322) (lf 2105581) (lf 2105581))) (node (node (lf 121506572230805) (lf 1035940073541779532) (lf 121506572230805) (lf 121506572230805)) (node (lf 55530505150531) (lf 136347495776310) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101321435) (lf 6125039685380314759180) (lf 15101321435) (lf 15101321435)) (node (lf 3490077) (lf 7231979450987862016036) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3539291) (lf 891817192172601406) (lf 1105927)) (node (lf 11611185285) (lf 116553870131224) (lf 11611185285) (lf 11611185285)) (node (lf 42336231399437) (lf 1117015860944126048) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805726957799) (lf 8191075026037589147668) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1433735) (lf 85770966892555) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 8412580074508629049372) (lf 3288719403) (lf 3288719403)) (node (lf 5704933395) (lf 6051252706886319079432) (lf 5704933395) (lf 5704933395)) (node (lf 974965) (lf 6494019608349008805910) (lf 974965) (lf 974965))) (node (node (lf 10671546515) (lf 981879282806915083) (lf 10671546515) (lf 10671546515)) (node (lf 4362592311) (lf 8486484153190006341676) (lf 4362592311) (lf 4362592311)) (node (lf 1794139) (lf 7674755336560062316552) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 1044926383752790048) (lf 3227907) (lf 3227907))) (node (node (lf 4228112411) (lf 1117009264881107028) (lf 4228112411) (lf 4228112411)) (node (lf 13758931077) (lf 8486484164185122619456) (lf 13758931077) (lf 13758931077)) (node (lf 12986944728738600517664) (lf 7453232280287582666764) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162411) (lf 7010555472807673069606) (lf 3162411) (lf 3162411)))) (node (node (node (lf 106507) (lf 3457381) (lf 7969930293024530235454) (lf 106507)) (node (lf 1035923583015338118) (lf 981896874993221656) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886822541) (lf 5682227753418909384712) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712016101) (lf 7674638249566820237332) (lf 16712016101) (lf 16712016101))) (node (node (lf 5436219409) (lf 116553869885451) (lf 5436219409) (lf 5436219409)) (node (lf 16040452267) (lf 9150539909450900865052) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400632852) (lf 7453223270889304653832) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958549) (lf 127555698081814) (lf 958549) (lf 958549))) (node (node (lf 50029859676187) (lf 123154362794038) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115691389089) (lf 1008911876090232886) (lf 106115691389089) (lf 106115691389089)) (node (lf 990912328639266970) (lf 6124985642184786214924) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260685) (lf 1071957877122252832) (lf 3260685) (lf 3260685))) (node (node (lf 35736342749213) (lf 1026943867054456839) (lf 35736342749213) (lf 35736342749213)) (node (lf 15503777987) (lf 8486457149184428113996) (lf 15503777987) (lf 15503777987)) (node (lf 141302345441441) (lf 882806691430170636) (lf 141302345441441) (lf 141302345441441)) (node (lf 3309885) (lf 7969849215037097885734) (lf 3309885) (lf 3309885)))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 1044946175365038118) (lf 286725)) (node (lf 35736342732825) (lf 123154362876000) (lf 35736342732825) (lf 35736342732825)) (node (lf 14564253893) (lf 8486484170782192386124) (lf 14564253893) (lf 14564253893)) (node (lf 9445746397716005126304) (lf 7969849200743446724620) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1269899) (lf 3424615) (lf 1071984267414585406) (lf 1269899)) (node (lf 162730942447652) (lf 1117004865827602456) (lf 162730942447652) (lf 162730942447652)) (node (lf 8707854107422429315212) (lf 6493884492663606050824) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13355938164705535279146) (lf 972878684514615316) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 10805715081) (lf 123151744958475) (lf 10805715081) (lf 10805715081)) (node (lf 3288719405) (lf 9150566931048665137180) (lf 3288719405) (lf 3288719405)) (node (lf 119311307415701) (lf 828753600028393480) (lf 119311307415701) (lf 119311307415701)) (node (lf 974951) (lf 7674728322658879438870) (lf 974951) (lf 974951))) (node (node (lf 120407194837147) (lf 9060565046) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115288670369) (lf 954875276826345526) (lf 106115288670369) (lf 106115288670369)) (node (lf 6241869901) (lf 7231790286609372577804) (lf 6241869901) (lf 6241869901)) (node (lf 3244303) (lf 1044942876427452448) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597575) (lf 3342663) (lf 1071984266072408106) (lf 1597575)) (node (lf 123708011454621) (lf 136347495776263) (lf 123708011454621) (lf 123708011454621)) (node (lf 14564335753) (lf 981901274113589332) (lf 14564335753) (lf 14564335753)) (node (lf 1876069) (lf 6051207677487115059220) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835717) (lf 3424627) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131685) (lf 125351439925272) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 7305577260705321746440) (lf 16040730831) (lf 16040730831)) (node (lf 15906480301) (lf 8781623037976501747732) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 864776894657298443) (lf 10403111059) (lf 10403111059)) (node (lf 105564995944592) (lf 1026915279751790636) (lf 105564995944592) (lf 105564995944592)) (node (lf 16577716423) (lf 7305703361494888349704) (lf 16577716423) (lf 16577716423)) (node (lf 141303956054201) (lf 6493974574551758274586) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 51129237020685) (lf 1035933476472012864) (lf 51129237020685) (lf 51129237020685)) (node (lf 13356277955) (lf 119853881704502) (lf 13356277955) (lf 13356277955)) (node (lf 14832803997) (lf 7674521151578461880332) (lf 14832803997) (lf 14832803997)) (node (lf 3490073) (lf 7010528450110397169700) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630814725) (lf 3473749) (lf 1044946176036126768) (lf 4630814725)) (node (lf 15235080355) (lf 864785690750451736) (lf 15235080355) (lf 15235080355)) (node (lf 120410282221763) (lf 8486529214475047567450) (lf 120410282221763) (lf 120410282221763)) (node (lf 1062975421309026468) (lf 7453178241490100633620) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 647215) (lf 3473789) (lf 647215) (lf 647215)) (node (lf 130303739125901) (lf 954848888547098652) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448525) (lf 7453160220494521352200) (lf 14027448525) (lf 14027448525)) (node (lf 131407076245678) (lf 7969732112650693017622) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 117108525670533) (lf 1116978477548142603) (lf 117108525670533) (lf 117108525670533)) (node (lf 1556650) (lf 8486421102795223040044) (lf 1556650) (lf 1556650)) (node (lf 12691900407449987481624) (lf 7969849198544423469064) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 7449862207) (lf 6125057710773940551712) (lf 7449862207) (lf 7449862207))) (node (node (lf 720662262378037388) (lf 1117004865827602443) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953868503918561476612) (lf 8486421113790339317824) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 14967070927) (lf 7453205258689818394636) (lf 14967070927) (lf 14967070927)) (node (lf 3277089) (lf 7969930278730879074340) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1122439) (lf 3342687) (lf 127556101013566) (lf 1122439)) (node (lf 1368103) (lf 7113981976) (lf 1368103) (lf 1368103)) (node (lf 100344827939107644646129676) (lf 720652914045222924) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 128108608413863) (lf 7453232284685629177876) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7600842271574581133446) (lf 85770966892568) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243499) (lf 8043699236229295472668) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 7305631303900850290696) (lf 14295916739) (lf 14295916739)) (node (lf 974899) (lf 7305703369191469744150) (lf 974899) (lf 974899))) (node (node (lf 18143619768329) (lf 94565113888779) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953575583) (lf 1008900881645305900) (lf 12953575583) (lf 12953575583)) (node (lf 12765570287955624935450) (lf 8191291192222633558024) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3482023) (lf 7305703374689027883040) (lf 3482023) (lf 3482023))) (node (node (lf 10805829787) (lf 1026940568519524359) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289221) (lf 1008911876761583680) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025212065) (lf 7010528436916257636364) (lf 123710025212065) (lf 123710025212065)) (node (lf 3391789) (lf 8781442903887011250214) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548875) (lf 3522881) (lf 1044949473899970598) (lf 548875)) (node (lf 53328528744465) (lf 1117015860944044043) (lf 53328528744465) (lf 53328528744465)) (node (lf 15638077639) (lf 8486511192379956658252) (lf 15638077639) (lf 15638077639)) (node (lf 6913040483) (lf 7969885229540465754124) (lf 6913040483) (lf 6913040483))) (node (node (lf 42334217805837) (lf 3441003) (lf 1044953874094030918) (lf 42334217805837)) (node (lf 58827026571307) (lf 1035944469373550616) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436465223) (lf 7969624018563054534664) (lf 5436465223) (lf 5436465223)) (node (lf 893035) (lf 7969849205141493235732) (lf 893035) (lf 893035))) (node (node (lf 14027071633) (lf 7113736199) (lf 14027071633) (lf 14027071633)) (node (lf 401453) (lf 9150593952646429409308) (lf 401453) (lf 401453)) (node (lf 990909030104334484) (lf 7674593206973476683784) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2040055) (lf 1044943975268007958) (lf 2040055) (lf 2040055))) (node (node (lf 10671579283) (lf 136347495350283) (lf 10671579283) (lf 10671579283)) (node (lf 869299194036617376) (lf 1035940071326974006) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6510321693) (lf 7969660049559096819724) (lf 6510321693) (lf 6510321693)) (node (lf 3358995) (lf 8191291205416773091360) (lf 3358995) (lf 3358995)))) (node (node (node (lf 1335443) (lf 3375437) (lf 127555698294832) (lf 1335443)) (node (lf 1008911880453079196) (lf 774704900767711256) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 972891882010476680) (lf 1008922871877861460) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 13134604253569890156580) (lf 828744804740546580) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 7527046280383705464964) (lf 3408249) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538393350181) (lf 136347495776280) (lf 33538393350181) (lf 33538393350181)) (node (lf 14966972615) (lf 8191020976244990836744) (lf 14966972615) (lf 14966972615)) (node (lf 909419) (lf 6493974572352735019030) (lf 909419) (lf 909419))) (node (node (lf 1220629) (lf 981870489734168604) (lf 1220629) (lf 1220629)) (node (lf 1507476) (lf 7527136367765052981292) (lf 1507476) (lf 1507476)) (node (lf 999917878626533526) (lf 1044931879700398088) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1153058410315055288) (lf 1044923084815204378) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85837127663781805736280076) (lf 105562445267008) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13624729795) (lf 123152416636982) (lf 13624729795) (lf 13624729795)) (node (lf 53332690034767) (lf 7010456379322219577356) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277083) (lf 7305703376888051138596) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221568645) (lf 3277145) (lf 1044949474571059248) (lf 13221568645)) (node (lf 6778298403) (lf 1008900880973791256) (lf 6778298403) (lf 6778298403)) (node (lf 981897982156300426) (lf 9150621008329054142554) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 65427854647335) (lf 828750302298767380) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1302673) (lf 3383707) (lf 1302673) (lf 1302673)) (node (lf 130303739076749) (lf 1035913683047727132) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432081) (lf 1044917586049024008) (lf 14027432081) (lf 14027432081)) (node (lf 7449976881) (lf 7231871356900223533078) (lf 7449976881) (lf 7449976881))) (node (node (lf 1237015) (lf 864785690750451719) (lf 1237015) (lf 1237015)) (node (lf 12752076954) (lf 8265096202707324796972) (lf 12752076954) (lf 12752076954)) (node (lf 1843417) (lf 7674728314962298044424) (lf 1843417) (lf 1843417)) (node (lf 210014103650366) (lf 1044925284241145888) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 990879889489035404) (lf 1026937272333533268) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14295802051) (lf 8265096213702441074752) (lf 14295802051) (lf 14295802051)) (node (lf 53332690051105) (lf 7010501415318493364236) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260711) (lf 8781623046772594769956) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122313) (lf 3473761) (lf 1071964475802632260) (lf 1122313)) (node (lf 6912663591) (lf 981890277923356696) (lf 6912663591) (lf 6912663591)) (node (lf 114912724082829) (lf 1071941381562155034) (lf 114912724082829) (lf 114912724082829)) (node (lf 8781695141208057757862) (lf 1044926382947483668) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3288473613) (lf 9060139032) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 918820093004709916) (lf 7449600047) (lf 7449600047)) (node (lf 1728659) (lf 1044923083607244808) (lf 1728659) (lf 1728659)) (node (lf 13651122103079349665842) (lf 8781442895090918227990) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 48930482233365) (lf 1116987274916986924) (lf 48930482233365) (lf 48930482233365)) (node (lf 35738356260897) (lf 9150611975841031946284) (lf 35738356260897) (lf 35738356260897)) (node (lf 122610245066955) (lf 8781623031379431981064) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 855785095008075808) (lf 3211529) (lf 3211529))) (node (node (lf 10671579287) (lf 119853881704455) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 9150611986836148224064) (lf 1630279) (lf 1630279)) (node (lf 123710025113761) (lf 8191120057635816423436) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522861) (lf 909828290939273254) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 1071984265803972646) (lf 1106053)) (node (lf 87046200935750735069642768) (lf 125353654567012) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15637995657) (lf 1026932872340865100) (lf 15637995657) (lf 15637995657)) (node (lf 7181492323) (lf 8191264172823892541452) (lf 7181492323) (lf 7181492323))) (node (node (lf 81000834017453136398098442) (lf 3285391) (lf 8781623067663315697738) (lf 81000834017453136398098442)) (node (lf 10994736874783114616842) (lf 1026940568519524376) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 6375989323) (lf 5682263782215928414216) (lf 6375989323) (lf 6375989323)) (node (lf 893029) (lf 7969876226739257507860) (lf 893029) (lf 893029))) (node (node (lf 1543675923) (lf 136347495104519) (lf 1543675923) (lf 1543675923)) (node (lf 401425) (lf 1035913683316555804) (lf 401425) (lf 401425)) (node (lf 14564352151) (lf 8781397851398063046664) (lf 14564352151) (lf 14564352151)) (node (lf 206716307161204) (lf 7969930271034297679894) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1286173) (lf 954868679756480523) (lf 1286173) (lf 1286173)) (node (lf 1153027619828400288) (lf 1008922871206674486) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15101305051) (lf 5682272791614206427148) (lf 15101305051) (lf 15101305051)) (node (lf 3326229) (lf 1071984265401319456) (lf 3326229) (lf 3326229)))) (node (node (node (lf 872488965) (lf 3178833) (lf 1044939578966261808) (lf 872488965)) (node (lf 1335331) (lf 954848888546885656) (lf 1335331) (lf 1335331)) (node (lf 1044953874766004360) (lf 9150611997831264501844) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 125909316706469) (lf 7674521155976508391444) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 253969) (lf 3506553) (lf 253969) (lf 253969)) (node (lf 90673421238059478307651596) (lf 7822194192156302082076) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1712209) (lf 6051207670890045292552) (lf 1712209) (lf 1712209)) (node (lf 909359) (lf 7969714098252183502870) (lf 909359) (lf 909359))) (node (node (lf 10182728842672787832836) (lf 1026906486007955484) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 34638307581975) (lf 8412580083304722071596) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568218308758) (lf 891813890416492552) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 892989) (lf 7969759136447480545306) (lf 892989) (lf 892989))) (node (node (lf 88521223397517) (lf 981896874993221643) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235375299) (lf 1117018059967332406) (lf 15235375299) (lf 15235375299)) (node (lf 6376087631) (lf 8191048000041778364428) (lf 6376087631) (lf 6376087631)) (node (lf 3391773) (lf 1044931881579446308) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074183301) (lf 3440987) (lf 1044957171152568368) (lf 11074183301)) (node (lf 11611185315) (lf 1116987273641295896) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921925) (lf 9150612004428334268512) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407277777123) (lf 7453205263087864905748) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1433739) (lf 3506559) (lf 1433739) (lf 1433739)) (node (lf 1062944631225090188) (lf 7822284264148849655836) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 6272586614173472079880) (lf 1728595) (lf 1728595)) (node (lf 1657385143260282928) (lf 8191102048734865047574) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 10256524826167014998022) (lf 954857684640038919) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1423172670715166748) (lf 9150539918246993887276) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 136904298930389) (lf 7969885227341442498568) (lf 136904298930389) (lf 136904298930389)) (node (lf 141303889002688) (lf 7674593220167616217120) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 4228128799) (lf 116555346771979) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 9150539929242110165056) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332555735073) (lf 828753600296828940) (lf 53332555735073) (lf 53332555735073)) (node (lf 3424553) (lf 7305676356389798494246) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9731907717) (lf 3375461) (lf 130857454469230) (lf 9731907717)) (node (lf 1035923583015338118) (lf 105560230330392) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724033677) (lf 855780694075883568) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835916005) (lf 7969759133148945661972) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5435957257) (lf 112159246352408) (lf 5435957257) (lf 5435957257)) (node (lf 16040468655) (lf 8412670146501176623132) (lf 16040468655) (lf 16040468655)) (node (lf 51133264076869) (lf 828752500516749320) (lf 51133264076869) (lf 51133264076869)) (node (lf 16510632146) (lf 936849887629803542) (lf 16510632146) (lf 16510632146))) (node (node (lf 10330573015638421454856) (lf 116553870131211) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1441187619047604256) (lf 918839882200645686) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 999920078253867210) (lf 5682263784414951669772) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178765) (lf 972878685319921696) (lf 3178765) (lf 3178765))) (node (node (lf 14966579351) (lf 1117012563415990362) (lf 14966579351) (lf 14966579351)) (node (lf 1468229558850871302) (lf 8043735291414593568844) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 123709890896033) (lf 7674638245168773726220) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195197) (lf 127555698212902) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 7453367404769078444074) (lf 1597573)) (node (lf 123705863954589) (lf 126450951569419) (lf 123705863954589) (lf 123705863954589)) (node (lf 15638143173) (lf 1117004865827848268) (lf 15638143173) (lf 15638143173)) (node (lf 15369789603) (lf 1044949472155140108) (lf 15369789603) (lf 15369789603))) (node (node (lf 112710479126669) (lf 3457393) (lf 1071984268622544976) (lf 112710479126669)) (node (lf 11611234467) (lf 1035951066443415576) (lf 11611234467) (lf 11611234467)) (node (lf 7449862223) (lf 6272559592575707807752) (lf 7449862223) (lf 7449862223)) (node (lf 7315693613) (lf 7969903248337021779988) (lf 7315693613) (lf 7315693613))) (node (node (lf 82814444134824463330082835) (lf 774704900767711243) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 864788446912544912) (lf 918828887084285996) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14564253847) (lf 7969759126551875895304) (lf 14564253847) (lf 14564253847)) (node (lf 136905775456441) (lf 8781623039076013375510) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15944730714125) (lf 1008911876090232843) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570601027) (lf 1117009263874179126) (lf 5570601027) (lf 5570601027)) (node (lf 15101305045) (lf 6493929530858903093260) (lf 15101305045) (lf 15101305045)) (node (lf 3277079) (lf 7305658340891777351716) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3342673) (lf 7969885249331675054128) (lf 1409392645)) (node (lf 11208532131) (lf 1035913683047514136) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 8412724223781565628506) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130307497435301) (lf 8781325800401094754324) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 647179) (lf 3375485) (lf 647179) (lf 647179)) (node (lf 97318390292621) (lf 8486276978811053899804) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395921) (lf 828744803935240200) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449927759) (lf 6272631657866327261206) (lf 7449927759) (lf 7449927759))) (node (node (lf 10537312403) (lf 85769020735495) (lf 10537312403) (lf 10537312403)) (node (lf 11437512784544503480342) (lf 7822338316140471222316) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526426865689) (lf 127555697967112) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105565) (lf 8781559990880253329434) (lf 2105565) (lf 2105565))) (node (node (lf 88521223348365) (lf 1035940071326973963) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042021443) (lf 7822338327135587500096) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025195727) (lf 6272613637970259607564) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522845) (lf 7305766427282834440228) (lf 3522845) (lf 3522845)))) (node (node (node (lf 73735) (lf 3162463) (lf 909831590682116158) (lf 73735)) (node (lf 15369347237) (lf 119852807667736) (lf 15369347237) (lf 15369347237)) (node (lf 59928820162629) (lf 1035953265735155812) (lf 59928820162629) (lf 59928820162629)) (node (lf 131407277777095) (lf 1044923084412551188) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695879) (lf 9060139019) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 8486367050803601473564) (lf 3288719399) (lf 3288719399)) (node (lf 6107586627) (lf 6125039683181291503624) (lf 6107586627) (lf 6107586627)) (node (lf 958563) (lf 7969759134248457289750) (lf 958563) (lf 958563))) (node (node (lf 86871553228934) (lf 1008900880973791243) (lf 86871553228934) (lf 86871553228934)) (node (lf 4228309039) (lf 981879283881033772) (lf 4228309039) (lf 4228309039)) (node (lf 52233044189259) (lf 7969903241739952013320) (lf 52233044189259) (lf 52233044189259)) (node (lf 3252619) (lf 8781397864592202580000) (lf 3252619) (lf 3252619))) (node (node (lf 6375596059) (lf 1117009263874179083) (lf 6375596059) (lf 6375596059)) (node (lf 15369674949) (lf 981890278997311552) (lf 15369674949) (lf 15369674949)) (node (lf 12986944728738600452128) (lf 7969741114352389636108) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3195179) (lf 7305703377987562766374) (lf 3195179) (lf 3195179)))) (node (node (node (lf 221195) (lf 3506533) (lf 8191291221909447508030) (lf 221195)) (node (lf 3288653861) (lf 1008918473160097816) (lf 3288653861) (lf 3288653861)) (node (lf 8707854109071898132676) (lf 5903588682303826657288) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136355080093924) (lf 7969786154746709934100) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 9731940489) (lf 119855827861528) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 8265123215508996046876) (lf 12819226791) (lf 12819226791)) (node (lf 102762974708232082422267924) (lf 7674584199774221926408) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023543) (lf 7674701301061115166742) (lf 2023543) (lf 2023543))) (node (node (lf 10404098780955983101962) (lf 123151745204235) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 141300197744825) (lf 1026926274868150326) (lf 141300197744825) (lf 141300197744825)) (node (lf 999919527894007962) (lf 6272559594774731063308) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293453) (lf 7674701306558673305632) (lf 3293453) (lf 3293453))) (node (node (lf 53328528793629) (lf 1026943869403299936) (lf 53328528793629) (lf 53328528793629)) (node (lf 1695943) (lf 954875278302806092) (lf 1695943) (lf 1695943)) (node (lf 141302345375905) (lf 909828289194442764) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244351) (lf 1044939578295173158) (lf 3244351) (lf 3244351)))))))
set_option maxRecDepth 524288 in
private def p40591 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48ce0258330a46307a4073522f880614ca3c4c2fd0d9903263c480c880f301240338078a45b0134877522b809a44328fec01523fa0242914c1110946039a913c111244b129407351fda3fa1dea8aac15f00364552911c2f706491e5644b8794a44302043af521f903a1db290ec05f01061d94900521b8b5a14da90cd1d1043142de37c90b6a42f310c35c8c40a42b04444105213903e20ae45e882a9043022417880e6889f022c2274787821a08b23c1c0c90f061e1c45d88ab0eda208403a800907e1114e0458452a42301ac17980e6a41f468410c520783ba01fc903520d81a6482e0728322911b2234461920991a21d22903c11b066e1d7a902c0d30649480e01b8094a403123402f918687e7017c1f951ff85fa1b223c6c78d019147f6455875c82af017c0b38156a3f7033c0708322a3f31dc441d51f78f0603228fac1490a1d47ce07180e10d9147c607180e123df198436651ed819e038419251eb854a0c7a8f4c79d0f5945de00a80c922ee1d6a3f1c8650fc5205e4558816a3cf04848d148279006209a3c2c785019145e6064917902fd479601c805f01e6066403a8791026d478e8e28378a3c3017c075809100ea477e3b8877aa2b701ac8ad51dd988e10ec60a429381020a4a8edd1b923b30a1c3ec88b4a3af04341c391c8a3731be48dc51d586a2474e1868378a3a31e743e251cf80ce012c8aa51b180ce46c28e6c10d0649472e41f88030f011dfe3f188650efd47261798324a38f040c164831ea333021408182c9233147164588808a3870934198427585e609d28e0c717237f1cec45788c311811f6645087d8a2c303248b08074a37b033c06d9182a377100c29b47198df2136429f85850e311da63b48848a2b70bcc8ad51b98e021c5a8dbc8d110ab230c42a51b5862a0dca458c8b311611e2e3c580c8a36704bc19748439186210a8d8c109230546be2a4850aa35b089c1ca515f8202457a8d5c02f0036099419851a9894e1b223c8c791117a1dba8d3c4b30d91464e07f9192a34b0c0c36451a380d207d40af47cf80c61e243e780c90d7e09c23eec8bb0fb91f3645587cca3431f143b8c8ab0ee1467e030815680f303fc03c475f80c21d7a3bcc8bd0ef14676466874ca19f1be48a288cd8e76433c466519ba16621da8ccc05301551f7e45e87dea32f089c1cb51958192024c3c188bb0eed464e042804901551d9641380c90eca1e328c8c7870191463e1cd918d81920fcc3c3918b915620828c4c1bf0455461e1d183f8a30b06d41975183809601e28c0c08b0942039a8bfd17f01911e76455879ca2ff1e2488081548ebf03243c3875f0f3a056a8afc085037e457a3ccc8bb0f3145c60309170a2c345843b6517d85fe45ee03582748f5f225c3d747ab917a1eaa40ec8bb103945e63d59177917a1e128bac7c1042d45ce067831ea2e3046c8b7c0c90f0e1d7c3ce8156a2db04840af479f8f3e225c3e7516b8f3222ec3b65169842a04dc8b3c7c321fb22f43c847d1811643f23b1c7630fa145964689163918622328b0c8bb0f05457e02880aaa2bb01ac17f915b847e09d28acc8d5113f1b543b3c767113d455e380874b216a1c528aac10700f1454e25b847ea16f1c0485b515187b2453e2d28508848f091c37b51238b52448a8a6c559229719ec395471989fa212438c87698ed222da8a4c58f041217728a3c7030e291dae456876b119a4516380874ca28720341ba51418422294289fc243006944f63b588cd226d44ee120805304c944e6271854d226544de384874ca26b138c2d391338292142a3f8c8cf0fe144c60fc8368a25f176c896c843118621aa895c59b0e85229e45386ee908b22cc422485390a6233c3da47a78ed21e9a894c841224f233c4295125844e182a04fc5a9013e08940e551238446027c0e5512185f20a8a88fc5a50d460f9423f511d878e005440988bb0eb1446e3a486d3119a233c44c51198e2a176c88bc8b1116621b288ac6410e821422889c70906ba0cea888c2410699443e1a4834d0112090417d82a2a21b019c0848078a2171cfc2cf822f045a07ac1c84535875e14d2884c08b09520ebc2295107819e034c2e5510581a6038c116400180120014000848f07e2055c881c8232203225c3cf46638cb2198c37b40d981b2037c01a50ff8e7621ec45988c48487090c37b50fd8956114a87dc70f0e5543e625980e6a1ef168424250f58de21bd429850f38ea61cca878c5b10bbd43be08390ed80ce01e242fc8bb10bd43ae090814c846b1684244422f846a033c11750e98d4e1d0a873c0e10461439608683870649438e262881d117620da870c2f70d9514d604584a9089514be29a86f30a5d17de2ff85f70e8517b62f685e50e85437e0f6822b045a1d542f38742a1bb101429750db894a172a86cc73b06e623044618806a1af098c12d8034a1ab1c142a087189b4336840b48e06a1a716a43a150d18b0e10ec34985630e76214c867c8cf117d4336349843b0d0d432e37c87170c5a43264578879918621e2863c5870d42431615990c38e761fac45088c6a1831a9c85fc5a10e8542f62c3843b0ad142ee2c18564a173132c26980e6a16f1c5c3a590b5915a42ce46788cca16304ac0ca50af8df21c1438c50ad89ce13a401a50ab8d360c4436d427d848a0be413e50a986221a6c15950a784de0a1a38ac6f90e29) (q (ReplayFast.packedGroup 6 0x4ba62c292e8a38b47141ba530d844a087c073530b8a721c52984c14906614c1e18882b6a60b0d444d4530380fe020c2c085970b3e27b497489d2a37f46fc38a530184820a8a97fc6a3143e4bf450852f5810601f497a52fd8106020497752fb8d1a020c03e80810e7216344df86a70d46259450f8a110c221a2444a87ef25f3094415c52f79162223a97ac4bd08c94bce03f807d06a608340d752f191621c52977c6110d114bb63aa8742a5d71a2450f52e989b215a2973c8330f754b96042810101cd4b8e2d4912301ce02140e552e18b3615f2377c65311061bba96fc05501594b762278453075208d296dc779103d37de07b80eb01ea37da912c1ed021e489245ec061117a440c0ad48a9807e018407692db11521e643bb52db8346024296cc2e106e20d8a96bc5a3039d4b5601e83f925a7487c03a52d19c36193470652cf8b2e16840ca801b01594b3602480aca5970bdc964c4a70d8d4b1e2e384eb0aed4b1635384868ae315c4858460981a6034436446038c121cfc30152c381221f0c10b52c183de057a95fc1e1066e055295ec4eb0b2e16f42bb4d638fc2462c1fb864b0c9a358a8c3c2e5047a461a95dc0f10086118404a40078ef21f7c00352b983d20e0411952b783d608ca95ac11106453c4e31286f69d3f0e1c8af82c9065938d671a816302e23c4a71ace3502d63a7a959c08503990ec61d983b10ded45e604082e722f14ac617a837b25514abe1c68742a55b138c284525f859a497a955c3890e854aa60888324a54f04341c08324a54b124441452a38bde08ca950c03708c24a7e03a929da3be024a94dc1f702bd4a668d1801b21d94a5e17b831ea46301a4918529581c208aa949c38125230bd48e6528f85d24642946c37b25170bd4192528986ce039a943c2f503f2489a87cc1f921f14a162a584e322a14a0e2ec84c4a5030e6c1f8527f842e024c3e1c7790f8549f62599202a1f30c0c87c527ba3f2131293cc58721b149de2308092a4eb042c87652738556461a938c5d9042d49be3cc919ea4db0b3c3a1526b820a071423c80aca4d3090c13251d18ba6085c8e8919ea2eb20a48ba526789f204e26b1cd6324070c0c3654d618916124424784931ac2354c6b181f900da480a8f4d19f23d20602925c2ab249648b46455265809a43b2931c39b07f149862fb8232a4bf11ec057525d901e1cea929c1eb045548e634b8872a45320dc262521da1fe18c2903c6a321a5480e18180e6a3ef449c2b140078122001c14a51e58f32055a8f0c10508ee02ba8c3c0910efe0a528c1c10f0459442e39d880f06e90eb61d683ab0ded42a602982cf08fa02ba467c1df1051232e02590ec919322fc43885da918f01440df92528f9f0bb43e748c5892a4872461c0f7098923061759206917b125c8c348bb82324792459c07d23c122ae2d3910a9153075491c48a780da48a20abc1d502ad0fce24783f2914301f4901407580be01d2317c6fb0c5d18c637d8630812b01f404a429581020a520c0c07f0301060e03f818287eb01941fa409180fa0242220c08308810fc603283f087f301941fc43f780ca0fda138c06304e1056e030815a82b301840ac415580c2055221fc083087d024e03e8092812f01f404b44ff8dfa13fa281c6fd0a05140637e850089fb1bf427e429981020a6238bc6f90e2d1c6e37c871a89f71bf427d429781020a5a44bc351215118ce37d86328c571bec315462d8df618b2448c0692305222e45988a6910f22cc44347f391661fca3ebc8b30fad1e9645987a490f722cc43d4873918622a2418c8c310611f9e46187e68f6f230c3db475d91561d72426c8ab10991e4e4558792905322ec8fb475991761d62408c8bb1051203e408880e8fdf20443f747db90221f6a3dfc8110f7d21c6439887090b721cc42d484990e6212241ac87310691ef643987bc91132284448488391422222419c8a1106521f6450887c823f233c08f4867919e222a432c8cf1105200e401886690a3200c428483f900620fa40dc80310351fde43287f68f9721943e547f9912e1fe2431c89710c5213e44b884e8f8f225c3e3478f917a1e3a3adc8bd0eb5205645e88148e77232c39d48bf91921cea454c8c10e751ff645f873a8ff7231c39d47f5918a1cea377c8a90ddd0d5e3fa83568ff31fec1ab47f78ffa0d5a3c7c7f706ad1d863fc8356823f1e3c08f40158ec200523aec75d00291d6e3ad80148eb31d6400a417f83a605fa13ac06b04e94536386914ca273169c89c512181124482225c08b089502ce04280b2815f0214057444d81161132228c08b08a109e6035827884ef01ac13b427b80d609ea151c0890545057e034815e815b021405640ab810a02aa058c085016142c604390b0832b021c0ca427d80d609f292dc6a30e8549660b98216a4af07a48b6c06922d905fe03f8119033205fa3f5c8a10fd549561c587430d460992929c101010a02b4055822d249208aa928c755217d493e03481e902bd493635382d2a1f7154c87d4e579cae066c0cc8d8a9caf371c0cf8e56a4970aac1538dd0a2ab01a40f49154a4931d5486052478d4e11fa922c5f50bfa1d0a3ffc79d0ffd490e2e5924189d615f2400c865100148fe39f8390905b200c416523d8eee1ea645d87a8a47701f407782b10082024291cc11702c2055291bc03107d948d604381f3244d) (ReplayFast.packedGroup 6 0x3cfe17d836892cb238c511807d01021a3479f8a110d4a4d3c4b288950fde0c3c15b82b506a209349af4f3f8d1a16744718a2300fe020c04092ff0d4e287c4df93490d5e224c41a935325f6164450289d30aae1394284818d079e3cfc2bc85bf08994d4e4718a23010601f497a8467140a0eec1e089d30ab64c2e2728508a5ff238c511896525fe0d444d48341031a443c19652ff92ca1bec346930526a64bfc4df93670fde4c2c39d536792ca1a344718a2300fa020415c82b7049a0c449afc9a906820cb29a9c6fb0e7a1a344718a2300fa020444a88890fde1fec15b936b25f60c144d48a05044e0d041cb530b8b224d4a982c8e314464c149858a050b16274c2a69374a6174c1439a859d11c6288c3a893390e86274c2c889bf0ab6133435392ff0c16259444a82270fde4dac4d453058b3a4c2c3a1930526694c2e346930b26ce28149af92f5142226fc37d937ca6cf4c2c34688e31446020c03e8081143e4d24444933913a61bf49be87fb137e4d9c233896507821a9450853398aae4dd2985c08301024c2a982c59d11c6288c04180810ea228149828965015226fc34c9338a6174dbc417530591c6288c3a989a90ea2281403e80810d364d9c18882b70fca1fbc893873b0df61bf4508930b13a531be2ce88e3144601fc04180810376287c34793490d5e224c444883525ea26fc05489651e7e111423a86c30e8631bc3a993050ff53cfe79a8f3f05fa1b129c8c4b30d954ab695689d2a71f0d04397c70f0e5d4e363528742a6df219c9b7538b8c564e2643d888ea70f22249b75385810602049b753838ff61d9c36d5381820a02ba9bfc849117d4df634686a725fe259444493670ff54dee3a88742a6f304d448653778b62160c2ee53758b32139428548e391c622bc8dc48e391c628448b18a1f25fb1a4497e5373831a0d329b8c84310f218ac37484faa35f138c8d748e38106020447188af22c64dbe50f93498d1e4d229b6c4e50a1d4dae39a873900fa0204983534f81060204346934ea6d3097c198536786a20d544d4893d031a0cbc0e4936586fa0d229b1c07f00fa4d140d75335831a0732985c07f01064c2c99a933f13da16641ef850ea61716042c1858d13da26fc27283e50a1d1a1e34a87fd10ce1a1a471c7012616238a9afc08301021a3435189bf2673287c97a934b2691238e99c8a0511c61c0438a853b13a64d561ef850d89c6143299cc8e326aa4d7c99c936187be14429afc70126154d763aa8600a6ab167c99cc9d326be1c6a19ec35d06794cc63fd88890d114bae271850aa19f219c3f248e3a19e4bac4f6933913a616442c989bf127a4d549ae84d70dea13cc278933114221a8c4719357915e1c6a471c12f11c601ec42184ff077606343238057222200d2998d0cf0e6a4d5c457916326614d76867933913a6164c49e92eb13da16049ab88ad2166063499685790b5a45129abc71b26ab4ce49af89d2a6731c040a48717219e24f42ca89bf0b021cd4457916325fe4ce43a1534387ca191a99cd0cf0e7201f4097807f0f6e06a42c78a050eaa26a4103890ca6634bf450f52eba19e16242c29354a19f04bc03f807d219e1cdc97581b126ad4bae9ac87b8a19f433c4f692eb140a04bc9a1935d267224f41a989a90eaa1d0c2cf9330a6bf14fc486535da19e27b409786f900fe020c03e87fd117e449c3de92e903624d529a1d0cf13da4bac9a18a04a6b71fd49acc8b123714d5e99c893ca6871d0439e870100fe020c0408a1f0d5e4d24447889322c622c442d889b26ae159a99cd0cf13da04bc0a4933193a6243429f9338a19f4d64275934325d628142cb812f0e02433c3a1875513520d4c49e818d029215e44e9890d0b5a14fc99850cf8df222fc3de859700fe01f40d8893d265a063486785ad0af14d6639e934325d628142cb87010106020450f86af2692223c44491631162235444d874926af16b43698715096e14e43005355927a4d4e0a489d2a6a34cec27e534f943e4d263578686a6871a3c50f532d86b24c9e0c68348a64b1d541138392a5d74d0c4e9853b025e4c7c09793272686274c29d9349267227b404180810bb616b499688af0f6e210c8b184fd0dd24bac03f807d26494cb69a1932d13a54d363de88bea697219c4175349a67213ac4f6534790d6176a9a1d343029224f49a2c20912194d0e9938701121a15042f1933da22e1c52993d3270a82243288ac3df22294c9e99389d30e021c5445788b710e24d1499e9342a68b4c9c4e987b7025e01fc03e85d503564d0e0a4893ca683187c01a533f8b62159a99ac07f0106135c272856913d94c9e0978083010214ec993886b1086458c27e86e9143e1abc3455327825e14ec99c89ed264e175499a893d267b4524486533b909222dc38a533980fe020c97484d910ae4cde42284fca5d71cdc97553358baa14ec999c701031a4cc638a8701115a42cc3a6932f86b20d22993c53b264e1772992c1b126494cb629d871aa6570f6c24453278b6227b429d8701264e4ca64578714a4b7166c92d532789d616b4097807f00fa1edc0d59325927a4c8e2ce9321831a15e298fc86b10da210c45884fd0dca1c5298ec2110bc54c6e25e93198d32119298bc61f0c3a00d2979c58f25e54c5643387fca62712dc2ed53118a7613f427d812f0776073c24481fb096e178a987c4e50aed))) (q (ReplayFast.packedGroup 6 0x22c043859d0af53c1e7838da708ae368a783c45908ba3c1a9ddc02b22f54ee69c385dca76f154439753b5899a182a9d9d0b30e954ec642484faa75f16a424253ad88c2140a9d5c70123813cae04280890d4a3caa9d4c5550a114e9e3a082d4a74b021404385a7029207329cec085010e4e72917c7050e2d46be388922ea033167c8d74de7a0320ac46f353a38e761efc0d84df3855a0a9c6f953a18b2a47027d6cdcf05563eb29cfc70523831be48e0539d8b46089c0e5539b8fea22c438d537f8876158a9bec53d26df136427e52fb8116021c2cc92faa66f10ec34452fb89ca15f232bc6570ded4b4e3fd87670da5227e44f87faa4e71fec43e862aa49718443164f2b84be0b5a753d3150d093946466874a9c8b1fec3b386d692d31a3c34d89689b8b39147538e51033e3712722ce451e5547f61658322a3bf16c42b251878116021c9205133806e01d48ef88a08ed31da427e5045805203540af501b81ae032c1914fd98ece1fea7ebd3370fe93c7e9bf84fa9dbf1be48df4e459c8a068c6d74ea78332066c6c24dc9833e3722741c055015d39ee34a86b910e623446b04e7784921bda739c6f704920d32738c85510d61772733c08105ba1e2a71fc23f04ed0eae1d584e30cf20fb271ac11109a938ae32683f69bab166c2ab4da98106125c4144d6382060afc0574d618e0e1d2a6afc10d03d6039a6adc3870641354e0868d2183da039a68fc2f10645347634b8a049a1b432438b4cc786a20dd265dc4ed0a4e0ecc37b46e780d21b9a654c4eb2641329e2d1854909c644ca64fc6110c61323e22c84571b0d001e003834298f70d4418890d891671b543bfc76711691966422888e800f4bec38781eb046608ac2a887130b9a0d34043817b036a06dc0c68189249e0da407282ff05ea0c0c32c85330a5e135c37a84ed09c617bc33a845326d6001c3bf8d27197a34646828d31194234b4694864d02ca1a04555477f8a5e16b41ac8df70efe347c459803918f6415480d8681208931ee2a2927300e922ce73d8e830d0239ca3bfc77f1c5a4dbc73f400783d608cc2f785ad06d20c0c17a82ff05b60394115819706b2001c63d8c8f1bee327c1418fd91cce22cc6ee4c9f993e1a041418e711bc622ce01c82ab1165327e1418dd51fae00dc1d1849519274b4c1f84c8f991e329c6498d210da23472649c06101061a046498d5b1a2e32cc077803f05560e8c11e811723f9323e68d8d5d1ac2492c6a98d0d1ac64df263dcc7b191e32a46af8165198d323e63d8ca7191e327c3408cb2991f05946474ca799761a046684c7b9c6a31ec0b181711e3e1a0476f4c7b98f605ac71586811c7d31ee73b86811d4d001e68f80071b5200dc01c82979b1e05ac6ba4007800e323c0b28c7b197600fc14b4007a30e329c63c8c9f196632ac64e8009091e03bc155864d07f2001c40f4da99b524e6c0b5939c9b53058c0b88da89a3f2a645339137152216148db85648cb31c3c11985510ea208ac2d187430e56347c30085230dee196431a83b30662090c3124da99b520a5c76f539d9aea0a5c715539b9b1e0a5c73b53998a8a49ce42887748eff058c0b88eea852f03bc15580910efe0a5a8c3cc79193e3274077823d24e5347e11987510e1e1544207872a991f323c6888d6f1a3e357c077803f05561a048c35397850635f2373c06d0a5d0cfe08781011b190ce619c86e7067d4e5601b845901254e4e17a8368a70f21c445f5267808a499a9c2c08905f6039a09cc4f9027201d23c8c117023635da09cc791027145be030916ea6fb08f4149537980b600d29b7c16902d63934650936ba45a0cc2719ce391c76146471953678d0a4d8e1ac9361851a0d1a9afc85b11ae216444486af0d064d4e3718748a68b0b34193c103015d0c8619380d106414c0e1c981c10e851aee2db86bb0e914ab62d480a9039d287e50f83969b731ac436a4a23a1661d2250fd2870c1528460fd85dc940b183c31649ed8ca6274e4328876937f17744d4c87111ad26160b68d46927b1d4c3a1490d8b3e4bb2471c59f0a111c8e38087188aaf13ac2bc41ab80fa01fc4718a230e4624f44869385112a22243df88d50aae0d4c4d4875306820cbc09781ab03f60e4c1ac89850e12287c4b2c6af0e95155e9c288930aae4e144498a11137e22543df807f00fa1c8c49e890d036204bc42d8835111227b4502930312ca1fec37e89d294234e1444988e314461d444f68a04937f24343de807d0e4624f403f81af03f6216c2ab89ed140a4c0c30584cd0d3226fa2abc90d0f7a01f4391893d00fe06bc0d88557268a28124f6c7bd13d9155e391893d11c6288c2ab937913a527b6486872326c624f2486c723127a238c51185930b2a163c2c489d3137e28144f6855725fd1c8e9a98a111b7228142d1890d0e4627b403f808301021a5c50f93490c22223c449887b10b618ac97483bb25594d4e6dc8a0511c6288c9a7c751260b19f487d4db98e4627b403f80830102160c99f938710b131be28486f50c812596041807d0a224d841dd83d9142226fc34e8466921b238c2a98a228e47238c511807f00fa167498289650e861d44502890d0e4606349a789d30b1631bc6dc534f91c6288c2a6890d831a243297fc4e522a124364718a230b3a25943a18751140a4c1403f807d0292274c486858b0a7a31bc6da52fb83d6) (q (ReplayFast.packedGroup 6 0xadaa8ec54b0a11546e2aa84e511c554663f382b6aa2f458c44d86d4aa2b094434f8a04aa270bcc13d47838f06000c0078c92aa2308fc13c550f801e0fc2a86c6970c55542e97b8714aa131b6c3bf871aaa0f1db403a5505a2d601d2003c37d000d540e1cd83f4aa0312b43c454ff896653f60fc85caa80b08f4a024f2d8b0a3cb2a7dc3c1193d53e634786990d2e305aa5cc69b16a93cb62c9859115cd3726a5c8dc91e5953de2cf850aa9eb1a5c68e862d0c22306aa79c109064953c61a682bd221d53be61d83c1183953b69e686d4a59b03fc96654eb809643aaa74cab5157a0f0455b54e7857a18f4a72c24104c9538e2728578a9c31bdc1d694df8c4600d2511c701144510fe1ce8457087d44862e1930c9f5f09148904f9f9f3e0a0c7d7518983d204048c454dd8cc209eaa30c4ab28c1468e09391a2a9b71c4433546c583ea0da2361c6c301ca1b12a6cc6b10e96234c3f9888706761bac32949ed8c1e347435889eca9af118402180f1091e0e6c940881f2316205441d83c70a7a1312a6ac07f0236076c8bb476580fe01940ef87652501534e1cd848f25761dec8c583f0a9a308b4976822aa99f1a7431553f38e06183c9f98716a99b1a748654905920a14eca228918a9970a0c77454c984fe32daa63c0df01ba1b22a62d0fd0275530e2c284d909f549fe01f927e9a073454697827f1a0553061c59466a97f04bc80c5387a70e178aa5ec573032952d60ea94b49ccf0a4c3f18e66a9770dec1b454b9834606646da54b780d201b429780df01b64dd42e554b581f245baa59c871101952c61ac9476a95f078c8cf54ad8b3612127d7c2811f5d52ae12f8908a95351d467d54a583465292a53c0cd002e0b0c05554a581da024a91ec045247949fe0d1927ea947117404954a18dea143aa4fc5a5293b138c287549b81be0374365549980fa0b7c077878ca92f01b403587110ce1525638d877f0da5524e3888536a9230ac404a548f8c361902a46c06900ce07640f18cb4a9171d9c40786d50e6e0dcaa44c2831ed1521e1418d80a90b4aaca1554838d621942a40c06d00d21bd43788536a8ff1ac41ae8d60a6771c0499d547d8efe46e2a3dc5ad0dcd51e613f8d2aa8ef1dac8dc547584fe349a6aecd5d08ba3232a39c58526dd193e327864d14471c5451188aca8e3208c8c591012322002c8cf546f8c221a44316546d8c36190aa35c6f50de214caa34c60f0c5519ce388944a8cdf19cc378866ea8cf036c06682329de73bcc0b38f709c6705b40b38e32a8cb18dc37b54638e021d22a30c5730b95517e35380a9091151761d1843ea2e3076c8b84cd38b321d0a64bccd3193231e40cd8c9699a7517463f819f19a551760d1819918f9516e2c585dca78300f403a83c9102a1dba727c69f2781054e03480671c9d05460a9815122ed4b6e96d8092a8a30a041419451070e3ed29c7c753271d516618a8378a5ab0e6c96a4fdf80da01ac0338d0b1f3f3e7c1428fdea8af1c3ca25545580d6019c6878fa1050a3f824b8c31512e1514e13f82811a59510e06f80db00da01a4a2185caa8a301a4033944f9d8e34040b38f4c9937326c0b28cb6994332f40b28ca0a89b01ac03480671a223af676a81671eb138a6035806900ce3af465c81711c513af6035806702d6059464e4cf180d601a40338cf102d63af2a25c06d00d2138c299544993a209bc4ba544782ce50ba4bec97d04de280aa17d42f11dd51162a986e701be036c03680690b961c3ca21c4eb0a65510669d8169197d393e7279441194601a40338161197d51060348e4f00ce338a727ce4f02ce05b47174e4f9c9e058c758543f84e21e7c0ad543d999205846554f1b82ce3c6a7bcc1671ef150ee0348067199a33b40b08caea127424c32690a4a8730d7489b943786e650d640788d8a86716740c681c8a863059c0b68e36a85f09bc485542d9c960cdc712542b81ba0334192541ba83633baa14c2bd063d3bd62ce87429a6f01b403480671dea34dc0b38f729f570a0c1408faaa84f097c196542580d2019c77b8d3902ce3dd2a11c6a50c9150861408d68a83f186c338541d8ee6208c1f8800900e94b660eb92d8a8271bd4125523d81e2077c0cf856124ee48f4a094e3f8cce38faa0dcf6d05063d72a0cc0e301a608ca366c0d301a21b32a0bc473282b0ea422554138232067c0c0541185c603bc8c8540f848e45eaa06c5610305502e1be8346a81313b41db86f6a80f15cc29a540585ca09c2a01c59b088a4b1aa00c1db023606640b091e8a7ff471438d53fd8a9e180437390b8a7f71bdc9fcc4ad076e11329fbc7fb11121a0a4e7c88910b124de4e78135126d4fd603582770056039a9f9c8af10f218aa429c853035d45462ac9150a7e3184431553ef8b46181a9f6c1eb27094fae34785b127d61ba4372888d0d054fae2d8868f26be4f829f4c6e909f94f9e3a093e58396072402880aea787186c9e1538b8d2e1abc308938b0d054f8e0a18330a7c3160c2d88562a7bf1abc64f861110ee219c34153dd8d5a185c34153db8d4e02a416a53d987a20f8c01a5237803648da9ebc05501654f5618286d4a7a71ae432953d19faa3fbc3408ff8a79f18b49e6c87b11394f2e1378ff6a7931d4c87d53c78e1a1d4c39653c59dc23f6c19b9028a78719e432053c184a218ca9dfc12f09f91cbe2a9872ea77b) (ReplayFast.packedGroup 6 0x5a4635195a4accf56dc1ae9436a7c3160c3fe91270ff622242d8933f27c205ec37486e50d1246741469666ad1f05ec2b4568d8d5e1a0c371874aad1721ccb44c80706f15a1e34d8b74ad0b162c2c18c26ad07163c2c68aeead0308249dc567f87521142b3ec6990d362d22b3dc69b0d2e2db2b3cc051015559de0af8536aceb08240d656738b1a160c602567197520d745f0566f9f5e0d1ab36c12306994e1e1a89386acd70d341a482fb054559a62c1858d1781599e1ac834aaccb0eec6865663825e06c2b30c58f1289597e37c939aacbb0a7c16b565b8e221bdab11c6912c45450e3de9142aac35584578858d161d55862ca858f1825173e1ae90af2ac222b42e7913cacb359642c6858f15d5596660685951611595e2cc84e500b6015c28756558b62215c469933f2ca74514b28c17b265d593e1ae90d8ac9b30942c38bfcac9730aca8a8b4eac931ae49ee91651ac155ceab982a2ac8f2e542c18b96ac8b2d342c18b4eac87590c2c1858915e9590e610858f15e519ae335852c9a1b1a4468693f0ac831a7c439563fa7e24ec69d8887eabb7168caed563b8b2658eaab9c61f2ae558f62c2858b18853c7e1e08f1eac7716142c58afeac7305ecb1bc28d069958d635c87070e9158ce26c8f1eac630f049b8562f84a2432a8dfc70106a246fab16c351117d58ae2c285910b16300ab14c08f0365589e0bd834aac4b040405556238d2a2cdab10c70f0ded587e14692eeabcf579c43f561d8b221fea97bd2f70d05586e2c58acaac33219445656178c1e1c0c86553418c92190c1f49340ac2b50dcadb538784224e1ab09c80f23a93c7e37e8f1eac2305ec0d6560fa6c61d2ab06c711080614b2b05c7030e2d582635595b6ac071a44b01560790f65242b02d6050d3e1a745a4560596da1a8460b56038d2a1a4c5a2560189ae13f2affc73b011e1efc0d955fda1860ae2afdd5fb2bfa2b942c68af4abfb163c2ca8bf8abf716442c5859315d157e657e8595180157de106910aabeb0d741ba55f389421802af8c30505a957be3498691181957b608280acabd7432438d55e98d261a4457555e79092140a9abd37126ad579627981930af1578e250844cabc31a749f955df875e12a422655dd885a013c21a55db832a0d32aecc35d1729575e1a381f10329575630886912ba743fc31653f78c221a449fb55d1a4ae14baae7c20d040e2a72ae6c7110ce9572e22984a109115546aa88adcab93038c1b455c7841a290299ed33d0bb95716447887b27e155861ae9560ab871a5c9cd55c18a764c4438d53318d1e4cc2adfc17b039556f626780e6ab6b009cada466b8dea19aaaddc4ed0069478e8f18714a5df1a4497755b990ce2262adbc70906ba1d2aadac0df08a54c462d488af116e210c4389310ab671c4429655b18aa21c3c29655af8a0256b6424887eaa6754cc36f86e10d12273c2b455338ffa4cc48939532ab5709241208642aa171c0ca85953eab5356549acd35911a5569e37a86f10a5956961ed93c2ab471ac48ab55a183de049c0ca46598cb213f2acfd40908a556761dd8500ab3705ec1a4534da69a06caa47c677291d56668b1959791361b4aacac7070d621d22ac9cd1d0daa09fc32955918e1e154c296558f8e1a19aaac6c6b117e1562e3588c38ab131c3ca04558789b24f82ac2c0352b0713bc37b557f89b255fc9745581834a50e2abfd12909f555f662e85b118a155ee8938868aaf304d438c557781c208ca88bd1170e351dae3b587148d17185c35c868aaaeb1abc51155738482191aab8c4cd2adf156c300556d87b6191aab5c6af22ad55a6267956787ba1222ab2d3490d5e558e44488d50e9555868e290aeaabf0984323554b8e120d74aa5555d8d623582aadc1e701cd556634b873aaaab1844aaa5557a71218b298ad3490d1e4c52aaac7012195554e1788324aaa30824539554f8df653eaaa6c425081a19baaa5c26f29b108c60f38230aa930d641ca54fb8d2253eaaa3c867269153ee3089330a9071a5c6314e3382e638ca961c0ed258547460ec91d0a2f307748bc476589361d9293fc0ed24fd50763839482a7bf03dca0e4fad8d224f7a6f9cdf31f59504603e9410a4b303cc92c48bd83c622f2462c0f71189524634894faa573043495c404180825242a4cc06329314df62c2937ca7d71abc9f5540d83be50329afc68f26bd38ae24e8e2aa4ef03c493b4d5f85ea357a967c5a3259d4cfe2c1933ea5eb1a6497a52a181e24a82aa2c2e7052522ee0b688baa1e3160c87853a98b3e4ea2a98c59d2a61548e2cc9522a9cf016ca73443f891a10faa6ec2f329b951860f99460aa8707cca5e54c18bfa5302a5bd019296d529601f94a4a8bf16a4a2f554185ee439264fc691193d54fe34793dcaa7b0d7489b4ca98b3a32a2960c1272581497e082925ea533042494c48a181d6228286ac6f921a9515e2a69456a76f1d449db457183e615c2935c05124d554ee23a82c72a7334a4a9a80aeaa6f113c22684e50752143a990c44f089a0ed49905535803a007c15180e5089954ce3748568aa6306342bd4fb18e821cf4a934d2981a2034c1518033089933f66948cfd05063ec2694c27f050234a2a97c4bd0bb554b61a28394aa57259c3528a14aa5301fc04184d709ca15a44f255278aaa1802a92c22727dd548e0c694e2aa4308fc8bd551fa186)))) (q (q (ReplayFast.packedGroup 6 0x10c45aa8bff152212f44f193c917a9278e10891d5296643c2218c67d2d0a13642188341065a0cbc879910f025e14e40bd912909f910c637e802b2e325afc33e9685086214f452a8a8514ee12f487d8e450e7a1ac4a478aaa8e5b41fc3968e7b16b231144f18c210d2a19f437e96db2c560c3cb9c93c917b15ce65ac835121b25bde1ae8ba09cf71cb473d83db240e5b5c35195a52e3e2d84b7b8c4eae3f1d4cb8f4e7b8e5a41fcb15969f1cf6302c4fd8b61185227dcb8c96bf13ee27ec35784bd15360c3c29e86d711362264421916321665a9c62797058e221bdc26b84ef09da13f486b92b3825e0cc2722c31106a2391273dd07f2c565c64015867d2d3e39ec4e58b4d17ee0c3cb5f84bd0d5e1b5c44d889922c642ccb5390fb2e72309273dc67d27921bf4b4f8e7b097a2d0453e96e7178139ee35786fd2d3e39ec5998a4d062a14f410886d71146178a73dc6af2e3200ac33e969f061e1b5c44d889922c621cc85983512d4e43ec4cc8bdd0e7a5afca47472d9cf61cb4b6b86a32b4a4acc5b48c5b2def1a5435c969b861e4d0636a889b26822262959c6a3240e0f6c33e87532d361904043861d25651cb673d96d90e5a304c21d972716d11cb6b6c907f2e56136433e907f2c565bdc3a983410e5a0cb419790f30dfe443c09781b50a721abc1c984fd06b24ecc42056f78dfa5b6483f962b2dee5c145e18b4306a243641ae8b8aadef1abcb6c843b2dee5cf4b848b34ae7b5b64b9b57398e7a523a73dce7b2e72481c3a996870d460f6c2d485b12e774fac357843926ce11fc25b86d2ae7341fcb9d97392e7616c42c193eb08762a1c29e95ab11a25bd45c9573b9cf619f49e44e7b9cf60f6c90396d70d461d5cb8fc67d2d3619043248189030a1874b8f571b86a214f4b8d56e786a20844b09d6130e7539ee83f96e71cf65ce6b548c009cf71bf4b73858327d610ec5e58b4b06a239eab73d07f288a16c4b7393eb08762efc59f831506a250e45c357038956113ab73c02b2e325afc218853d0b6259f49f586af08764d9cb848a6aa91f1c3437b84ef291d10c633e85b10b0656ac43585db0bba12dc0fd970302f6477c42b884509b25c6433e94c309fa0eec09796e70c8219141978189030a1d04b8f81cf00f210dc218872107615cde18786d4ae6b1abca4a57338942113ab98c4bd2e5f0c3ca84572d8d5e5a62b95cb4f17f210ecb935729ae0a1b52b93c6af061e5bdc36a56f98d5e0c3cb7c5725aca2477ab6dc6a32db60624b8c802b2d7e190432183d521ad5c8e2d8858b0e0214ec978885711a6594c8ef572188720eec23f55ab89b2210c42a84fb09fa477c1dd812f02f65b9a9a0d16321665a9a959c6a32b560d1c1a681f103125c7c9a0802525655c7e12d92b2ae3b449c2b2571b84224ee2959c02b006a4acc06e8369068d5c660a2826306615c5e89794c2ae2b215c42294c2914721c4451571386222d32b88d6e32e1f01540e6570da7b21902b85c6af2b6d3cfe1a68f3f06915c2618a86d4ae0f0f8c3225705861e2d0ab81d6db0e7a43eab80c30d0da95bfe44d8db8adfb0c3c18a8b34adf70c34a1c56f9a6ce1b52a47c6770c36523c32193d9080608fc3385367913622648b190b30e921d3c3719366adef226c44c916321664d249b1968cadeb1abc3848748a41321cc90456f389561132b78c5ad1951451eb4a877f228d536e30d94daadd30c048bd56d3880610d273dd6a3117e216c8ef817b2dd22d2cb5187fd10ce39ecb698c1caddf0904b5756ed8c361912a6dc40329b55b4eb69867908061c443388faf069939ee73d86b90c2e4d9ab6ec21106f158aeb1596dcadd70bc41ca56e98876561ab73d6d3221e59ac323801d0e825b8ab72c4d921755b8e0e481cd020202bab70c4d921795b7e35786d2adbb5b742c6858317ed5b765fc8587184144a689491deadb75b4c8878642ad3f5a7c34986951681477e26c91deadb35b64349869516855b6660886a116cd5afe30f861d2d7d52e634794b8adaf16a4351801f014a0fa4ae556d58d5e53661879698a6771c24a6c44ffa67613fa86ed25721b95b4e30f966aada3162c2c28c44ad9f162c2c28bd8ad9b111423f557f8b0a55faad5d5ab2565428684d8f930baa4282b63c02504960a8407354c18b0630a2959d6c72d7d00ae043802b2cd541fe8fa83eb07ae0f942d38149065e4acc198863f04b61d0c83f96bf29824baab65c6170d5a1a12b64c73d0c8147d62d384e323e94f8621d93e0ad8f037415156c5ad6e0d24b61c1eb03915b06043808906955afe01a96bd831259aa83fd2b3039e07247418189019a00d27c1d6bd20fe17647c156bd8ba617447bf50839f0241f42ea9082a567021c95956bb8c3e092ab5cc23303955ade0e481cd020208cab5ac31116e9572eae58486ad672d9c5f396b186220dcab57c2f1054549e6b3e8c1116ce310c5f3831124f15ab61d4844cad571abca3156a988764faab3ec68f2cf95a9e30b86b926ce3582b52c68f0d362d7ab43c68f2d0d5a8eb5186930d2a2d2ab51cb750d42307ab50c6e506b21a1485d9627851a589ab4fcb5f0d423022a1bd4370e955a76357843b219a5a34341828d06b21ba41a5817b21795a6e8878648a62b10ec2c393150ff61ff4146888921660d1c1ac968cad3322cc8dc569789c6153428456958d621b4ab49c1f90691) (q (ReplayFast.packedGroup 6 0xbcb5e55578c221a4446888d510f21f9c8b18767193e0aec34197050dad542e5be8351164900568e18014aa1316b48ce548f82f607229f0c737279f094492593cd2aad4d4e2a692eaa3a719ec87d51c38ea60d0439749bf937e1d32526c6af0e92466c92548a5ae7645943a7401588625ce400a8a4d279e580c9a9948f2ce644e48e191d30dfa22928e9d3e123a62a9a8e1ca8117f6470c2d882110dfa4ee2a47d6032272584a9e7d69d279e0d445a296a916d94f3e5f696a917894d4e5f68bc52d522f6a8e9c2110b62160c9f093b90a7a54228e1c53d2a1543c60a4832ea17704bc8e14b2f8dca42ea526c431002a580cb9c8b2f227258ac52685b123a65cfc9a98b4914aa12f41e082110a7a58e487853538b625ca28e9c5b10df60d44b138873100e2344a9e91d30422299a597d6032cd244e49a993cf165e5aa459d53cf8b6258b49e78bc914ee523c1e0853d2e2d58e689694c2a79f16c4b7c9626a6a74f3c59950518a7a55fa00ac015086216a4b3d973922725c7c8289613114a1bf49a98b6d154e16c4b8d53538b621abc21e83512c72294221ec5b10dfa21cc21e88d126a522965a88a8d186a0c444525613ae3e2d6c54b8c2306a2084437e9612a0a32fb459b8bdb14e62f4435785b10a7a154c190830f20a24154a7fc4b329fe47fc1a356278b061bec43987fd11a2449c43393678b621844357874f2d421d2200ac015086216a4b3d9739227229342c185b12c4e5cfc9b38a552c73084429e945b10d6210c42a937d23be04bc0bd96c4a6cf10c4b3d801522725ce452685b12c4e5cfc2c186fb0c221abc21e93670daa0db43a788d110aa458c8ef96390d095cfe5aa97298d5e4d9cb8456278b061bec2d4835110e61ff4403912723a607ec10896272e52477ab13c5b10b061bec1a8887311a254f452e4a89849a0cb2526ca89149a2d345af853d0d5e154c190831520aa414c33d86c295131bec1a883111512162c43988071136474c1088a992c0f1abc36a4a8986222a2461388a584221abc36a83512e7e22924a7c5530e6110f62d8858310e61ff4468912710ce1d3c8ef868506b2589a00ac6fb086216a4b3d870f2e72065c89c9745148e25444a78b3316762cc429e85830b62184435793eb2e8610f40bd96e52c0e215c42c885b078a21ec4228889117e492c9be86850fee08ec0988014ae8b10c4b3d91392e724f3c2d8962d2e8a29dc29e855306420c3c829867b0d86563482a5745886259ec89c9739279e16c4b1685830df61abcba288730ffa234489397250e9d5d16b9c84312cf64f3c2d896f98d5e4d9caabc6110daa0aa415795572e7558b6b7c8bd4a79f2f7c30886af2c5a4f3cb9b5743ad8a0d34739812f051a135c32cc6592e755ca60bd834d03960a340469728ae83058c775567b8d1e59eab82c08d077610e4b82573f901e474aa70c189010e0524a70850eae7b162cb225563aac65cee3088684ae73063438784eb1ce739ccb35572ba1fe4fc2b94c3512e4f0c44a8f571f8b16160c6115387a70e0dcab82c4b709015b6e18a8f6caa135a14a8456d78c2e1c2c35696bf84de194ab4fc8070fce0acab4ecbdb06a22d6aadec4c72b79587e97489cf939e1a0aad6c5012b5a4fc2b03d7152dc95816b0387f4aaff10ec1e094c32afe211c0bd88892c3e0d32b01d6032c0958b61288b32ab57449c43b55a58df65752aced5ad0c65542661a8bd516aa5424548550b94f62efc59f8bfb2a131becb7354958a6214cc25785ca9a5316b4a3b443188620634887832d1a52481cb3580252db61c941a4837f0ead34a6218818d221e0cb41a68349279234a4990d6931e7d34a62ce857b264254e469480e32d71523e25e8bc8a7cf1a54b1653c98b3a06341b3837f06fa1d0c9f380d31a52490ca9853878ece202a9a3c6fd0b164e6a978c58509b20cc4323812f2b3949e6186873b21b21fbc1ac93610565454e18a9508a1e7043c119907f81c61352396c80723a910c687986a32b4a0f6c396843120fe2d9c62c91478d364d1a83fd07f0d5e1a3c8a394d9169d451e35185a929b2293c5b2853f2a16451c21c9152a1e71cb4b6c843121e6310cb6a8b58a1e71cb4b6c907f2c5610c4b8c802b21e6281c6178b672d7e2a84187853f0e365a6445786b110865c1462c50f38e5a5b6483f972b08621c0439696d921e64bc429f8a7f08765c9c52750f38d5e215c447889d11a65a74b94472d8e5a1a8cad2843120fe43cc93c8b5f189a5a949a3c6b129b149e62d8972318722a443588541144543ce35195a521e65a9493c96d5169949e6b52853b0e361abc45788b5115a458c3b390b32d4e5cdc5ae50f38d460f6c2d490f2a25313b41fd83b8a1e716c4b9194b92e751cb6218907f0e5a59f48798b5f181239ec54c50f3acfa5c8c5aa8bff1cf62a42396d07f086259f439686af21e62d345fb8e7b151143ce29d94d9168212f4a4a472da0fe1cb42184e7b8a825cc2396c5b12e464fac21d95750a8229ea218d07f0e5a10c462e8a07185e19f437e96db27922d9c5f3835124f20d745d744318e5a10c41ed92072dae1a8cad2971f18ca2dd462885b12d0e0c3c4f1c6b122b25652218c72d086231442d8907f187a307cb4284bd155e14f4ad59346886341fcb42867d0862309c5af969f18121bf454c853d097a4e1c9e48bde886359f433e907f288a) (ReplayFast.packedGroup 6 0x4f865b38be706a230bc9cd95312c790a668ce870102620a643b593e0a9c3161492553e1969e14fc5274299a33a04c414c87010e2a22bc421869112d65acc5a7824d0b0a13649df83308533467414c8701026225ac5ac42998e0206342ce8349069a0d641468298a5df1c143b5519d85660524198910f002a04c462e82b902920cc412685a70c222834271850f0776016c31888772166219cb538c5b0e225382828c8af115a215485996530ac927be14691632e7525ae34882512d651dae30886912c5d136e380876a874357ac31642998e2a22bc456916321664bbc8a284390b5a15ea015c02b031a443cb35834d1f5e25aa098c015268e0acc828858b0a764674b91918509b62d7c54c8ba721aa22bc45a876710861f9c34f89ef13e614ec2c58701032e09449b890cb07420f041e286e90c2a13f4098875d2e5e0c3c36a84c30ef61f8435b809305320ad29e7c3512df54f26197801506854d9e29c92eaa68f05242d392e18a964baa4adc05b24d11d865f0835116c1136e1b5858b0a764614b918701032e1a449a396b30e2a0934457973f22c64dc426d84dd25fa0f14128895b0ec2093c3ae519d8b1614ec8c29723233a2d7c5ef869f06a24d1a8cec6910a761c04ba251858e0206341a4910f06b20cc40978715115e22b442190b309fa4b848a25051856641448c28c2713aa275cb428a91173a16c42a090d5115e22b445b88b110aa42cc4389655228a518c2ee85db06b20d7c1b0849301f60d243c2817b1056159426f84bd0881461682896bd056646742a09184a33b1844b5e87012c5e292a8c2c7010e2a22bc456885522c642cc86493671699448e8c2910ea0a30acc0c6834906b234a46544cc78d56183421ec7110806099c33a42b3886200541598c3718ae10f462585b10b16318c5548bb729f621049be812f0662443c0bd91df10b6235cb7a443d856600542188c57087a46745f7443d986e1bf46318b6f0d2a162c1a888730ffa234443396a718c2331c62586af0879331e0c684eb0e2239ca4b5c18d069a0924019834906ce167465484eb0b8e15f4b63912308990ace6638015056631745b4896b20a200545d8870916d231740c6859d06920d348878359065a4f2412886af061e4f84aab874a92d700541598c5d16d2331c4b59051ada2492a4b5c01505662da45f48351057206341a4834d06b20a34128830d0fa75a7c1b942b3802a0ae466386fb0862065c2c582b306d646743e98b7512d625b45968a5716c253ec29e90510b62210443487fd1696530c9be85dd0ec216a41df83c5025e04c40fd875d039e0cc411b80a504c91f4e66382b3233a162c00a93cf18a22ef455785b10a7a53ec3e9884110d24df42ee812f02da0cc4126830f051553ee2d8858b2166449cb929136a79f331c2c5924aa5c713b4310965aa4971abc9e7519d831a0d241a6910f2cd60d9c1b2832d004a0df49e4940325c50ace00a82b90565465627586f68d7b094492542b98d3e1a445ba42b3998e0054a9882b316c22cf459685b106ba54f4b3488d102f6210c8878331025e4df452b42b3802a331ca9882b3170a2ef45d483512c4d0ace2c586fb05662fd41ae971a856754c42c586fb032e57541a4834702f60a3438496f906a20d74439873b0ff653ec8ce95ab2cd223443f7887d010616d42d9824d13ea56dc15c82b3193e524435e9194adf318445f085b122c94656077804323295756a98858b0df60d64ad5824d221e05ecb348be106a25752b34c58b0b62477c8db9136ab57162c198812f0e1259a41a895ab233a0844b7bc5b1153559a653c8be126fa16c489ed13d108154c60c68f3f2d2632a2663c0151862331c6148b9f0b6230f43088b572d7a54c41ac8347051a459635796f522ca1a12a98c7090b62160c37d96692339331e663801513ba30f45ab96bd031a0d241a6910f173e0d9c1b2832d0e120df49e4825125c61114a9885ad1499331e00a8cc718614b862d684d72645331e5ab8bd72d7a1bec6638c290b065be2663cbd7187a2d5cb5e86fb031a0d241a68359051a331c40396f722c616349778c01087213ac9705749a21e0cc2ba3d1cb09895d16b599743849a542ab02c3c12c0a42ec2814659a21e0d34198828d025e1962b9fc53b0b165ce6198812f0ed31da438d5729837612029e7c69f0df64f3c43987fd2baa226c43386d5054e5ceab8dcc7b17e95716ae2973aa1930944864871aae0b08f4733c2dd1ccd5be6b738a92adef31ec5eb4cc7998e084454956058df65812b5ec69f0d222d52b59c7152193432492556a18e2a22bc43c8843249642ec27e567386860cbaad5c35124ba331aa85c34306592206ad58c9e8fb722043ed90a6a3ef47dc43b4015a386542c00a8431175659cc89c8c2aace7542c00a843116c62f8c62a9739187e0c34b3953b3a7662262b39c3510d2a1bf42c2964eaccf0d741b9561586ba1abcb0a550ba38644e4a8580152e722d9c5f383510d3e1bec617963d10e6201c5d78b6717ce0d441ae96b2ab4b032443185baaa175ce434886fb002a44e48e1950b2b4a2d6459a8b4f0d5e16143fe90b32b6e2c92ad2d673227256942c286af179e2e5c1889666ab4b0944ad2567397b20c443578ba12dee5852a85c6912cd22cd435783150daa226485995b72a1559a635793e0ac731a4418a94ed249558b63548742ac27))) (q (ReplayFast.packedGroup 6 0x722962c5a92589548e2ce8576a7cf0c54a1c53b5813a072a9adc4f30af14d669ac9462a5130d9494453158b464bb2891d12306594b7600b802700ce01b41f6842ea1ef1abc88d4d1f9a3e0d1a1b6c0150b460acc29c836d0eaa089c9da44f78e021bec68684f726b51f46380876a888743dc96e84430fa10db61b6871312d60054159836d2cf614e42d184cd262a180c32c85ad27921cf479f93e72b3614fc533952314ed566e5ea8b9d2a470d74a3b53e7899a1c0430890cb1a1a09341dd8331037608d29dfc46d0e85461626c8585277d0db61b6967b056614e400a84cd262a566c30195eb0b5a4f2479f918516ea2ef45fa96b506a250e28c2c17b2b56461459e8b610b0a13643579626a30b1bec8c2858509b2159442d88d727ce5bd45c25185a30a2f8298ac015099a56ac2d1821f262a3cfc19783312a4606dcb02834701ca0a841a1870f2b3e09941ee8480ac0b0da4aeed301068d55fe299929b0a5955d621a95dd21d94bde14692f6a73706342be5315843e06d479f4881910242f297bc4390d1146fe06880cf06d12efe308868285670db415949ef86a247024b5c1492ce50db665380148567005415987550b461d0cb1f86a8856759ec15986bd12d627bc1b685850b2259bc5a0960518110db68df836d2afe2efc5a451bfacde594c5e48bbf87824d5a4f7c96b0df627bc39c8bbf237e2ffc2c38c26a37f1c6c45a8767115e458c30895750d5e1b54341855f2e252efe5df8bcd262a2f524f7c6fb27362f548df8b5492d725acb1785852cde161439c89ef16be1c6c18892f6acdf2f7c4f7c6af22ae1c6c1ac88af13de0d1ab17d66f002a0db4abf962f16bd0db637d836cacdf0054b378bdf2c5f1c6c26c88af10862154b179370acdf492c59996538e021364b50496b92d62f545aa831106a21c6c97bc8af11721f9c407837306b20d1c146889692d718449cd896b169a55d4357871b0abe4bda4b5c70112d5581618895c38d5e22cc38d539b8df6492c598836d8d5e4e6cab5836d2d3155fe1a886fb2b8552761dd93f2912f094444b46bdab56005232cc54f27690ace00a85a30cb2580ca4e95ab2ca61af45ba8c5109b25954ad5843105651af600a8659293a56ac218965329b20054ad596030df65814abf8b4b17960d443fa887b0d79581637d876118161fd44229604aca71964a4e80152c06168c5ab8c3d1802594cb2ac7552c59594e5eb83512b5630a437d9314ab5716f46544659ab56196400a963f899a54c2acbc8792b2d54c63aa82270b46584a32cc2b90df60054a9895eb0cb22dd45fa8c5106a2161426c87f50ffa58cc42291272c5f0eec27e812f0a9e1334ba494e189b216142d1817b0aca4ba42d684390c0606dc2404659abd654c430882b9002a168ca708b3d16c2161426c86af0cb205ec266961f087258e4b1f824d07765ca4198562782f62cb4384835d2b6e558c468828d10aa0d1c2b295232a6f16b430154e1aa6e5382b09c54f0c1546161a8967117521c248c254e1a9c22f82af5cbd716ae54dc61e55d586a21c241ae9184ab57470ca9880150b464edcacd8225043e001c79f8347036a06dc198824104ca0a8c00f805b01ca114c2668480ab3700542d184d0aaaf40d46a382831ff954de35782512c71548e11281b5000e0cbaa7dc225000d53663aa85a32c59527600a85a30d524dea9e4c1852d254efeb8e87fca30b1abc18894369e3f433c15b4c2386820e4a2e7c82b1071145638687510ab6452a268c7510ab64ed2264c8d10e9510c621885850b0e3002218cc290b22302a159cc3d17ea307c1a88f1e8263134426480e68057169c2854015826200ac218801518ae31545b182498d2a5b52015c131002a10c40158c630a2a09242c1858b18920acc61a45158a822a9a124d34704910ace2d384e5031a548c2be84ab02925272124c431002a04c40158c63186a09242188015026200ac631918518690926b918c4880574d1c2e7813108620924015971e8493173c01582b3026210c4aab8515184614ec1244515ae4616c454690d5115a42ccb554249886204c415985cf0056555cacd8695184653ec45788ad1086458c85996a7188e1c449df81850a2a16b42e584b3095e44dc0728359068e3ebc15182492b991456b0985cf086200ac0988c23056653ec45788432b361a548b188ad21665a9c6238711277e06140af851509ae46ea28ad6130b9e10c4015813118460acca7d88af1086566c34a9163115a42ccb538c470e224efc0c2815f09fa04bc19884030a5e4f2428a8536a7934574b3745158dea1454ae686ab29b14efe8878e730662135c9df45cf856604c421893c90e72160ca988bdb152e15042e78ba2a79354dc0a493c8aa6f0acc09884312a6254dcacd86952cbe14ec2a08a8cab372d44b918b5aaa6f54dcb4e83512e462d42aabcb992e462e8aa9bcbd12e462f6aa7dcba321aa2a5a159d3470565537e2c28ba0a93b169c28781cd08e654da9f0c7110dee467631094de85330d64acd8564826304c48ce82990b4e4f845b38149237222bc43c8e4f077652729f0d19d0532052434886110e020cc412690ca85334674380813105322d9c617869f27c22a8429f8715115e22d443c87d90ece00ac6218719025e0cc41269515061e0e8462c8287198e1b529f0c13105322d9c34f8c2f233a1bec9f0853f1541) (q (ReplayFast.packedGroup 6 0x15740ca57d18cb61bdabe7c7c70431350e175882886c7342c6a182eb066e0d8abe6c03700e95f2e25096acaf9310e42bb57c7811e295abe2c821068d5f0e040807f1b5948660ea921902a95f060b08d82af7f107430557bd961628fc1088adea4e31d4430550db83ee436a841c0fb24e13e0e7c19082af77186c33b8642af73091417c917aaf6f04848de815eaf6b548402680d121d95ecebc0827b025203840af57b1820e08ca231c4630575522e358955d062a2354a4588d8af5f0bdc90290e0af5b5e642be85790c8a5eae1d496f2af53127c24985daaf4f1cf416957a58d6a16cc3a455f3860209ea2dfc5bf2be615dabd1c5790afa12ac9448348af431834bcfc711080619d2b9dc7512e754ee62c793b8929f1c3c4a7579d8b2604d4281579ba58214dabccc6f50af215f41db96f2af2f12ac22555f586a657d2bcac14926e95e46bc88a4f0a76292abc9cb5716d214f452b57918a8214fc5a7578f8d5e565ca374391a16e0e44b4c578d92ca0e461ac8390af1742b4284578989de14cabc3d55d2336347224bc6af0e02185c8dc90b726b227fc45788b503ca458c44187670ca2019424b48e18c2221f444488e10c595d2e357974b072a0c14b4c5599ab321a0a839c64d20e55e1614e8014af0706ec0ca5781848e09e2b4ac1e32e39581624d9280ab27123c940552f81120be407354e3892a0e8c1f8529f88ba4a7aa63c5d303b24962a1dc1272a8504e601c8138a2c30e143a150ff83c6056a82ac59929c53b1e0b38ec69d730c5465e4e5d8ee601d271dc06928763ae472e81671c753ae60b1816d1d71410e38789b09ef31634439464f8c9e3fca77dcefb1ef234f2820d0690c9a417281fc58d2a5d24be2c1858f125d40f608e811709f940eeaf08908a07303cc10a8eefa34201d2733d0ff299d28362c5853b26791dfe3bf87169407058c0b08cee933b154c373497d80d238f2470d643049a0a3416946b3a98e1aca1c8c30507211ace35988e1141a267450186b100d625f41a08ff8940f183c34b88d111a6235443c88870ece564a4cec06d00d619ec33748e191c2280c3818717115a42cc45a8767110622bc8b195950d6255740f289ff00ba281c24bc6b10e061a3ca9f86170d0a5a54b4c84970ca608f44ce49ff861e1a6cb4c48e180da01ac47095cc933b03f473348e18e0201ac036866f0cf227fc34b80670c1a432c50386af2d321b66142827f1a2d1ace4ce83150d6601ac036866f0cf227fc34b867b141a5a643578a068d67267418a80cd01ba0c944708a03208240e41369445141a19fc38186270e2e22d445688b90ece42cc40786b300da01a403395950d6255748218eef1a621b640f0849b02d6581281cca03133a0c5406680dd064a01ac3588fe68d670c54820806d00d2019c02e826d207640fc6938ee720861094a33841f0d6640f47b3903901ee07540b3803d22c140ee820806900ce193436a90550db23bbc69887370d32107c07b83792076059c1cd93c0a08301b40359059208219347f2577b87be4f0aab8c5a12ae127b638389eca7bf123c9ef576582c25e02b9dc70f2ef54b1605492c489a316842684bbf8d222efa9cdc59d2735590e348973aaa4b1d54a92563bac76590a9f8c69127e14d0e3519342808303bc02052f58b1a4bd2babc5972ead062e2ce818aa8e31a94bb2530b8b324c2a0a8c06102a144860349120a2ff01848bf448380c251c2240c4830e821202bc0c1d52e39324e01e807482af059c9ef910102ae004c0028c92a2e301fc8b856418df65902bbfc31d0636039abbec5870fe95dee2a8872aaef30c5486c57778d1a1d0a8e2d1c50e2d5dd617b8d52aee708a41ca4e878d1e1a6460f4d3b9d0e34ec0b18ef8aee316c489b56b9810e0214b5c576f810a022c243576d810e022c2be576b81fe02baa91c59d2a4558ce2c29632aed3089c96b576789b21402a91d5230afa4b1c0f980e6aecb187c12c8642aec70344abb57619fd20a04699575f806a06241a4575d89da0ee2badcfcd1ada0a048085715869207ac79f5587ae2a561abacc54117f15d5e2de855687af0f5c273850eaeab42cc36e874cab071c44ac15753810e02241a65751aea230c42c68c00aea3162c2c88c12ad73032c06a96b8ae5f022cb97574f831204fc0e6574d8b16178a9adc10d0465062e0c5935aae7f0394b9f574b86b242daba4c05b0c815d16186828aa2e703848b9573f81a60c7a93bc04324ed5cbe1d480349d6f114430e83a90c8d38e675b8e5b195a059c71c572984de30b2b92d19f001620a2b8ec117233d3adeb8d8ccb02da3adab8dc16102c633aa14ac68105295c4e1da844aad630d44b58562f888e11fa06cc59d09e6062c06c9627ade615f206cc59d2a4615e4226818b01b1061e0c385789f5758bc7474cf7ac4e33dc7d58f9aadf7190c30e861f06625be609f8034a3c301548f056a18a42145c37b5627ad42589ab5bd0371a920a0c7ff559bab365adab6acff51a7a0a0c81656c7a0c217647b756bd8b5a548ab5ac18b0af95ace5c186b917015a86142827f1a0d5a7e69f902f2d3b0a0c7fb56738b4e42b401a81410a1559be12f82d8aca71d3c6b08c4f0b62316a9d7c0a9275d58be78081631a8d589e7ed8fab1a45581607b878380ca1e0aaf5c5a326f5567e09286f69dc33b8419b8fdaa65716a4995559b83da) (ReplayFast.packedGroup 6 0x6236070917b003a033c876988cb13310ac6c75897893a3652c46cc79019e03848bd823f1af60a146c0832518f2360c1428d81070e0decc468d78b12b1e8c41383f6a3e347c46c95891819e0384c478c7921da0074c489893a2f635f2c48cd8f311e31e400c8d7902d235d40f78d7705d6364c0b98c790846361c20b84291b12363407d8764b11f363c14b817303d235e2c3ad88f02ce35d40fa8d8503ee61d2c47cd7903d636140f69874b11b364c63c80f31b0a0744070805f2a425ee413d8d7b1afe199c3308d891b2a12749dd87712881622e15e8322b10b363408882851b0150fe8768c78a46304349185155891a0e7422047cd891e09c641d918b250100666c984171b1245546be80191b2a09c413f8d832a823602138d22d1af500460f08061066e00348c8875f0f9a0044138400d80160034a1f587da4fa3652c3dcd8d081e364ab92c83b106e1e74b9258778116362c6c984291b1a105c6478d88afab019c08480e6a9bb075c1708828a77702041739190a42b0b7c1728d81242a35fa9bcc3ad26f1323e2118c8f01f612342158d8f2506321c41d47e18d963652139c2db05ba0b7c1718d7f1afa5f546ca424584e6091411f82d1068e4a9c122823f05ae1a9c3a0834d05a209cc019802f00d6073c0ca87e11b1a0444af192c727751f8612282a51afe192c11b848f29ba365417487e0a9bb091411f82d129ba364a948c37b1b051f8614998770fc1455600c8d950602198413b801d21dd006635580191aea4554c3e8d80a2ab108c6c3849d250220943b1922b1af645541799888a2ab35f4176864d047209c46c18337070e4a446c24019b0f6365408381e9310a3604877801922aa0394c44d1cd310f0e1c6c1515580ce48444108d7d22aa35fac42c6d11b29620e2158d92876b12ac1da58819afe0d146bb587f8506364c63c987d8da261ee2148d8cb0f30a146bd5877a3160fda94cd2991af2493c0938d7703ba36141be91bf000d4a660e992c11aed45566c984171b12108c6c3808105da018c326849d073645546bc92991b0a10a41fc8cf31b1961d63a38d90b0e70b248f046578cba195a04ec09d039d28de51b8a3b0a76290ab29c74b0e02594ac38ca5130df1a84540586d8d3a2922c35c53f0a8230aab05d60b2c325e4a123c5230a4e091ac34cf7719c605ac75857938c1e1952bc8c16b02e205cc7124d999b320ab41538d9e9b3336641558ec09de75e44bc941878b3a061a69acef31a693a566478e949d3b61a474e845d1b1961a623084571b15619e62e853d187961960ea8158b0c7016c1f6513381d644cac30c83910561102c2fc191069161768b7848330b7004c1f84fbb9f763fdc1408d3eafc30d340f88346992337e4bf08c90b0b3109c68158578b96461c07358559d0232c41418e6eb0a7164c2ca8bfcb0a3138cb2d584f897a178ac26c6a33099390626c813509f937266e48e40b09b16941f2976eb0970f7ca8e54f78aaa53da4e7c43b0d26273c2b156b98e7e5ae2c24c5970e854fde37d93f6b08f1a9c8694f278d3631ea6decf6f02ce3bc20cfce4d1b82067c7934c87a316538a642c19f1b793206642984719020a9c643584785560ab467a58458336085a68cd18b07f133ce413968c990b321467982b11a31610e3518640a94316941f294a126856106349859510e560fe387875695af2f3c2c78ad6b07b2bf42c58b0eb077163c2c58af6b073122424283bb08724e2a8a8d15107b2139cae5555faabe60de14f83468bf313941e988e30bf258baaafc03503260d22a96d52d05a90fae35283eb2abd60d616b9833820602b2c18c61f04b24d0a44fc6f9113d60be1aa858f10e560b61e093f0b0571a5c36a5829a4560e5ac13caa3097a2a1ac12c29d068d608e33f8434b0432074425521fa43e538ac0fc2270c0960761f7852cb037207440950e3a1c6538ac0cc47725bd4b6e07894e308b24b6ac0bc60f24e5605607b8c92ae571a44b9551c58e0a4712c09cc2d0a822a3ac08c53b0a7e2a7ac07c965233651bab5fc70b2d7d60367fb8efd066e419ac05c1232a85238618288e0b0134574196456f84a251ba1dac3b50ade114ac03d59f006960169b89328b0070a7c1a6580180a202cabffc3212ffb1a9412f946caff71a9432157758b4a0f94284571389665dd2b49c1f32d253e9627597129a07340c7d2828305023eda7d2cfa5050a3f92bfcc2e905ca0b747f357f781ee03cc7b457f580be03d416e80c8af1716c4a31576b8b4e5e2a024c0492ed55fce0299380afe30b0419051f78b0a136430883c1299e10ec8fb57ef8d5e1a12bf6c4b323495fae3518648afd3048c0928578aa3b138ca8e57e78d621c1c88d4dab834606646d543b9888e0ee2b46c1d701f61e32466c68f2fce2224341968d0dbe2332bf3c8d50ff61b743a557e59f7640bc13f8ff6965f16c48599127165e1d22bf1c5a50a21422e300810f0c09401e37e859310e53926803908b0c9a42623e1c7c31af939066c78e490336396a3e1ce410336392a3bfc77f0db5086e07681a3294a1f0c10d53bba776039abf0c2831bc15f7e1958396a88300ec03a4ef9a88205cc0b38ef8afbb5f740b981671dd55f76bef8cbcaf9711a4be54ec7afba05cc76357df82d234b2beecd0102d232dabedc03701215f6608d919eafaf12ac2b99414afab09143308276afa7))))) (q (q (q (ReplayFast.packedGroup 6 0x6c06882f70f5a36023d7c2331af11eb6141943e869f1d743d68d81024e0bd4178834e8f5b61fc6be802f0252364c13c86652fa11d760148023033a1ebc07387ad1b0a1d746be927b1b2a61fc6c08d8306f646fa93dc7af1b2604a432b86ca8f5f1ebc3d68d850eba35f4c4687b31b1a3654c3f8d81242b4ac46c147af8f5e4a646c147af8916034c3d68d850eba35f403181271aee01fc06080c90f5e48546ca987f1b024a441925215822a12cc2568d91281a362a8bdcd81105b0a0c63c47b3804600a40ce80e9311a039c2538d8c8f5b049c99740c181820b6c3aec02f22f512c60ad910329c5030616d8d7d05da36543648d7d05da36542568d8b096236241d184b31b22008c90a8d8d05ca35fc16f8d8105d6361406080bd022a0d146bb8561281a1eb43d9882d087e361ca788d7b04721d7401d8c790846364a90ac2ed1b2a06742539214a4c3078c0ef81e51aea35dc8d18d84a3e3017c2e88491311a20a441b88c323e2115429a855d2b49346624984b71b163a748f88681073a6182453c493093a12646c68d891b16022c45347ddb11a01d23b2c49305de4642149c76d103a4ac4207841b1b0a36246c382eb07361d946bf823d05260bdc6ca849d0c9a0fe2149c7651afe1db43ee92b5054a0a4a3b2c2f1314513263588d89091e62346c986b70e8e13243b28d8501026202241cd871b120e6c2478065011662340ce84ab24f6365496a8d790906019c08497d52422208417a8d7d1afe361432681d71a324eea241c08b24f6365496a8d791b12361c25b8c79085e49843258482a4c3123cc469260a5ab12dc0ce8019021a10bc2f59887046549ee2558d891b0e12dc0ce82f72faa10bc93d98891af149ee0ce84ab05ee5f5463c848f311a49ec3259261a4c24b5293dc48f00ca6234a80927d1afe361404081d705ce46443b88c9324c3059c28e8d74a433131422a91d70a6947c6c4684b71b163a7424684c4a3af15742dd518f86060674a5d47e18852364a3c8c39b093a192c1fc88270eea00f43e78d790fc235f43c88d5bb0fe36023f0c03d0736127432583f9104e1dd48c580650a721f846c080f5050a01d46bd829722ba3614bdc9299277635fa3f0c03d0f9e475c6bc47cf81e605cc03a4791803231e4088819d1afa0a046c18d7b1ab60e1c16592608907193424147638c960fda264d88d00ca00642118d791b0e07648c7429585d20a52241d5131af909b624183f083df1d8ca02419d8f9e36340ce84911b221f846c481ef0a32363a0f7d1f11afa1f3c6c6819d092236440fc8d8503ee35d419b81ed1af207cc3c8988d0bb205a4c479218833b1f3c6c6988d23e235f40e8826d313635e493d8c7903de54146c281f503e207e46ba8d770f2236442ea98753106363c8e8916f233e067417687a3107e214426285450a861a6480387010991620e93d988318f161d63f08d8902d210546c755058f9e3634c46826d03de626c6bc87e11b1247c46be806303a20bac06487c72a0a35d40fb8d910baa623c10c851f30e9623e06780e106d60dc41928d80b0eb07dcc488d90aa0b47c46be87cf1b1a62341758010a57f05a46c741ef8f9e3634c4691f11afa01fc05e8d7703de07c46ba80111b0949eec4d8d790f9e3634c4691f11afa49ec03f8003001635dc0f781f11aea36140b39505257d49ee6c9989b1af21f3c6c6988d0fc236248f88d7d30ea365432f84091b0e623c17582e51b0a35fc0fc98a12a0236446498e9d0baa49eac47c7e11b1210246c387cf1b1a62348f88d7d00c607448c887711926104cc4758758f9e3634c4687e11b1247c46be806303a261d417691910ee2324c2048d86b1371f3c6c6988d23e235f40e8801903d2079c0f58c791aea35dc3c88d8500fe0bac19b917f0506360cc3a8d812a823652c46c0f701f6626a136c7e11b1209b4c32cc791c57105c6c948c1857a0a8a136c8c123e209b46be48c18fc236244608e2b290f361c2048d929c57623c8f88d7d00c60744649876d04de1e64414807f001635dc0aa81ef1ae923063f08d89113f104c6c947e18f9e3634247889f1aea07bc6bb807f03a247c46be806303d235e407d81f51b0a0bac8c8918b01c603841fb8e2b0c961f8244fc7cf1b1a23046bc848f01f6055c63c889f21cb620c6c748c18f9e363424791f1118235f244fc7cf1b1a123c8f88d7d113e35e4460c01903ce07ac63c8d771b0a03dc460489f8f9e363424791f11afa018c0e880fb0bb205a487287a30f3a209c41f88510f8a0fc471584c50a8615148418219001e1a642c8835323220b7c44f47cf8f9e364a872c16923e235f4c32988d313d1f3e3e7842918f11f3e8f88d7d0f9e36146c192b1290d1f3e6c991f11afa074407082eb0f9e35d40f781f703d235dc6c88d7900fe03cc87298a71b0262a4c5687c1314962b68f88d7d00c60744414849b3157103c6c458a986d64aa2c53d1f1272d629610c85d3084a363a872d0e51b251f3e6c987cf21cb1094c4747cfa3e235f419b81d102b247c46be833703a2038c07087a122021d8c14082831af636046c192b521ca0af46bc8d7f01e6020411e94050f9e192c8708d94b1470af495a58a183d607d46bc81671ae9627e19b8d84b13b03e407a989b9af2006463c588d83a207d40f88d750f22467a8f8c0cf01c245ec00e988d21da31e4c3a91f11b29) (q (ReplayFast.packedGroup 6 0x4ac00c8c79050a35ec6c98d83081e109420d8d891b1e361c3c881ee847b006463c82852a2235ea014c12b003200a463c412b9b02364c095823d1afa199ca89423d847a360c6c0928d068d08f600c8c790502120a095c4a91b26362411e82931b2a091420d8d870736006463c841b1b0e00f42128d8f093a0fe441387750255091611e92150f420c9211ec2451b1212a40ce8d8d0f5a362c11e8d7f011220849088d7d113e01a46ba801918f20a5446282eb0fc10a560ea81e1099108f63ff87ad1b1636246c6823d239235f211ec28d0952006463c9201103e1f7c11e92231b2a0d1c14a82f523d51eb612287ad113e1ebc192489f833a50ac41047ad848a067404592110f5a35f23ffc28d0eba360a3d6c01918f20a046bd8d8306f609ce139834685970bc4a14424581ca0914192920b05961eb46be47e1a52236123d6c01918f20a046bd8d830f3f0af43aec37b068d0b2e90587412f72456c16b42459b120394191801918f206743ae82cb1af60a046be9513048a09d23aec0e5064a4aac6c144c989923612254c75d1afa1e7c9118d950c9a36243ae8d7d1b261e7c9118d9505da103c20984091b1a361c254819d00da20846bf8d8f0f5a022c07387af85ea0d1a3d6cd8d033a34642e685d90f5d12a625784a91b22362c04187b28f3f1e7c19182f50f430bc41a3412b8f9e04aa3cfc75d1afa364c00c8c7900be067418d879f1b1a62343d08d8900da10246c3803d0f5a35fc04082e5047a1ecc6c884af01ce021c0458d771b1614a4246839d29aa35d23d9c4091b0e104c6c7801918f249848f847ad80da06741ff88208f431d746be864b0c9a1b0c6ca479f9b260a4c6ca864d31551d76325951289930e046bc448b809e43b200cc0191b25120e6c08d7b04e70bc4c4540198eba120c6c0827308523634c4680191af2128c6ba9899091e07540b4848b001e6172245c1690915120e00c8d7930ee13242418d94899310a46c680191af20674715879f1b12323c6c544838846361c2148d8d003235e420b8d890992323c6c884831b151e7e25682f72fa91d7620b8d88894700340ce815e89170754136434f891e498a19fc24704f10c0ec4682ff05f20c046c28d7f1b2a0784040876483df54440f742978cbe1b1a149c297021631e41498d811b26129c9cb80d123dd0a5e1498d811b26129c0ce82971afa0a0c3f08c78852f0c0433093f48527364c96586611afa10a463c84250836363c6c3803d1b0655046bc87cf05260a046bd412bb10e35e2060c1d91b51004663c8011018236040368d89092a362c0358d7d1b060374066848b050235ec19182cb290a17b423584d4802304ac0ce801105ee489a095c08b1b16364c24a98aa818301ac9cb401198f2360414180111af902de3e287710f9d004663c801100535484c3c401186024e5a006c031052e36243ae8d77001a122c24d8495091e36446c58d8d0ae6112c2669460801b1d746bb834f1aea030408a8023005206740068d91016e00446ca889f0966039c0958d8d067e48d40858d791b0231e40b394b4825700446ca812b1afa00346c8802300520c0c6bc80192e2645ea181c0b70022365444f800d1b221e7c14b8d89069e35d4060811503aa055c8b788bd18f100460068d91016e1e7c3ae8d77052e36241a78d750036008c1818d81246a36340088d7902ae443463c4011816e00346c883031b020d3c6ba812b1afa1e7c06082971b12193400892a71b090c0e09581efb0fe35f205bc12b1afa0a5c6c4834f1aea030405b83031b2a19340088d8505ea356a05bc0e5025635f40068d91052e36241a78d75022a02dcc46989d1b1a360425182f705e2056c6ca8d7f0f4219340f74303825635f41a78d750182045418182fd1b0a35fc0f08337244104ae3d9875d1aee04ac38887ac8f6700bc13c47ad8dee196c6c9479f804600a40ce80e9311a039c2528d8c801b00346be834f052e16b43ae8d77025600bca498278801b0d3c6ba800d066e357c6c2400d8ffe360414b8d890f663654326879f069e35d40f180c1022a1eb4006875e9abf1ffc6c082971b121ecc6ca864d0f3e0674a5d8d828f3f0d3c6ba811505e20bd46bf8d85066e1e7c87f47b38ffe36041a78d7503c61d746bb80c1022a067417b87b3113e1d7c6af83371af236141c0810d031208aa44fc75d1aee00c4041889f1b15357e3ff8d8105ee1ecc1a78d7503c6030408a916f0ebe5f0419b918f1b091ffe1a78d7503c6030408a989d050631e400c8d790ffe45bc45ec16921c91ffe0408d7f0eba35dc1a78d75022a0d146c2833721fe1ffc96c489f895a064c22947ad852e36241a78d75022a008c014819d01d262340738d8d094a12846c888bd1b151d760bd834f09de04b214bc403052d128e1a78d75004600a40ce84a2852f0a5cc3d44a3a50e04446c29211066e35f214bc4a3069e35d401180290eba364414b81d503c235e46c28d5f1b021b44c3e42978eba364428c834f1c5631e414b988d1aea04548cf91010ee639723aed88d069e35d40f1849130ca0d3c6ba80c1022a1eb48cf875d22dd1eb61a7889e89470d3c6ba80c1022a122c25784a9094636446c58d8d03c6020cc46916f0f5a35d272ecc93290d1eb63d68c79113f227c14b47ad8032105495f8d788f3f1e7ca02475da202000c72e434f8eba0d3c6ca83011afa) (ReplayFast.packedGroup 6 0x445e2a091172291116e45f963310b6116c2b153c78b1a613a9ddc305096e1b6a9d9c70f0a9a1caa9d7d84700294e5e3588e70a70f100c2174f7d8da23df29b7c6d106f14d3633d93c6a5b3156497f52d59f221ca47ba52cb8d564d62900c20d24014afe2b88532a563166c2e54d798d3235e2953c2110a7a516a952c70725331ac450395949faf1bf47eb4a1f8eaa168c50f9324916722cc38b51258b4644922b2c4d926de1594097948e8cd71c44201866aa52b1ac485b52918b2258c253fc6fd14fd4a363078fa90da549ee201871109c614b2933c13526a1498e34d93aaa4c3168cc0f5235a6165f2c98752278d62488630796bea42b0d5434d87f4a4230d4cbbc520b86a61fd286ed0dd11c54806a9e94352be947c634795c2a3df1abc3588c649b7b36f469951eb8d622aaa8f4c7110a654766348869f1675472630b93d2a33707640eb84da830f17240c350c386aa023c2ca90c3057535ee1878d7a9f4b1c3c7d286f6a31f1a84c1751858d2e1abcacb93f09ce34ecc3694d999ce236646ce47dd8b0e1f728bfd6c720c5437630090dd0c0945ee30d965aa2cf14cc090957ea2b75ee413d82ff068d44367a98ecb02ce341a87fd7b9068e0d3417f81f106d143961a093b69ea3183c6b54f499ea23d24872853d21fe19f452850ff8a7a43fc1a08a470cf6443452950ff8cf614f487f8a52a21b291438386b1140e51fa87fc697065a093468e88792dfd43967a48f510a7219f433d8b5116a6183c34b87070d62281c36a9595113a16b42d888870e1e2d34a0e84eb30393f462c78ab69f0f41445a64f518b9a3d44779853d1f0d3ea644e88872d7d3e1e18a91c3148d3d4618a8b3123863d262e68ef282ef018402f81769e8f150438d488d8d5e2232782c48f02ad3be60ea82169dbb05bc9334c238ea6308a75fc3db2fd5353e1aa8353166935366a784591a993a0e7838f049ce302346cc8ebf05623b7200ec01d005e053272ec0d1252938fe0a2813f233938be08080b09c57466c9f84df98d5e590a464c49b0ba60fc4c108542827b13e409e445b88ae116c46440b7816e531a6f8c16f2106459c9334dd380ae014c0e64dcb878256b26d4c1252b7536563c49203068d364e98b825f0ccd364609181949b1f372c22e8f869b1b0144af64d8b8246079c0ca4d898202361e02880ac9b0b302c3508b609b071774abd85629b03160c2d88e710ac935fe6bf8d8119c20a047a84d81850a09fc66f4d7f9e9233741418f469afb00bc00d82649af71a6c35894ed2a2935e625e86d29aef405c7e982811ae535c66b88f4f1fa217547e54d719aee35c41408f5d0baa40526b8ccef0baa35c26bbd421201d35d638b831523b135ae1e094ce9abf186c33c97069ab71cfc2444d3b84ba34860a283309a33081c9ff4cbf8e3605d43d388b69947100ca0f4c93a70e1b5253fc59314fd323e2018c798a9e14ba53fc1351fad29ee5b484bd169522f6c089812854f022c2558d20818f031c6fc8dd3054e37c211ac4cd0469229e3689056913f34ec44f8e2f02e232fa44fc16b02ca328a416ca7b14fe14ec54347ff9ad635bc3a38d468fc3079c11647df98ce4d323eec43b26be159a3d9c6970c1e1b4c9e6862a8f5f3be4c3447ad89c65dd23d0c13f26d11e461aa86a1011e1654afe46698d1e5b2a333c6a50c8d199637886f32229128e0c484a28cc3046c8f4465b877610e496244c986ba5ac2254c3512c81128e00d813f2dc5120e0a5965706610fe612b965c867f09740a583308607598435942e5b07a164c2c78c30852b1a9c00a4293ada2530461842458e7e1cf423f8487020a02aa11fc6fd230908f635393ae83df12440f28828833b048cbc140c7818e40741568fb6818f0ac41558fa880331cfc0e7401181f64a92006c4731d050016002801918f200346be82df05d60b941408d811b0a35fc6bd8d8306f604aa006c005018e00346c282e1048a3602006c005018e08f2002c1ef000a00446c4800d01a603440ce88a71b2a364c32f90e083df00140f78d7d003245ea0f7c00d003231e40f78d7b310a00446c48491092636446ca8669067d004600c848f093a126c6c68d95002236420f7c23f001a034413b8d931c7e1984c4b8d88800b07bc0028d7d047b128c6ba800d01d2034400c8c7904f645746bd82851b02364c088810d0cce36346bc81571b1100160f784a31aea0034074801918f2017c1418d81021a35e40b381d5052620a43b6823d000a45ba149c08100fe620211ec00d01d2006403a8c7883df128c6ba800d01d2006463c805f1b0a078411e8d81021a35e40b382931afa0cdc1408d9303de35ea149c23d1b023614122c01918f2456c6bd803b001a128c6ba810d1af2059c0888d8d03c203a402f97b91afe4eec3b887dc847b006463c8285050608f46bd823f1af908f600680d1003231e4141989283df07bc414917f0eda001403a41ef801a128c6ba80e9003231e4040800b1afe0554a7391011b0e1dcc649412b857a0c82006c12b001a35f400c882c805315ac0ca400d803231e4095802905b60be46bf82851af608fc0f78d8d0102035c035800d1b260a4c6c48245047a19949bc42938cce1ecc19f8d90848b361c00c8c790256364c01482851af607bc6c683ef073610bca88801918f2017c325865b07e65a848c583031ae907be01483011b2a))) (q (ReplayFast.packedGroup 6 0xd0a821d34f207b0d0c102503b891e0fc2225c55d08953c2e036806b00ce344c24d8d0a9ccf01b403486e728d616b49654e6180d2019cbc88cb502ca32626dec149300d2496036806b00d2249476a4d2980d6019cb8749718cfe340a356c7030d1e1ab445948df81521a9c16c4783a9660dda3afd16b28510bae34e93d284271a743078e66840b25c41758205123223ec109859f0aaa4a14b2b8673309623dc1dd903b1215084e175820511f623cc359854b296e1b9c0a485ad11de4804473420585d625c448c82eb11e60814109835d11dd084e359854f1a510816102853b0b9a23cc17580db019a01ac0348067046623bc7588f5319c642bc19b93b51171081629d88f305d6084c10288ef215e22bc456884321661fc48d982eb11de162c47980dd01b601b403384fd0dda0da4a9e95b70b660d748898d3305da1e0c82e472383b2085a327c06d00d6193c83842eb91e6037406d806900ce3c2c82182eb1cc225d2175d04300ce01a4175912300463c2c00b8153029a04bc3d7853911e6136c1ac872306ba4c9c4bc42eb80ce410c47980690f5e153c359821119c6162c29c912302a604bc98f85e301ee3ac40f18d37093601ac88680dd01b60da46de82eb066e237c38d875f115e210c81e5123a08601a4033806b221a25c447980dd01b6448c35982111d6226341b483371b794ed6407828306ed448e821806900ce153c3d7504381b6033411582330b463c2c03680670a9e1b9c95185f1085e10d43a1863925ba611c8914f0b81b6033403480671e1608cc11585550292227a785c06900ce152c3d74d3580d2019c69a4e6186d20d746de4d299a521b9a4d5d5b7134f23543b3970892e3253c33d80dd01be1b2c0668325134e260c35889712061269e47980dd01b60da4066832506ba0c5481449a18b3e549a4ccc0f704d926560358069301924963268f0a91e7037c06e806d00d2008c00b89a10d66410ca33854b11e626544d585ad0b62266427585370e22269c36586b1195224940a68209026a39824d5c9a1208614e42a989aaa08701b403486e728d616b4a2193b5208526862a789a0ae1f09fc4d8c2851a2126ae4d887010e2a22b485996ab1355268603680690dce51ac2d693b513625cec3a891d30cfa269c95289a0a76b4b2cad489a6a59701b403592cb2b99088e11193b498df0164b8745598cfa0f7c2ac872b0e7a1cfc63758078b4e144288ac6f10de6156488a5805a7e24e269c48bbeaab7021caad57f78eaa1812bfacc4b0b62315abf5cf950bb24272136d85d001e09b27bfc1d503c23dfa6d9c07d010636cabedd895233d03062ea80c0919b1abc4664f8baf720d1a6c7cd8f1f154efe37d86fd186d472e2468459098a472c04a518d810201f40418deaa0f715542cf8510a0f342b42874f8d87363d8a454c8a91f193df662b8c6327d6312a703d07920f6381ca69907c9ec7019424e918c88d711ac9df4f118dee13ce27984f100693c1e7be8f629d073c1c7418da508c23c4296dc03f03464b6a0aac1d502d20552beccf971f1219347ae57d18b2e1d44275870f0b7a422e8458530af9b182c0f68600af871d44ab757c19a5e1b446b44f5982d63d62a47d48f0c0d5e4e256844caef3064c279812c919f01fc46740c1891a03ec0609228a16b42bc85a95b69d7707640f18ebaaeb35d64bbc8f90af0701840318ed8aef31744850577580ce012cc0357598ba64282b9ec4eb0a6157e6afc85930b222bc2849d09320295cc61e69484a207440ca14572b81020b748c85213a8ba484ca7155e78b220f04af38d6aae375c6c60c86a116dd5c6e34f869d16950ae615c8b6f0d2a318ab86c6990ff95c1e38385b10e995c0637d972aadff12f436d56d18a7651caa36c67928d95b2e30b96bead8f32940b58e30ad435e440b7969582d23252845c60503d2422ab30d4712e1959763e2879d2851595e27188e2a117422c1158604abef163cafb560b8e06582ab19c20d2be958c63588d78ac5f397cafeca031d752b5e56b85930b162b6aaf6c53f2eb1576e6158691185d571e32384090c85571634b868f154d570e34b8a8085cf0bac1738fd4ab774b7c16853f5a7ea2f9c5868207154150d60e99434ab5b1a6cb8052358b3248d2948c69d252139062c28e40a3931c1c8e440b7807a02daacbc68f2fdd55ee3819792aae31a5cbf3556981025fd2951c1ed254516fe2cb85be81b300bc06c532b8d464caa1b6c62706d90ace31382b2a8bb1254a2e515588ae4552930c75524c144ae353912aa2770b0c89d529782224a5aab1c0f52fed550607597ccaa5f12b48ff552382ca5a52a82c06b2a5d4d562a59354a9e31d44ab8530f8b324c3a6c4c1bf1b11362e0da8d8aa9db01f4be154e7820a606227bc69109ed53562759522a9831a44ab148a58d222292526c6911499459634791649c8b1a6c72254bb8d425cc2a49c06129a9036600d80d89cf71a6c73d548f8b2e576aa43c1652e3552162cd962e8cb3168432c531b8b1a4c6aa2dc5cd2e7950fe34895c4a3bf16148ef409b813655a289fc057227d50d60769844a853076cbec542185565f6aa0fc1f1270900a60f98123037a00a21c1c3830e85507617e9300a3a305a48e8540d8b421a8c26683db08fd5016214842328bd4ffe17f827aa7eb4fd4104821115c14fd6ae38a76a7a716341e0853b3009) (q (ReplayFast.packedGroup 6 0x4ddc88c97a9041e055c9be944882af01b4035806900ce055a484ca230e0201b4035806900ce272c4f5858b141a09bc35f9119041e055e76b900302ae344a33acf47115a1fc445a88830fb222bc42187010b62272c2c5856313d609bc33a84fd0dd21bb4b5f86c98e8e0cea33ac06b00d204bc198824d0512058c0b68eac8ac7037c06e806d00d61c4436486748a27277428985b1195227da289c98d0e1238ec0978ca913ee4df442090b3224e1d34b2896e489f7008432780df01b6172c2898027031a4e6c1a69327039654ec1d2c37f0e850c8e1918363ab2640ec1d284fa8647009c1b5806d00d601a403383231c660d8c66243238e0a009c1b580dd019a0cac2b192ab0d1a3b7c19182a506ad1e6e48c88fb11de1ab685788af10861ab409796d111fe32a42d693328d5b42bc4578855039205ec8ef943311fd193e010806900ce1b9c2d694430e221ab43d7891911f6242c482864e8d5b008437394430e221bfc2d686b300da01ac03386ad123223ec477890b285e162c48284db14460d7c35f8361124a4004688899922311ab601086b30d5a150429e89dc8d5b008437394430e2216b4479889f131a56a44c144ffa8ee2462258c32b24da5da2010c4b1131a008449084ff13021a5c01382270eaa5d2c4c344ff804e089c2d1875501ba033400b80250e861a943518323129602bc4c382a3072e0c3cbb486ad0656260c33c80c6804312c43cd898d11de00844c0825f1211008625880270f3623bc4c687550d2e13fc3a186a712e6261c308893712ea1554010974a926f14fc09a95e689ff165c2cf85a112f225d44b984d90a7e04d41e084fe9213009c3aa86a50e8651b42cb859f130625e44ba87032af11e6e3cd84b1004e1d543a185970b3e26344a588ef12f225d434d83550a7e136453f479b8f3612c448484b111de04d44ba85550041242606e80cd064624240358067002e009467b969f0c760992484c1fb0d1a005c066819701560374191898d129623bc37c8355121225cc2ca95fe9213252c3a0868d004e03740348067002e009492a86a3130e0a8c6408d99130205ac864479b8d1a12c401387550cb2252c1aa898d12e618e638093a08ac701b403580671f3e52a47ef44b18a9e51ec258891920e24d62258c54f0f3616b4013875500da01a44848639096251ac2de893713ee277438484d9133a196421889c50e92234442a8563087628a24cec06d00d61aac35895cd144124de29f95a91cce2742258c639121212c401387550b3e182ca8e806900ce106c970832b133a05cc0b48cce8c731e6c01384b1019a089c2f785e721be0084033806d086a10bc31c80270046005c012814d25ba1a9c92a833092131e6c01384b101ba0334036806b00d2019c44f88f3044e17bc86f8435085e18e433f946b234e5732479c06b00d2019c71c832b1afe5f746948ec6913f009c0348067070e0deca268e390656514466583371a8d1e6e2a786e68963153c258879b0dce16b4ad48e6712151e6e013806900ce008c00b889f0f5e089c0a680218b3e009c3aa80dd01b601b4033802127fa612c33985ef304512c6013875501ba036c03480670046005c0108919113e1ebc113814d0b3e4ff4c25944b0ce616b450c86ff2532288218fc7bd03650c2649b8908840b0c54c15415b8b324db2013c205063e009c3948342804f009c10288f301ba01a4033815b06120cac71c91cd062a01a40338d2d06275d0473f430982b6019c1848d011a5250ac696430986120a0ca158ec08613056c01380dd00d651347d191cd1a523f8a0adc02701ba39847cc91cd02b63b04141828519e1056e06e8e611f324734035806900ce056c65e94c91971056e06e8e6101b63e6464d91cd019a08ac0df81b5032e324401388f300da01ac033805d02b634146858cd5190633c4189830900fe076c91d87771052123c78585ef28a9056e06e8e6101b63e6464d91cd019a08ac0da8197040a019c67a827f19b2056c19b80071a49056e08d81db00ce01b4693815b09621e6c67e87ab03021574ada4cf581ba39847cc91cd11e6019c18a8cf49937009c06e806900ce38a471391cd1ed609fc64d4e2782e205ac1408e269f333984013820501ba01a419591cd1f323dac716c17102d638b27b5c06900ce3282730c027040a01a40338f6b06565a847304f6ba856009c035806900ce33ae6bf97dd02e605a4763827f1971324601388f301b6033403580670d6608cc1088ceb1cc23244a158d7e99d723cc01386b30422036c066823300d2019c6758e39289a32441408f4c9d933384757816b1ed53b06013806b1d8205ac7da82811fc53b0603580691d820a047644f99862a23ca698c06900ce57f2648c32b04092676035806712233d3c67782811eb91a06a0d81a319210c7e102806b00ce037406683251a060cac479831500ce0374066832500d66154013806900ce34bc0b18eec804f23cc06f80dd019a01ac0338027002e00948218909063e0c944ce8d03049a099416286a71222113418a9639208e1a0480e499d91e640f418a867b01ba03341929043121201ac033949b12221abcb1c8fe7050234c218fd03d2086242447980dd019a01ac0338017004a2674475831f04ca0c341288d031f3219eca17499da08640f42a9899d28ae51143a885ed21824b72838c6af1221410e1029043288a) (ReplayFast.packedGroup 6 0x5c0a681bd069101ce35980df01b601cc47f85cb0dce152cb9188fa80e71c042c086b30b32166c47d88f7120a12f488c406b80ba1c0437c802500421acc01180170b5a16c4039806b11fe1b9c2cc859b0b3a14e447d88f7029a239c38a8331115e463c4759291295501ce0108025004e036c066822d03724d92035c0210d6600947a388b710e222bc42185410b5a160439f80cd00da01a401180170dce152c039859b09d616740568537029a1c44198824d026601ac4ba8921060603744b9406b9e8e22d43ec802704de0a1c14483052a923d1c45687f10a8201ac8ab86ab09f60ce421281630ac504ce00b80cd015a27444de893b0412037609a85e3275a0012039c5ad0dce152ca4085410b6201ca02ec02500421acc011801700ba16b42d886e7290214e42a5832f029a16740e088ff00e719d44bc405d8e0200942c0873f00421acc013805d00e60e4c1ac84fe80e71acc06d80cd03f608b450685a711f501762a08f4709b622dc1ac887114220e4a012c02500ba152cc2586730cfd017601280210a96037c066806d00ce10cc21a83d909a900960a980210d66036c066806d00d2019c0118017052a1b9ca40822d029a14e4198832f049a01cc02e802501ba0c0c184891911ce23ec38290af026622d43ec8323084a0a246aa8cc903fe163c88c41ff83b2126c0ff432380d6019ca4b942f1a290c26035806900ce08240b08cb9199209bc212949712750c0e490820911dd0376373806719d2109467740258046005c0a6806d00d601a403380dd19da339c65a8cdf0922523408b81ff004a248409a8974804b01ac0338cdf00d232d40368ce7004e005c012833704de33941fb837f06f6209c3a1941b19c2526431d8c7f059e09920ffc8ef04de5f6a06ec06d00d601a403385d501f638ec6ac8ccd1a26236c477848f03aa045c135916e80bb01cc0a9829500da01a43738023002e053419783310a7200843598039064603dc02e85d502da175c48c88e711f623bc03a81ff215e1db4457881d0f32210cb8e83631e1901760a982950046005c0a68331065e01cc19180cd0042036c116806b00ba0e3c7ad405d82a60a5403486e7004e008c00b814d06620cbc039832301ee093429c80cd0042036c116948101ba0a0c2b2805d02c60c0c757405d8072017448c88db11ce23ec477942f00ea1c6c09982690cf21db44578759061221e41df86130c5d0e3e036806b00d23ab47aa81e3022e058c8cf910127bd0c8e066802101b608b4a4086e706460e3c01380dd019a0a0c2b2842506063da22b2d4971a6250ba1c7c06b1eae10947ae432380721b9c29c948100da01a401086b300d603cc0b6891911ce23bc03a858f03fe1c143b68771223220743cc971d06461594768841909364a04767432391de236c036806900ba50bc13594972322109424d8f0880e7054c14a80690dce008c00b814d065e0cc4066802101b608b4359806b00ce0c8c1c7856300e60a0c388942f1c7616bc2ea94308b5f009c06e80cd060639322b1ce6d1c961754734438f993232bc2ea8caa8647009c06e80cd00d6019c2129855060747f4955407380421acc03680690a6e13ac49784d70dce008c00b814d0a72033406d822d29020c0c20f83231c7601cc038838f11ca25144c689f7041209ac13485af1caa3894729839b02a10e3e275892f09ae1c6c457884309fa16c44e5432392321da447d430380da01ac72f897d0ce2511a14ac02101be036c2e585ad02a61acc066806b00d2008c00b822d029a193c29c8295128a24644ee898d0606082409a8709285a26fa14ac023002e053419785ad00ba0a5447388dd125624842c58705215e136c5119119141a22bc1ac836106be124c07d88430f161e344148801104e0c8a14ac023002e053419885ad0b1e445c01385ad004623bc38484db0e3644641ac88b7096e0d241a388712a86529c14a83950e7a52b481f88f6852b037401288c082a700840a9829503f61acc2b185ad12ea0e3c4c645638d6632a44ba898d2e4625e214ac15303f6008435987090d5a0a544ee858b0a7a158c65489f70b6213644df96511b01158e38486b301be036c2d685cb265a26fa14ac0210d66054c0fd86ad21aa150445688b7216621c42b18709004e07ec35980df01b601ac03485ad0b9628342ee874d0bc2288c0c6858d06b24d944da86d1052a4abc9e2456380421acc0a981fb0d5a150486a88b710e24ddc45a8883195252042b189eb04de47244f846ad8e12246447d8a0d0b5a16c465488fe871f1c04506420f897e45da101c26f2675055e44f88f282a7193c29c815704062634477897502a61c04097871912f2083c1ac96f109b5083e013838f060a47c44c3420382ae008432785390d66080c48c86ad11f5080e01380dd019a01ac03382032d3e3eec4ca91fd0705080e034806b00ce4434134826f04d634dc29c819700421acc06f80db00ba107c2128d35284a0e6ca81848f103e462c3bc92770f36083c10185d523223bec47293330b951e6e0a9806900ce3ac46718dc300e601c40dd94931e51159603580691dae175476944fb80da01ac03480671a2a3b640b397d882af0084359864f0a721e6c27d85131e8e22bc421885502ae25d42b28ca912f115962c585b10ac9055e7a388b710e222bc4218701290232a433a8e3b14464b2c09789090b06)))) (q (q (ReplayFast.packedGroup 6 0x26612e809905b13c9621a843707fa0fb26d5c343284d063e0c7834882bb13bc0ae818f0259321637a85368f871f0c6d58c851e49364e7bc8d92a0f3298429f8b969ab313649bf4d279a4e35646065075abbe5f2c219507197a614fc53a506d96220d545b54d939b262bda783d85315f138a67148f0715b941ae8358abf06a22b7a835c35306aa2ce2821cbad0a762e6a81ec1932cd526764ce832c9bfb61ac6fe503babbe14ba81cc5a720071c44201854b09c6459c9705001a0022e2c2c88b96a00316342c58b868317061c275818b2ced3f9e01884ed2afd3f7e03683309f3301b41974f119e22163c2ca8b8a9f0329742c98a309d9f3b3c5cb858f158d3de62c9859115d53daeaee832c9eb74764b118bec9eab015c01a4f4d8a7e2bd27a3c93726c93ca607082a31e5119c6388840328d619c2794c367068d18c637486309e232b142c68aca9e1b5a0c5864ca38e22328a689d83b1a2630aa285c55525fd13a62d3814907ae4c2428584e90ac53c2e2ca858917113c26580858715d53c1e1aa8b369df716246024ef78e021d2a76cc35d12c93b5e89291e12ed13b4607083672bb93b3e2c9961a9d8f089c00a466d91ee19b2760c9810c053ac6a2d96450b0a2d62179c27d05e53abeacf814c9d57227cbb94e7f89fe1422736c6a525d9399e3478699183538967128c0f0b2230b2730d1cf0c16134c4654e5f8a9e4af42df844c9cab1a94b374e3b8c3a38ea485c6a51215394e1908d0285e709dc17982d29c9b034407284d49c97153cb694e3faf7a081c1068a9e9c77187c6984e33ac063054b538c169c530d441a98abc9c4f16445764e258b1616345fe4e01a3ba317a6ffc35503591e4614687909bfb2a7429d8a8c9b870f3c3734da98d3a3de26ccc7410aed364e2ca8bfa9abb152c1ff95749ab31644615418789d6061a6aac4e50ded354e1a998409a63052c6984d399dee059c69c4d4d80da073a69bc7010b0616c488c492b8a2624ac0734d358d42430a698c143006917062cb860b0c0a17042894d298d325df2693c58d0b162fea68ac0a70911344ec1d8593161134161a9900699eb0d548034cf191f6596a677c4ed11e533b645690b3115e458c6fc8ce7a6c62592670c1230299229e453909c99bb089c2d187550e0200843058359096e27ac182877e99b308249e34cd584123dea666c89f13d533163578d78995f1d341a34c9b8a7e499a648c18d264e0374644c1f91e7d28a6271859f145132061dd8c7f8a92595a514d0190a924372510c59725d9287e1aa964094331c44508c5bd2e7928362d0860a93ef02a42d481ca93e305242d3936693d71d548d649dd862a599a4e8c6af03812416113939d120a4982010c02128ed0c262d4830893973c046a381671f01271637d9272937b1a7cb7349b58b1e47024cec937221d214e4298568933321dc4339642932b138c479498d8e820b624c3cf071ee9143e287833109d2139c12e82570069260e06890e69303034c071822a92fb3b1c4be8f4d02d63aaa4becec719b925e64bc897d08b2115c6fe497da0d611846ff4027804e357422b8461191525e6700907508ba41b24bad3810c1525ce9dd945e92970c1446f494583e25b0a49dc01d066124de0ca8d91235524be01b9038925708a430540b1820602c23edc2512a2a0c343ed4017802e41e2492c0172ab5248600b8f1089e7005c2794919802e44fa485c0172cc1242600b941e920b005c50f48ff802e364a153c017054d23ee00b8da891ef005c8ce48f3802e4f82477c0171c7d23ae00b918091cf005c9bc48e5802e557a470c017262d237600b985691b7005cac248c1802e5f12451c0172ed5227e00b977e9043005cbd14801802e5c4a3d9c0172ebd1e6e00b94d48f1b005cb7d4769802e5cba3a6c01725111b9e00b96728263005c09846b3802e56f2356c01727b119d600b93ec8ce7005c410464f802e354a2f0c0172709177600b92e48baf005c98645af802e48922b5c01721f1159600b92868ac7005c86b40e7802e039a289c017217100d600b803489ff005c85644fba2c622121e9c31507270d4c1038378871f43a41b643638922131219cc6a712790bae2c883c105d61b8c37293b1299d0c8e9489328861302a496281cd08725a3a181c5390c150a5643d86e90c5907fe35380a905ad07063b3869711c21b520abc43b300902ce05993d700a2143a0a9c0b302670144029833081bf12f41e087b281bb34ec06640db914635e2066c01726e64c8c14f84f2815b079c0da822a80e70f4c8a7406d802e0514b7c406b821a554a013cd4d1911005e01380170682009c00b87530e5d01a61cd83c680cf1a8c928405d8b5a52c2012c73f072d008e3aa9196804316b49304017804a008435980db019a01b403480670046005c02e891900d627dc2cc859b0b3a277405689c5045a05344a2853d1c72082409a80051caa397c0478425083e3964a698e5280d7017448c802500421acc01380df01b615742d885cb0dce152c0358073037207049b2832e80e7008402e89190d6616c406f80db0aba172c373854b0a2601ae06d80cd0046005c116814d1c750176012858100421acc011801700ba01ac03985411e8e136c45b835910e217740fd80dd0b3216740a68e3b0ad60d2206ec1fb0d66150406f80db0b9638ec06e85a70a0a055c18140dd8046) (q (ReplayFast.packedGroup 6 0x49cc61c49738e0a0d3c389834312e638ea7bac6a307aa521271dc32d065e443c0978149031a2f5438c8bde92e70d3c389834312e6509c4d78bed0d2e43c45ea93ab0b0a32445ef4973869e1c4c1a18973284e2fb24b9c7390e6e0d3c3828715116a1d9c45788790e260d0c8788bd525224dc45e483bb0d4e02a44b98235049a2f9c31686e928890d3e71d8f75069e092458e4f759c760d3c38983430e3622bc43c832d049a097ca378b7e9c770c548f8434f869e3ddc8ec8f7486b7097c71d434fa3b20d6c1a7871306863ddc8d98713068640ac190868f0e0a1c5445a8883115e1be411796d7215e477433c902f1ef60c3c905c209166947765f2982f167142be5598adf061e19e4817502b8b3e612a7bac249148d0d6e8ec8f7484030d6c10083769eeb3dd41a787050e2a22d4441871306863ddc19096d70a9e3dcc815830f16713dde3898dab069d3dd61a78f7100293dce33c91ad04b6542a7b8c7131b55338e46f806b03fd2a2633c97fc934b1c4c4b5434f8e0a1c54458871306861be41a78a89292e338c4d295c5147a29cc8ee920a934b47643828715116a220c457884315ba2f444d281351c82164cb6b84fd17b62fac26b9757257a1c44196832f0326502448c4ce3a92e0d3c8ec87050e2a22d4441919d2dae2faa544d1d90e0a1c5445a8883292e5b5c5f587050e2a22bc42189a50e260d0c1979481028a49ca310c7132a150d3e3828715115e21e4458871306861be4988834f2b8a338c544946f147a18849054ce3a93629ca1a7c71306864c44117949725b23dec7bb867f08561094209841f0c96338c7ba8f731ee201c41a7839b103e20541e48455215d526e544946ea62347649885499865a095c7cc5311802a1c4c1a190f10e0a1c54a4b8be317a24c44a4c8bc4a6232f8c38980a90d4e4c4426c923517b552663828715116a1d9c66254978e261c1438a88af10f25d0ca3751b3a3660cb4197966b04c633824a2c189128a3cfa68cc3531a31524e8ae8f8aa91b0a0c8144769a8be1da411e5481a1e22f44a85832f221e04bc0c6947317b551ee2c7965e92e725cc46f546799da2e62a2dcb9717365c1c5ca50ab8e0a1c5445c880f116a1d9c855545780a23382a2acb1727a62aaaa28d47f1871512e5ff858d185d4f5e9eb8a84a7c34f8458952358eae44aa857d0af116e21c4a259235278e47f2a26d39f1d823beaa25d65929f24e7aa15cf2b0d4a50aa412ce5d0bb91f2e3e58824a8575c643c65413a616297a9dec695305d4d0e27f829f282538ee9a1984d1c765282783cf0715cd23fe9f1833f11fd4b66a1595cf2aa22f8a8a8d2d922a104f6075813c819b4ef406640dda77a0372175c53b05d50e3e2d4838ea8931544be8542181d650822fcc5970bf14a0e07d92829e0b03cc78254478cf2536a651c679194544963aa912489d34e9427453358b3a4cd288ac67d22294a8e08792a281b300c406c4db380fe36ca9dfc6f9277d51162c595c091831d3446053118b164c42410d76d1041372e34e8dca9b07160c6c1544380c25c928a8c5a522a14a7e3479598827b010c94f4045808a04f2a19c0f929b900460ec80108bf31cf42fc49cf8b0e273a941c48f250550be34b978e827305c409c48ff9e5623fa472d6c111c950b634b868f17694bde0ff92f7258950ae56e8a3d04222c22a12c35516a9507e5a8835117a14ff65198355148d353e6a78adaa7db4fb459d835515c14fb61a8835315814f86577832315f54f661e682349913053401881232fd2322447253d795de2e449e9c2072be9062e95e95df03154eee02c83eca76b46e44e888b4a7631c4420184e30a9655fa9d6d31727514e16ba9832f028626529bfc1631e3942d6617858f15f542ae1ae90b521562b0468c8a54a6f31abca60536da6da164c2c28ac8a6db2e542c48ac6a69f58f49a74f43a73e2eaa45dcf431d4a3e4c45d8d6ca6cf591c2c594dea6c75c7c615534fad0a30ba999c6af11362344bc686d4a65333b45ea50b5acce1b4485a532395a2164c5ce531fa63e2c142c38aeea63f16242ca8c089e1b5a0c786859518214c5e1f083cf1a6213fca7b530d88061c4427191670a194b962199275a4ea10b296ed22d30514b2e11385a32ed2048c0e5529997020d4c567430987760c22944cb0906aa2d8a943cb5106aa2bda93dc1bb05a149ce1a1950b065e095c6785267a8e64ddc0bf91dea4ab580437b4cf191de33c291acbc506a62baa912ca3d06aa29428fecb0906a62f8a310ca9d0b1e28f21fecaa72e1629ca1dcc62107fa0f3427883b8a2af153c8ab51dd951a164c51e51d98d5e42d28d9c25b127546b665196e929b540ee960903a9daf1ab447f409d8aaa169c0a4896b261241ec3aa82272ed23b5c3a1809d2151062e2de818a864f0b24193519d8b3e400a6aac8f71aa93b062de92bd246a3b0422651978a9649ea8c0c4d7029e45ae38891ba9e13098c6af4efb9e12165477d515789d644fe2de960c888b166c353848908fe029c05084450e9a239283cd0790a76150452e4f078b062ba2713cf0730a6389a891d12315f6164457751238b2616545ff50f9a9b6328c18091a8a1cf5aa458050dd8412178a86bd82501cd435651e859515014326531835d14e5430e778816b1a6542e62a5850ca15b0d1cbf08368a13b062401a4f7986920d1c0c2978501cd) (ReplayFast.packedGroup 6 0x1c429c82690f5a296c34989a514620d4c31c42698402062c52c80710a72298c4d28a3106a61c043488d0d23820eec2c494128317080403885390a7e062c1348b7920f21a3c563835327564db42de84eb2c1a13045cd4269831601c42a082010a7209a4135902b0f5a2b2c7888b8b06a60f7c349930d23821c0c5d6426ba0562df2134c18b00e21504100853904d209ac63f83bb0df24a1438087171a1a22bc5668d53171909ae5d58acb04d61a441a985812e0247041dd8703261a2eb2134cb7d16fe31fc942919d07760f3c5bb96b31d82055c5bd418b80e214fc100871304d2269483c834f07a61a3c8dc88b10df24eac2608b9b0e225a440c58b872efa2e52260d1b9115a42cc45791630d724f74b1a90b70872157c95e95d887a70d446d58b20869f08048dc870128cd09ae5d5869120065474a4e8bac84d32de48fa870107760f7c6868b7e84031c141e982010e2609a45238695237222bc456916321665a9c53a8f7313b9080626080710a7e0804134870516621a5438b88af115a458c859826b0e265a9c7b98bd284d71c14598876b17a1080613480710a72080413589a5069e285c3d689f1273e1604c2549f18d2a1a4c524434f934a09ac10082690e0a01c45238a3327fa1a5429c87ad274229aa135c20104d21c140388539069e1c5c45788ad10f242cc27189f1142609ac8a74a13942e1c14b018a13273d285e1a98351145d284e38b88b1115e1be486a8d0d07764c2c50998410b1229f2509ca392efa28d21a7c201069d27769778a72840309a403885410402277481585390f5a5b641ef984b23ea16049cf835306a22aea4eec20100e21504134870520562cd4c2586950b02169c6a791c0840301c413487050a721c4c37c8717115e21e44b5820118fe0eec9f88e2918fe4a141e796031d823bec43942018e2601c44b582010a8209a4942960313ba38a4b2c8f4293bb1c1438b88af1a1a0eeca8e858109524e7c1a98aba840301c42a082690e0a14e438986f90e2e22bc456887922c642cc4ee896b040231fc1dd93f11c526104942919d1c65277694291351786353cc208ada84d33dc413449af8782055a134c26909831c141e943fd8d4e2742134c269069f1c145398ced0e2d09ae1dd93f107f909a67b8807104d21c1438b88b9101e130429f826b27a61c4c1a78af684d31304038853f04d22f42260c7131b561c144d787171172203c9e987050e2e22bc43c8071098209ac29c89dd18fe4a141dd83cf2bd24fc4a26434f8d220d3a4eec7050e2e22b485988af22c621e4260859f04d61cdc63f900307764fc4b538b10935f12ec382826b0982080438b88af10f21be44d7984118fe4a141dd93f1178926be38b88ad216622bc8b188790b3e1cdc63f900307764fc4b538bea8403080456e44c180e2150429f826b09822f3c29f854115ea25ce1a9820706ba4712260c0710a8209ac25d870509824a14af7939f0b025964b32951c89831c4c39b834f23f912ee12f83df11fd09ae382826b07a71c5c45690b31db10d3e3089743219509ae038834f0e2625ac5368705237222bc45a916311060f4c1358a7287a71a443088d0d21960f041dd824d25ee29aa1a7c71300e225ac382853f0e2e22d4441826917a209ae54496d720e109a638293290e2d08066408d0c80e31c4c1a1834f00e22e0c533871b115e22e4421880f04022cac18696b107260d6456890f1173a0cbc993812f28e62e9a100c34f00e2299c5c1871b1172203c10083d315a108061a780710e3622bc421898b0e260d0c19790f1025e2e74a398c91174d01c61a7871306861c1438a88b9101e01c453b820114aa0c34b588359065a524c7b5834706920bc496093c484030d3c0388a770e260d0c1008a4106a61c1438a88b9101e2772100c9150e0a1c54457884321e22a44196832f04be095c0978f99154e51cc9488a99150a16740c684f1088e15f2038c34f00e208049f690ab069e01c410093ed0e0a1c5445787b70e260d0c196832f00ae443c097817b02460534134902b15c24fd45f3858f035909a61a7807104024fb43828715115e1c4c1a1832f065a015c8878123029a2cec570887917da3d6c727947b077631fc5f34201840201c4382834f0e260d0cba9832d065e097c12e812f04d60534091834906b2346457d93e10e3209a4582426b8e260d0c1a7807104020cbc097832d04ba095ca49975309fe4eb438287151172203c45b87a727ea08bc65f81791ea60a0c19b837684030d3c3828715115e01c457089af10861c4c1a1832d065e097c12e8bed04022f54720929117be2f24134c59b191108061a787050e2a22bc3898343065a097c5f6825d049a21e468e938517e101c6389834300e243c44b987050e2a22e4407834f065a524c197910f025e4b040c6832104020d448da830d1dc108065aa871916bd01c63898343284e25cc38287151172203c4ee89730e260d0c39b80710b5202a41968d3b2e9e454c12b84b70ed101c63898343069e1c1438a873721e225cc39c88b9101e22d43ec8e3b142a284c60b8c35142e0c548a9832d065e080426084bb049a095c097806d1aea0a2c9a8839904d209ac03884dd22ed38ee39c87370e0a1c5445788790e260d0c71d832d065e0934097862d0dd24d4271dc34f0e0a1c544b988b50fb21c4c1a189d9065a34ec18a824d214e))) (q (q (ReplayFast.packedGroup 6 0x10dc1ff84d4a7af01440a653d38b5a22929cfc211273d301eb2685850b22301a9e2c6e3215d194e3078652a74312dc52f4b4da742164c2c48b4ca0871c0c3829042a7432adc2c28ab8a73f081c55d5397af5216cc51153898d3a1cea8d6c69d0d3e2d0a8a7d14f235a2cf29c3c6fb302d4e16b35936d1b2146b68a791aca6ff290c2c78aa2a6db038415197e09ad70f04ad78d6a98f30fec63c5363a5823cfc9a8c1f506914caeb4980291e7d3ace98090ac9d071654047951e99cb33940b9816919813396672816b1d65009e749802702c63a0a994c3cf1a61229e45390a4a62f059c78153119d223c0c0b08f84a5ef04443394efb97ea0d4c58d4cb18d5e2aba501cefb140632c2977c4d30c1549cebe6822b0c1549560a590f09cff052c73f5215a7e251a455551fd8d361a5c52851f181ca57228eec4ed2c414766ba983491ef206ec0da8112a38b183c32889d30c593f8e3578fe2a36b1abcac551b39c02317c9f58c52838b0b5c0e287429243007c019808b1242113a8d6c3531585460e8c1869d0d3e2cfa8ced83505a5460e5a886a117f52b7656e8c290b122bf28becaad2f0e2aa2861d0c320c5454e34f986e951b1bec37e8a8ca29f0d541a88ae2a23f1a6434b8c18a1e313fc9d650d58d32570a85ac58f180542be37d95d2a1574b048f38348a14f38fc53a507196ea0d5458d4fe38d6231627dad6ab2b2a316429d8c389f531c1c9cb4fa38a960f3c1fd84329f272ab461d853d18b53e0657c835516a53096a2d8c2d2ee230927bbc73f0e7a464c213842109111e6e0c283668893061c224879a9ee734fc7bd81671df90d9e1b383489ed714c420985369e870ec42994f1da85e2a42788d257065d35b6752937f1ad93c2e3618d769dc31bec7704f099d5205c46b94ebda89e0a0475e4efbac5e05b40b38e3c9d3b443c76889368d031a04c2a4e959ae60a0c80b4cefab0633bc01a4e939d3a3a5474945098a121d043234a039406333a770c2511a693b667e28fff05023522224c44901cd3b06670834c9ce33fcc0b58eca9cd716b4952439786821d4c1cb4e4184de1f0a680cf931ada059c78e427584ea45f41ca49b19362514c68082831f6926c67f189b11f450c4e72082830625390673581631da917de2fb91829c770b0c1a642ad9f36375c1568fd49c671d541b3948e9aa700c400f814c9a9f0cc4b35805919c134a609792549a330344070822c9a1b5d4c4904c89857a5bba640d38928dd310601c803700092f9e0798218979312943024bc3a3de35da5c3d7c11ae52e0e3578e7096ef428c82986d121352d06698832e95c31a9ca684add8b2616145834ad5821e13524d2c3df0cf23c24bbd96ed0e820cac4d242958d2e1bf41aa8251242a0a5453f4a7d9f5235e253bc59f0ab65cec27192e10e1e5a5c2049166802f005ca5040ab8b1a161c2ca8afe802f61341f285a50d460f5cae58053002e60c405580d3020a114c88f4a6d956e165459f4a6b94d616542c38ab894d72ad42c48b408d2b1a545e0858915a9297e43c916327e25c845df4a418b12161c5744a39961616246204a358e6a4f74b1a84392d79285e46f93db28be08f4120808900b60ea43d946cf8b7a4af427586ce94273c2c5628587159127c656585891741277685a858b0b262c324d2c25b002d25cea2585910b163042107c3bd041d18ae43c88430c561ba4280496b8b3a0634bcc4309a8e6530c0978308928b12dc9c349158112021416b490f8cf246b245cc5972eae4af42de81932bbe1814927852e8d9f577cad946958b2a161c56c46398b32612a2afd3632e3e161461f44f79b1a10da260c7b3128a00d21e9c59116850d3e07b807482b70f940ad426b853e09a61a697e11b21082e83d93170403095c19841fd8d5a199a0c5c4e52c4e4152038c071031607f4533853f0a822e745d792850b3e31fc8ce8b9130960eec5dc95e1176907f60c58705040229dc38b88ad117242cc40781fd1522082c52083530b2656dc13596668417062c100807103fa2a4429d870514ee1c5c45c880f115a42cc4878913032e0d74adb953d093e082cb3391c501f20b8c0ec9174841708040c589150e0a29dc38b88ad21661c4c1a88a551a7651fc9398aaa83fb1c140c5820114ee1c5c45c880f115a42cc48789130e2625ac520835304d21734afa95b72a7a599c0fe820b093e0b8cad2858904d71b3c9d5426994ee290438287171172203c9fa95f48403062c038853f04d208045ea897315f5080613480710a82062c100826b18fe0eec2cf87050e2e22e44079285233a612c9eb94552bc24f4c589426b8e0a1c5c45c880f27ea57d4586420183162f9c942919d0b3e31fc5e48bf130960eec100426980e2150429f818b0e0a14e437c89a517aa30bc38b88b12b560d7461394770b5a09a48e281fb0c0613346948bfe84d31c140c580710a7e26945ea8717115a42cc4ec871306a22d5469d927328a10806af08bec831701c4100818b14b209a41358a63069e28c47c0835309810d3e52e90790e2614e41a783d309831a3c9d543d38b0a164452f8a5b2eae16f4266932b036e180a1a7ca5906a236ac522426b83160804038826914ba29641358a3106a613da135c18b040201c41348a5d14b21c0430886911a1a1c5c27b90cb07760f044578351049a296c8b192f7148909a6100818b14b2) (ReplayFast.packedGroup 6 0x60bc49c8935159a5afc13786c10caa0cec1f88747104e4cf4b4691189f9f46e445687f1116a220c55e86c9164d117e8dc88b710e222b43f888b51106454c22f8aeb182a2e3460686c984de5afc364911688bf1a8422f8abd21ba2d8a719d753258e38cc29c9475224a498401084d309960d647e789eb03e62302a3ac5392ea608dc389893b065a0cc413c867f2596340c21b91fb241a134c46052cb9196012c0688ce1231d38ce11b87132a6e19fc71995132a6a0cc2719c5a3044e27aca3a835927fe012401084db2596072cc2c85ad068a38caa9bc2370e2624ec19882790cfe54d62a79010a93b2c041aa8b5aa92f08dcb01547d917a489c83c547593d64ffc68152c7aea64b1c9b8cfdf00294bc697893f31c493f7e2a7953124c2134c26585c50e9a3f7a978c87926e251a4319825116a54b1e11b83311aa6525a8a9d87122a661b28e5c0f123952f265e4860aa42f1ae49fa4cfb9f3e342c67d51eb8aaa2d0284bd39d0a2654c2848c68f2e593f3e11385a327c93ee6a3e8cc49f6b106c20f86009e5730846628c269b3355acad18b168f970d545a146358b2a119a303c1f301cd09567dc8fe904fe40a211bc6071e561884984942b0eba199c0388a8926d2107c204841b0e02449438b88ad216608dc7da85ad215614ba11bc6070c4250ac795875d00e2199ca138a89083e108c35282370b3a4aacaaf42378c424c243038f2b0eba199c1dd807115120f6c9b4812f2856107c20d91250e021c5c45788430f421ab421186c3046e102435282a50c4e3adcb158503236a3f3c84b90911ade288c01d82550746126c3e583f08c43181c3528f2b0c4223fc33394270c921bd4378861b066218d485591b9115a42cc7b88d9923d6019c90b8f6aa3d714e48dc88ad216642ac8f585ab2e7a485e2d68fb4a3d714e48558a2104d20a748c780291ed5463e1a4936506ce0d64289953728ed366630386a50c4223fca138667066218d47b890ab0c921bc437a8d989ee34aac1d282d928ae0d226cccf6b0b5a00a499784da8c6b3dc430346218c0e1a941dd862109762a24a1383e307b60f44198812f029a3384092812106924d94aba835906f60e9416c92df24d6034c22686350a7246e4a3b90b71b3222bc2d691b51086180c2bf853b25e2485a6ccc61b2aea18d429c94770b5a43d231ac71b115e210c28191b5216d181e31a97530eba366432286790c0d3f7e46089ea8c0f18d498497530eba366432286470e7a1d047ef83310c0e14fc8c7824923d627fa8c7ca53092e29527efc0152ea618843cd8fdf0b5a136c1ac89eb241a230408895309fbf498421295248c0f00548da9359216e16b41ac8349036a181c21286049b3318d400a854f0c6a0cc409f97530c421e6c35680150b461d5411391251682134c2658d4f854232ba3aec61d0c3e3f7a379c6b1116518d619895a9127642ac6a794132cd6338402886350d4654fc75f859b09121094207946a8c6b0cb431095a91276353c3ae91b9116e21c445690b3066259ac6708d5f04f2012ca0990ab1a061bcc31a8a211b3216b49ac8fb50d5e1ac45558c5922922c5a379d5a90c42353c198893b2cd633846af967d2aea4eac6a99413258e09e402586470e8213ac72f86f70de614fc29d94748de746e445786f32a6a0d1c1ac90b70df2568c3578c1b162e2dc48c78c588ebb5abc3ae52c79f0246d44ff949c9b331bc437a8f6b0a6e1924aef8d989cbf1d5472f46f38de64b1c2bb851b0a4e26c471a842e9a9f24ec6a755a986625d4c9f1814b11c20f7c32387413095566634e869f163d562e2d891169173153c45c5585aec23ee2abace27092e448a83fc0cf20fd557e169827d1361556e359848889ef01e427b555380f210a42405551a39e10d2aa4c07923620b42a9fc6a32ad9549e3478b12aa0701e491582d4a9bf0eb4a4b4e4d9c9a4aa2027c04f21de5efaa41ca9b08762a1aa3acaa1153e520c5304d0b9f3e51d4685544d91ca0f34a2654dd86a657daa42c3152909536e60c8c4b0876318a3e9c3510fa50ad618782b491671a6c4594999933251baa6ad66b26da24daa67c34d2fc224da789c2431e2553266e996e284034e940a4850f07c20f3c1008034a96f16342c58b3e864f014c19354b3aa2a3bcaa54d4a9175552ae6168323181d52a65cb83231715529e6be93e2a94330bc25e8bfea93b2d54a418b2089d3152c2745043a086597aa4dcc492af22a9a821d0432381525e9dd986306613d36948886b278d28de51b85411e99523e21d84faa90b0c3c59e53758d321a5c5e252fba5f62c1c2c38af0a5f716542c48c0aa15f4bec985932926e92e4612890ae85d72ed45ce8baf05d62e4227dd53f09f65b5aa41d22f2c325b5aa40d511065951fe18d83871683144c30542138782084a0adc32d04ae2d0200bc15b002d0f5e2cf83d6a8cf473cc145011a0223f34bad827f2362414aa2dcc57162a08345f752efa39e4bbc87648b3861e22caa2acb0106462b9a06dc0db278d478e18a91e2a8a730c41e08c12932b052c4ca5451a7c64ec2a27cb1b0b1e3172a26c6a72ea60d1c472985f053a1acca42544b8d1e520aa22cc3d0b262c6aa1ecb150b1e315a8d9d1b3188d50c658c85951839487637d921ca82700749c253fda86250f2440c3c111014fb609a8c28a7c330dc29e8c569b1b36246c6860aa7bb)) (q (ReplayFast.packedGroup 6 0x1afc28d807900960b640a687412fd11afe80891af0cfd0e7e127839f060a08dca7c8701065a0cc41c3837b06920d1c16092ed00521dfc25b854f0c050e7e3aa824f06621afc2cf8555073d1b06a398c088d7f093c19886c9065a1afc3a086c08d930b44a2b834c8d835d4c3aa829d1172153c32a8605168207e41ca46bf86625d4c19682d305b20a740288ce10a9e463a2f1c13f0661137e13e897081bb46e445a8883046e037426f8b8d0bc6514460a96d7182d178e11b8c0d17f614ec69391b9115e458c4218331025e305ca7c84fd0d5e1ba436093610d09137e06e85e3261246e445a8767110608dca7c86c909be514435f8541154e125c55246bf97563154b6b8c5289bf46e445b8871115a42cc45a8767115e458c26f96a7198a514462945e381ba093c35f8197046e349c8dc88ad216622d43b388af22c6210c152836b2ea601746fe94f92cbe1fdc3d88719198a5a9c61585e323651c6645b8871115e21544218c55186a499c62446bf846e349c8dc88b50ece0cc4a7c86bf0d932c246628b128d7f37f48dc88b710e2137c360834919c2014435f83052e591b066fe83592ad51afe6fe812f237222d43b388af22c6210c168828d198a565c9f48c2a89bf315422fccd9154d03763aa824f0e2603742cf809d0aaa0cc41cfcd8d0662052c196975324aa00cc135829f11ca0dec16840dd88be4e741cf405d81ba0174993445f846e117c3aa832d0662137c314974b0cab362c9b246298eaa22e226fc701186a2c4c45c949a88bf08dca7c433ba78a4702127c24f28a20cec12784df08be18a48dc88af08be005438995fb143e28dc57a94bb15c918a63808251237222bc43c8e4f0ed60f044b986290e021a7c86586e92e7118a6389853f1059117e8dc88b710e25d4c11b87131de6117c8c18b4f167e52dc9cb93ab0c52065c4ab8959169e46e445b8871116a1d9c1b587f71af240fcb7f93c70d6e16d407c878a8c53292c59f8cd9156d117e3898ef3237222dc43888af10861c041918b430b16178c5a1858b14921c4c779845f1569137e8dc88b710e222bc42197530676093c11b8dfd09be18a461594bb17f518a6127833b2ea646e44578843046e37f469385e3237222bc42188b710e2137c11b8dfd1a4e0cc4855812f09fa135c3148c0d15022bac8a487110806486a314cd270d424eaca5d928889bf08dc6fe8d2716c62d4426f85e3866223bc3888d2889bf08dc5288abd08bf0cc48a48135215616b427e84d722d50ef618796fe867708dc19d83578b3e595219dc24f06ae0cec1de823729b10ef68dc88af292e0d5c43c8e4f07765d4c1de443da3b61aac21e43bd8a9e0cc4196870125960c3c4a2877e8677525cba9823706760e7c9438d9327550cee1279753292e0cec1cfc54f004244949308359094a134c4f5879b11810cee38082371b260cc49d590ab025e0d5491287190a7e0ceca2a4357a37222bc421949706ae117c1de839f149214fc55a83310b2604d485584fd09ae100c2a791e888bf525c1cf8a6d0a9e0cc485591b908061c44299852f1422135c2d68f86877b46e445783c10b224acc31543578e0208dc5a88b450b22525c9d58357073f153c66e4357846e294455e83312af242aca4e833b8a9e2862129c3c10c65093e1ab824f046e46e4457887926120cecb0183bd04a60e7c7274253866204bc855832d261246e445b87a708be2d9455f8a530a82445c10485ad02f254742a5852f00de10241298d0088bf4fcc1cfc3bb2a390cee98491b9115e21e438082370b02166419d9603073e545450f825116162c0c86585b10dd241421cfc39f16ca2afc529958b16b90e7e8dc88ad216622bc8b193f32d4e29541cf8b251562562c591439fa37222dc43888ad216622d4441826f2442582c35f86c100ca0e6c5b38b5f12ce15041cf9770877b580c8dc88b710e259649d59289244a15041de835529762baa1decabd19b22d1219dd1b90e0208dc2c085a70b32580c9d59289244a52742a085b1222e414458886e90dda137c19d439f9a6e4ddc67983f086af093c2cf82372ca9094e1c3940b2f7226c2127d1b9115e21e471982370e26093c6fe94b31179093e3808e33237222d43b388af10f208dc1cf824f04a652ac5478bfd1cf62d4a129d64b2a2a58c459f424f84a6065c8dc88b5110622bc1b58237066204bcb0192f1078a0efc1279001244e3892127d1b9115e4a4442184fd20861ba426e90cb04a2093c4aa89530eb20d5a1cfce33046e0e7c6158bfb29762d421cfc2371c66349c38091b9115e210c198812f09fa1ba411b839f18a62dac60a8e7b15490e7e8dc88b50ece220c1cf94a92c622e321cfc6b12d7d094e8dc88af046e1c4cafd893b066209e4097980104a628dc6fe8a1f1de5094eafd91b9116e21c445a8883115e21e411b839f08be460c82192f11f02183cb2595152c2e4e5ca748a4b16422cfc4ac8253049e0824b5f83bd0bc632fc36084bf02a1117eafd91b9116e21c445687f1116a220c4578843046e13f494885030dd21bb422f90cb04a22d0ca748a49163e1b245a3445fabf608dc8a991ad0d3e566431494e9168e09bc6e682092af6534c2f1439f873e30ac8c18af7250e51ea1cfd5fb237222bc42184fd0a061ba4376839f08be410c944922520da0cee8dc88b710e24e5c45687f1116a220c45786f91f9e) (ReplayFast.packedGroup 6 0x3dec69f8f731dfa380c0ea892e8c274b0429844018cfe100421745ab8d4e16a4955832b11bd111620f842528bd10f607386b32d990ff638995ed10590f668f391a303910ed634f8b90823f047c038433b84a24312145cde10c9a38420d3c4cd0b420f644d08555275241ec30583b522be120208fc33b023e069c8dc83fd1169069e08f833b034e4924145928508890686ba986a7087a0682222c4450e02184c2d58c272b162a422d5d1b9116a220c38097230a762a649139117041216ac09a8c4d0b5a460465f4613988630bcabc8aa0888b5d4c353859b225610f4b98844507ba51341ac837f28ee0cbc2d697e9029910f6ba984c7099e1d34c2f90d685770a74073428ba4922ebc1458ba70b62445c533428b8c4e49248dc8baf285a163c4c588b710e21c045338541250a2e749ab83bb0a76166c88b82090b5616b4ba684d70aee12dc2238444834f047c19d8ad1250a46e445a8883115a42cc9248b0d244e2c5c38097a50d2e250c4a0893f054a22dc4388767115e0dac37d89dd15f621cc29d935707761e3cb918b050772111425b86db0da65d34171831723361e120d0d7310889047e8dc811f0e0233b20a8c8112451047e08f843d0c4e59ec8dc88b511060cec595922716e205445b3928516aa0684b918b5e834310f408f8627067659ec59591b9116a220c9138b7102a22d9c45b887116aa14ec5b38a5509d61c448a48e730b5a4b048dd4151aea61c0452a815103423a74a6a8331005e265449d41a18342142c49a41a18b56135c2a7913e82a346e445793ab200e16245aa850b16bd047e380876b237222bc313967b087a0d5480386fb305e0cec08f9285185d047e21e91b9115e287c2c485810c4e59ec19d84550eaa13343e8811f0aaa0f6430597e325fe5f3432a899c823f46e44578355200e287c45a87670fb21f9c43c88ad0e02275c4ea8a911c9e09444ff830f21961ad435b86db05160aec37486eb0c26185407b803d0342069c88e8151023d1f46991850b174d10f68dc8701087a33b4560443d8c4e59ec8dc88b511061f6438087d115a2489c12889ff061e2c5c8658cc7050d0d5e4f8858f0b062b220ccd6d123be06649bb433b8fee093419d87372c2e189c418825d04ae10f438090cb0c1a18444e18cef18350cee31387f7049a0d5c47f8853067523fe31394f89063189c21e83570fee0934313960310a620c419d48538fee0934aaa8f0c8f971f2c574443d80e21fdc429825d04ae093434e83572c2e1c048dc94cd115e183430888790c660eec47f9753127233bc555843d097a150469b8c4c9273095c12e9753049a585c6778c5891ff1fdc126869d237222bc43c863307821c04a6686110c1a214c12e82572c2e2512429c7f706ae093434e870123725334457861110f23c3431993ab07760f0449a8e9d087b1664a8e435780e21fdc1ab825704ba10f4ba990f0887b214c3fb824d29f21c0486586e90c222ffc57785ab15090d5e1ab88530fee0934b0196170e02432c30686e911fe24e421e8355167e16ac524443d8fee0934b0191b9115e21e43198701087a53a249ccb4706aa2bb247fc7f7049a580c38090cb0c1a585c19d84491c4e10f6459830f087920c63fb824d0e0220c486583550c222d22429c07110a61c1434e87f7049a585ca6687170c1a184445788790c660eec1e088ff067624e463f825d04ae251661c89d919dd24e6768910f126e546c49ad42515f523fe891951b263d214e3fb824d10a6095c12e869d0e0246e4a6688af0c2221e44c5863321e20f045ce48538d52288474e450187821402418c70115de1dac55a47f781ba01c2224ca6d0b22164c55a402d805a11223f8c0ab1e0d062e2cc818a8f63160c520477f84be50aa273c25f11fd01ce27380728eb344542ac47198d1e5d2a364c67921f11b060658eaa8d7f034c6ae4663aea632422d5c593193515b62c488528a370dac71f45058b5a5d6227bc5911b950bae1878d34849f0cc4196834706f61b2206ec0dd049e0baa1cfd39d0a9e54c4010926109960d642e28ccc849f4c248dc8701049e0cb41988d3b00ba0e7c282829f19da04bcba98cf109ed1416198832d068e0d341bd927a89ef46e445a8883115e210ca3e83230d822ffa191d1b9115a42cc45a87670e020c8c7958c2f236a5e2a1cfc79b2ea6168c3aa854f212e51fc1b289ea85d703741cf91b9115e21e4380824f05d633b438982370a0a0cc4ba994f928a2152c33f851b04d64ca427b8e7e8a370cc4855832d261642bc1dd829f27e64854a05954918b215046804505867e0cc4ba9832d07120dec8d88349068e0b04bdc829f0e86334c9a193290a0a36440718e35086e10bc331867e89ef13dc4c642eb849e0cc4ba9832d073e08dca7c91b9116a1d9c38082eb060a0e241bd8349068e0b043a185ab0ada00a4c2f889f30561dfc35584b709bf0ffc25a42eba3721c04127839f19da0cc4364829d2f7224ec8559753065a22b485982eb0b5619547b8873d072a0d64a3b90b72aba16b435584df08061c44642979e89bf3094626972318b10bae8dc88af1062146c11b82eb2f7253e445a888310f21c0427584df0c96100c38891af0a6e1bdc2d685c7234e1724306947726b219bc073950d21960bbc1b0842b01d23e34685451b94124bd44e044df89d65ee46a982370e261894a3e84df0dee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41bc3268fea88c71ce42314c438d365cda61cc1310ed117e62fc88e488d7168c95e85bd08d61802613c53d125d309612f82368ca70a043294c2391365c2259bc69f2e6d2bee8df928a95b70c541878b3684c3158c321425984c2096401a4a67988201d2525cafb20f22e7c29e8bb085d302041748f8c928b04841d689188e571cf46ad43e794ce308cbdb83e7188610ac81b43e7928a1cac611832b0686232c08581fb14ce0e5439e807905b21d5439f83e7084210ac20a848901ba292c56d97b9184e309413f8dce949729ec84043e7928a1cac611832b06860f9c98481fb14ce0e5403c873d05b25edc3aa8a4b1b4209fc1588ef31f163ff21f3c1fb128a1cac1a18a67072a1cf403c8c2306560b64bdb87551872292c6d08c4305620f9c08f8621157a08245b14c43a06a05a47714c39928a308c0fd872b0686299c1ca873d00f20cac16c875508563ddc3fb83e7206e3824613c2b11f8930967ce8dd905623f7256dcdf31bce2b6a611cc23085607ec57493109847309c574d2c10691299e8d88985a4560cc24a2c94500f2418c0b781691d0a3bc4448810b14ce2614211906694cf105c833472b80f21cac574810b14cd2ba639590ed00963a140b7894520c5299e4a28c25082e108c4c2d0631bf6418482d94d720b92516215906691ff3ffc7e2827f206d1cae2a9872b0e3e3092395c8ff00f22514025898514ce232cbdb872b082e14ca4c2c725184914ce299852f09d6441a4a2c1fb184e4b040e348ff80f207ec4c2875115d20134876855b09a2032c06880cf021623fc301832b184e057c38793050a52537c6be82a5128a05bc7034ae9930a15444c2973b130a07ec3a884290c16167c38f841715d2309c025946b1d5d2ba60fd87510852182c2cf94eb066126160fd8c2313092b6e7e08fa71f7e373c7de8df329a5292e5748fc2930b07ec2a989848a375ef428d820917c926166128c391496309c960898500f23714bde871f0852310c876801b25363e0ca458ada9887261433e92d9082e5ef461380cf02be13bc735852c949730e41958c4300f25edc46591b101a2042c13d8c25082e108c52590351f8609fc7fe4a4b82d22ba4525827f1d99310e1958c39139645b438797b323da555c0b98ae91a1209fc6924c398cf630924c2cc39130a3a3a61cc16f02e63292613cc2702c205a47474c279c6205bc7804c25a10a05cc0b781691a923a44bdb8f02981b1abc8434bff8e7a0c848f6867305ad2fee042808b09092f366058c1323be30025d7cdd329c92e4630890bd10ae21eca864b83a79a15ba5aacc711c5e31a25a1c3c123092cfe2a7926096570d544164b1f8dfa5872382c4030e22459a379c53915ee41e429c8af7006637f411b825b121e00cc6fe88bd0e2608dc12f8ef30e0a1bca57dd07914d12bde2de85972fed2bbe29385230485173e56885cf087d0b3ebf982cf0bd92ba60b4816f02e63b0c73197b719f11cc6387873095cb567c8ee856295a3123422b88c28903042c07f848089371e6440e849b30b652ba566d26d29912afe1878315148d2ad6a0c86cd2aee1b2a54cce392f222a64a43816f19692a66bc8969519312a4618a830f1661292e5258ee71dd2367ca6b8ee4950b29841ae8a70949705a45254a6d815a5c52533c5a325dd272e67289ca94973da46e08f6529ae3d9a524cceb136111ee23d860a8fa70c343e94a418b2e4cac3018d8b2e29287e072920494333eacb63817102ca3302508d35b01c247324f8d85513b335b40b28171199d2756bdc951305a1273e3a890c093870d1c17a90ac933b1a8c85f49959cb233a40b18eb493171cfc00c81cd03ce5ec24b8cb3722822d8a455c8ab0049255e7f6849b1fe913fea6d8f7c87d713fc1f593a892ab12ac2e549538b3611a492049459d1a3a2400294d31d1513fe352861f04b2191a1f5c6f507d613fa4a1c5b1225e51ca497c92f26ed24fe2d689ce927355acad184db0b623132497d12d28e523fe2cf91ea91471abc55547ad8a921eb2429c4b71c89142e2c985890b2a30dc625850b183120c630b8ea68fe31a6c35887f0905b1a6c3f8cfd92e6d176e2ed89a92b291f4636191ef20b11ec637d8da88f1f13646c0476ba8be08f41dd84392b0d196e8c2865b253d1b9e35789988b5716ac5a78593157519b639b91591ac11446a04845087cf2da452b82091585084e37d85910425051e03986e707ce051c28846559c56259230ac6b125a50f4ea5b83d3169d11168f78e23204e0aac82c40ab815611122d5c58b1fa111163f887b121690176b67805c80d3606c03443a18112021416a439f8c1219b2191cdc3114504fe0198070814b16a4052956680bb2f342c18bce8067047c09f839f023e4d1c01980dd049a017434b87012372432c457861110f2093434b8633064630bca5085411e390c8e29d83c11821017601980dd049a1c6c457887928de04fc12e8257023e189ca7c83a10c1a0174ba98cef064653d209fc033023e189ca6c876a8067047c3c7924900660874c23838b071a3c4446f93db04ae097491680892f723e6401883cd0ed24b1426384470caa1114b4f4033a49202a42d4836b032e4ab40e5813f028a021c96085ab293200cc1e683fb0ed24b14267946121da14bc22286148f1f047cb1f876b802a047a375c6af12ca2e0c9d088d08cab172c884852e8c2b) (q (ReplayFast.packedGroup 6 0x17602e82a50671017617283d30a1e0ce40a386a700ba0a4c1c0855e80bb0b940c68581230e0b941e98339015201744fb8223039a087428d855701ca0c6c92193db05361696223806c8aaf0a9c2d7823c8a3716042ab450f87a601743a993af05c90f961a0934c87a701741e990010b0258ac17283e50ea64e3469389730e6a461c38486af06825264999934d09e2458c7128a0714690f96ba88033184a349a1c0d3b5269d0d6e27996b50069017602e8339802a0b9202ec33900b90cee0c698031a190ce633182e480bb3ac402e833906ba4d9a19cc2e52c56051c2af80a90d4e160439c934f3072274425b880b285e0dcc126894a85cb0cec1ad8d13023e0b94afd858113ba0e0456b83390b560f5e5c18b36870357ec76795b7070216ac353835b1a2627740e088d487ab0c14926438191b2203c2648ece86b70d6cafd86a30b020e0449e82e487030cec2c083812c76461ca3185ad2bca0f5400f85630c410f561ea85812c7657ec351838128c616b4af28743230e23843238c25048b158c223824487ab58ecafd8ecf07ae0d6438483d507d2239445985aa87af3b3c384838112ca27721c0cecf11a622c4917435b95ae3b3c1ae87090e720c54a1b833b8d5e2772192c51b214d0bee3478ea6838b07bc9144147828e022c1ed92c4828f1a9412f93690f4207fc3ae8647028a0f54058c29f0069005e0a38b19016230ec2c986fd002e2fcc1a9831518ca1a3c1c040b185f602c41ad81c485f702c42d281c50d4e005c5f98c610d2e2eec1ae87090dd63192058c1c505f61bec0588c6085f7319460e81472862005c5f98b1906a65c3400b8bf321665c2c5dd41c596e6005c5f981c510161d9c8f795ac838b005c5f9830d028e32d458c4147828e00540e28c61028e005c5128757071e0bec1dd94ef0b4e052428742fb828e316c0e28c61002e1d5c1c78c1d097a461463241c5828e289400a81c5053e1e84b8c8ed6838b051c00a80170d4a4da412f87570389069e0c4974f1c76178a0a3c017028e36ac00b8bf3028e28945b9869b034e307417d828d064a09343e9835d17750c96351875d2ad90bee00b8bf3068e0d64b58880b0ece47bc62141a78d36005c5f981a7051a0d1c1a68359031a313c2c38c7b0dfa329c61d41a78d36005c5f981a70fa6093498483e518761bf463d41a7828e28941ac932d0692313c0bd8189034e1bf461d814926120f5c2b141a78b0e1a6c00b8bf306a20c54bbe90c70e761ff4422824d0fde449c1989309260e04bc61d81a72ecd051e6308147183a1a7417d828d18c2005c5f98c6523de0c54a8b8df885f731840a38c1d069a05ec0c68c4f194e333c61d84d9172231920a3cc610cfe051c1b685a3144a34ec054974f05f607fc9ed97e104ae0bd461c42fb802e2fcc18a834505f6027c19287d0828f318400b8bf3144a4c9c1a38349189e0a345568189030a051c61d858506762dcc69d829d18710cee34b83150df60d4419d41478b4628942a48146955b0a7c1b643e58b0e56ac62743818e76203c65a40a58d4e1acc0528768803b1acc11e4017802e2eec384801d0e7a1a946308c650cfe0f949ff8b2b07022ab21f2c017003a1a9433f8c610d8647bc1a38b5504fa0b041f24b2b8d8647bc1ac93ff06f6603c1f2d01704fe1f4200ec01d0cfe30345958c6523de1b0c1f2837f20ed3036595931518b60074630801717764c9c6328c4f13a23332595c01d18c22eec595834718ca09f433f8b5523de1b0c606824d202e35dc19883372f6e3c8a595d3ff003a2cac00b867f155a0e041bd8c2705b201e46814c2786b200746308bbb0e120934c078c6487030cbc196946721565a7c1c08f7296572c6463087550cfe316c595824d16aa0dfc1c28cd515592d561a38c6523de0a344cc4b2b8eaa316c196838b155a08248f786c31f2d007600b942709764da400e837f07120d2472a812303764f5a00ec017155a319425d91ef07ca2c6400e8c4f24b6288460e8c5b1f26082406d401d802e4da412f84bb18ca0f9400e827916321b0c8f78aad215604bc61d8bbb0e121574134828d117e316c9288c1d1d6e10ec8048f15066e559245fc209184d0f9677a90d3262a331c62741a788ba4ba2058c6fd097630ea00bc1a718b6005c60e84bd16e6334c58c808f0b1e2ab4187820907ca2d548fd80b10f0e319a1f2c30f0d360d549c14017834e334c58c8c5b0b1e2dcc45f8b2b19a631948f7801716560f9435185a516e61a6c0d38cd31632316c2c78355061e1b54416889b0dbe458c34187430872052c1224b2b99a62c640d38c5b0b1e2dcc61d86fd23de2caa45fcc612496319218fc8bf026a082418f41a7955a069c630902b18762dcc6698b190eaa267460e808f0d42164c37e8355026a33640bd93a299b3069c630902b1876334c58c813516e61d544ce8c1d011e1a842c9854f06aa28941a48367069a0d942898cd90c0608a47178675000a0ffcae84cd986b240ac61d86fd17761c24a8441a7834e334e5129370999f0eec63f94ee999b216446a977106b24d1c1a48c3b02f6477a663cc5b2d5230720d3cb1916e6069c65f8c1c834f1d5458c8b73034e319461d8593249532fe12886fb05d532d61c98aac994b14b429784ef249d326e805904b0506359264cc5732f2d324637a812c990b02049474c7191c2610a1fbd28107ee) (ReplayFast.packedGroup 6 0x3e6c7ea941d05c5030606780d101a602547f885d51ea617746eb81071a0e04347ed85d11fe622843bd918b2d3a564c04bc41f1fd5018615282b105563e6c9808fd4802302547f88ff500c23fb40608dd700223d4c083810d1a0e3f6c01b80971fde146c18391ca812f041c683810d1fb6030c04a8ff1092203a404b84c5107233dc3bc88a1054a0aac2874097812a3fc4069845508c20fca008c07d00ca02547f8849101d2034c04b8011106e131422a845908c20fcc7f74097818602547f88491075e341c0848fdb05c20b747f48fd5079220ec41c918b0ef2025ca718fee812f02547f880e901a20fdc0208f9b26020a941a286eb012d0fde22a84612f260ea47f543c9812a3fc407480d3098a115422c8ff70abe3fba1d7c1d9012a3fc424880e901a60ebc41d8861098a115422c84611fde3fac8eb9414875f01bc0fd80cf0ee20ce4aa040c39ff2030c7ed8109021a019435b8d07006e3d4c0ec807d012a3fc424880e9002246443b6918b1fee1f3c7f9841f07ed030e04a86d11fe103060308fed1fea02547f881031fb6030c06082e38da23fe2060cfef074604047a981031fb603fc6838065012a3fc47fa86ab01820b8c7f540c1807a2b4422b883b10720304142881710560b741e4899922a90b8e7f781011ea607640818fdb01fe341c04a8ff1075e3f5416e82e311890ebe02a810301fe33dc16194e50c7a5a7a061c1011ea607640818fdb00ca02547f8849101d2034c06184c50da211547fb8ff90abe3f54b95855723160eba2afd3f92f26540432e89208aaf034c1cd83f3ad5a3faa1d7c0951fe2040c7ed86d11ff203fc68383f305c7192c36640c382023d4c03280951fe2124441d88372316030ca8780108187040c7ed80ff1a0e02547f880d305c63fe4061844d07320fcc3258d948187040c7ed82dd1faa0b8c7fc80ff0abd01867fa80610aae3fbc1d780c31bae03fc0818fdb05c60b747fc8fd52f26157e050941d19ed030e061877b0ee208547ed810d021222c2061cff500c2155c7f783af0196030c6838109020e3f6c7a982e305ba3fe47ea979308aa442402094a50b363e6c73297e904823d52061c5571fde157c7ed810d0185157e1d782e31ff25e4c22a83071141030e2ab8fef018602547f8849101d2157c3b6877510be20fc90c46eb83363cc22afcf53006e01bc2af4557812a3fc424886eb107620e43b8882b0aae3f6c081810d0212375c458cf531a0e00dc2afd5410f9e157a2abc0951fe20b8416e8fe91faa155c7f584092d3a1f4e2058d068aaf10fc2b085568dd702547f880e9098a115c32dc6211fd501860308dd7020608547ed455fa21a0f4e28f8ff2842b02547f886d11ff204460888ff680c302547f88ff5092203a403e83d31d9601840f1821487a702547f88ff5092203a406980d101960f4c7a981072462341c7ed805f0abe233c9608f308c4310247fb45ab82e239922afc0951fe203a441b84c52d3a11842048fea8a37341c01b805f1fb601f404a8ff1092203a422c91cb098a0aac41b8fd5119e07bc79883451fd10f4e7fa81d900fa02547f8849101d20f4c10ac8292b4a20dc2ae84c508aa116410a43d383f6025402f8d07082a3fcc301890302de5edc73243819cca0a5e2f18fee842b14d47f7409581d204140858dd71a0e00dc1c0809500e9044606980d1052d025604a8ff9021e3d4c08881d903ae3fd4bf68fe882ff14a47f641118ee61f1c3b787790eda1ea41c0810b1a0e043c7a981051bae04447ed80e907a639940d1821528420dc47ea8fe9068a05fc79843d387a61dbc3bc876d103a0e0404a8ff90216341c0828dd7006e043c7a981111fb603a406785ab0abe3fb42d7845520ea106c7f596051fea178c048923b0a35178e0cb819b1e62048ca5e45afa266010415282ab0a1e3e6a2afc10b0222157a2d5c10b02223fbc90f8fed0abf103cb4f43d3881a0f4a2abc3451e61146ea108f9b054a143ea0e8fd487a73fb43b68799070202547fc83d3092a255c7f785e90a3a3b2ca148469a8c23cc21e9c76d103a0fc494094e307323fac7f784692f250e060858d07021e3d4c0888fdb02e63fcc212969c812b042c68381051bae00dc08780e907a63fcc1c08ff5012a01d424cc51d2219025624c8fed093a0e047fa81111fb60b8c0858d0700be04146eb807d021e3d4c074876d012a20a40e98f3089330f4c7f983810a323fd21c0c3d31fe60e040888fdb0d56042c683805f020a375c0878f53093e0764a08918b0ee20fde6839541221a147c1fb8fec87a704447ed82e30216341c02f81051bae00dc03e810f1ea603a43e7876d07a63fd424f81d910510f4e0748111021604146eb810f1ea6341c01b87cf19ee1dbc3bc8fdb01a20254798819b284202447ea82a5260102563b787790eda0e047f581111fb60b8c0858d0700be04146eb803700fa043c7a980e907a650cc4148fe903aa3b2c04a845d1fde50ec0cb94210931025604a82ab09330d147ea43d3819e0344065849d09323fb47f794070ae604c4883438182223f6c171810b1a0e017c0828dd7006e01f40878f5301d210147f6849d08323fcc3e7876d105207640e981d51fea3cc4765812725350ce67a98d07221a05b48b68e6484331bec34b87fc81eb1f0407a85d9062a0862172c611015260e425b865a85271c2c1ae86b1286d))) (q (ReplayFast.packedGroup 6 0x457a02ac1190b9a014c0bf8fed091e04040608f53002208840c08d0701ee06e4717962508aa015426282711fd506e600880c11ea604040298119044206043aa926d29a20b3467b4181a59a2b848c94119820201e40bf8fed01823d4c0088053045a07a476581e71e6201fc0f58fe903a244141178d19091e01940808d0701ee058c7328e9f1fb61b441708ff923221b2c8c5876280a705fc7f6848f00ca04040608f530022065c0df81b70386399479881190372341c07b816302e23b2c7f981e903ba08cc0ef82151fd60e6c28e8ff500a63fa41f8807f103e462c3d591910eca060416d8ff90ac217742568fee80a7070c8b092b9070a148428b969f19ee014c31d926d24d1077e0ef851d1fe9085668380f7042a45849578fe922f23f54b4f8cf70c7a44ea10ac055002208520eec10101823d4c0df8e650372341c0b88ff3038600442fe874303ba3fac02a8215a15211f49a28cf683bb04040608f53036e3cc40df8e650372341c0b88ff30bd63fd42fe85cd03ba3fbc2b085ce83bb03047a9810103861d0c0dc8d0701ee06fc73281b71e6204640cb817f1fda123c03284752a762b347ea8cf722f24a4c7f441b980f204020bfc10100f204040608f5302fe39948af81bf1b1200440dc81e92312492411641b9820203047a9817f1cca06fc6838e7108265a7c8cc8fba82ff341c0b1817107a63b2a0a8c4231fed044622c90e2820300440808feb0916341c0608f531fee107c081cff31ce205c492b8e648203375c0608f530202040c08892932d8104460608f530186341c02f846101e201f49498fe902220a9495d87810ef220fc46185cd142205443c381d103d21e1473882e729a60af47f684131f7505460608f53071a0a9495d87771fd2030c10e889f02a20b9c17782c11ff21d0c9818801095a06e47328ff51fde48f479841519fd203c403e882903c207747658f31024e057a088c0c11ea64a4c0088d1e820704046838fdb1bae040c230877b1142010436882a505563e6c2878ff882073f6c68380c11ea6462cb4e81031cca564c7f69257082639c2081c17102c63fcc76595930a3e3fb2080cdd71fee10ac20b8ff329ae3fb2061c49309223fe44008ff4818300440608d0701863b2c0b088cb1cc903fe00890ec8187030468380111fee10ac7f9816f11223992060c06f03f64434060935100de07ec19c40c180de07ec960910c812f1184ba39276812b046c76540618a320f247f6403b8bb205cc90787ce802302547f880e90022025c7f980c11a0e01846eb810302023f6c7a985d902e6030c7f58111007603fc3e78fe90ee60dc40eb97ce8223124c247848d1ff23fb47f785230a4e11cc9fd40ff80c2375c0618feb00aa025c7f980c11a0e04047a980951fe217640818fdb002203a401d87cf0eea1b4441f8ff91fee131493e84550756195a01dc0c31fd601846eb81011ea603046838011012a3fc40658039007639947cd80ff1ff204447f68f051d9614ac292894481ff01846eb80951fe2040c3688fda81eb05cc02f81d7286603d2061c0971fe6030468380611bae04047a9817302063f6c10a82dc80c3030468380971fe6004404a8ff102a23fac0308e7129ae05fa030c0ff0196034c00880d101863d4c3278fdb0182341c030913282a303fc06580d3002203440618f530c9e3f6c0608d0702a244cc15282b105563e6c7ea805b29ca18f4b4e4297891a3fba0a8c0cb01a6004406880c31ea6193c0608d07012e3fcc73881711cca04842958525075a246467b40ff802202547f8845508b211847f797ab1fd5030e0608d07006e025c7f98011012a3fc42ec87cf02e61dbc3b987750ef21f1c41f94351e62030c7f580ff08aa11641fb40ff812a3fc407480cf294a024c2628e65091a0a5a061c0c11a0e025c7f980370f9e1dd441f876f0ef202547f885d90022033c230927715a252941c040c1812e3fcc00880951fe203a406780ff020e375c7a985d901863fac23080c1032e068c0cd8e651e62178c6c88fef0aba12340a8843e818303fc6eb80951fe2030c7f5846101823fb404b8ff3020e3d4c2ec801101d249dc3be87810f8e20fc26280c5210605a42948eca818703042058fec818303fc6eb80971fe6004404a8ff101823fac061845508b25eac7f740c3812a3fc424781071ea6025c7f98011250620ec41c918b10561de4061800907e1030e07f8dd7020e3d4ca528e6501d2033c04983f3032e066c2ae8d911e6103060838f5301fe375c04a8ff108c21f349414097812e10ac7fb4097860e375c0608fed0022034c06880cb1a0e146c7a9864f1fb6030cb4e80971ea602547f8855f0aae1dea2afc0cb01a603443278fdb061e22822abd18b2b25030e06580d3002203440608fed060e146c7a9864f1fb6341c6eb809501863fc228dcd07012a0f247f844999e620fdebeb8fee87e703a406794a5012651741c043c98a3a0ebe7828eca860f004406080ff0202126416e82e39fd6107c7fb42dd81fe341c7f680e9007a01d43b680951fe22074ac940c18a32004604a8ff11fea00442ea85d11ea63fcc083810d1a0e3f6c0608fed08265a72060c0cf01a2034c04a8ff11fea17547a985dd1bae041c683810d1fb617447f980c1018711847f5841f2d39030606780d101a602547f885d51ea617746eb810d1fb6030415282b10556) (q (ReplayFast.packedGroup 6 0x1066eb80532a821dbc3bc80111f36135422a913300820a941568fdb23f619ca07ac1c3029901860308ff302fe0002030cff7002203d44488d071fde0004029840f1fda01847f78001081e3fb424a803b1fd6004407a88911a0e00f402f8083010a04f40cb81bf03763d4c79880f30f9e02dc0e9876d1fea20a425281f705b6039a09ec05100d243ac07acfef00763fac000805300223b2c07a8425081e10a47f98fed1a0e00f409e80c129c6375c41188271b0e44043ba845528521f3c9098f311ea615740f3819c81eb3b2c7f780f51fe6054402581c380ae3eea07ac00100a6109c2068d071fda0304a718dd710465a7c7dd910101ea46620a8cecb1fde00ec7f5800100a605442088fed29c6207c4118779220250a479881c3032e06d40dd8f531bae010c07694a28387014c00084111fda538c411910128523cc40348ce082a33b2c7f7806900a6341c09e81410eda1e64a148ce11e61050668380532a825a7c7dd91991bad04f601d8feb007a014c0cb813d1bae06fc0dd8f531e621d7c3e740f583760402030c0c11bad00ee000841b1fed00067f880611fe600042ec8f5324ae3b2c7f880611fe600042ec8f5305623fd401d8feb00a603d47f681510846341c0a093df0aba4404a148f310ae63fbc90980c108aa070a0a8c0611fe603d47f880010bb255447a940098966039a000c03b1fd63fc400492571d960004247848d1fda3fbc204840b0116030cb4f400180120ac47fa803b1fd63fc400880f51fda00040f081db1fd23cc409181b51b1608c401495430aba0cb48b08fef2152484c22c8dd681eb00ec32d40019fe2014c00080130eda03d41a78d0681eb473c004c03b1fd605440044013903a1e641f88013233d00267f88f5305623fd401d8feb00b201847f98d0705ba00240f48dd6801303ec0298011010a59e46c3845508e63fbc041848d098a20ec41c877110561f3ca2080091f3611048cc82c327a23f6c2b580f51fd10b766838ff11ea60ac47fa803b1fd601847f98053032e00dc6eb81bb1e62074c84182dd2cba3b2a01bc0fb00a600dcaa0876f0ee61de43e38093272a50d422a849885bb065c68382b11fea01847f98ff100a606ec79881d321061f1c29493df1fd90ac601d8feb00c23fcc7f8801106c6065c1588ecb1122341c1c082dd1ea50e0615882e7a4ae3b2a16ec053298e1f1c9ef82dc85633fc401d8feb05ce0ac468342e780c2053c2d6803b05ce3faa1b1cff100c216b401d8feb00b201a48758ecb0562341c173c40b0a5d0ac602982b105bb18847f642b181ee078c000849b2a0d07a6034805319c21bac51d403b80c23fcc7f88053002200ec7fa85d1092207a47a982b11d9622446839815016e1dd40cb883f0672230a158c1d901f612442e88053056216ec2ae82dd1e62046ca1491d10f46065c41f833909890b76029812305ba0ce40ca84c503e220eca218fe90f3a0d7c0ac42dd832e06ec04b8dd6856303ec0298863100620f43e484c505ce3be20f4c01105ba3fc40f48ecb00a650a417791011fda1dccc0a8d07082e3fda0f4c01103d22244158403b80763d4c8e7801100763d4c0f68ff10563341c158822c80770eec030801100763b2c4488529085d00ee01d8307842a341a01dc1d51fe201847f985d901f6014c008803d302a00ec3b9877506d61f1c41f8ef9032e0ce44618493062a3fe49118fda85cf065c19c40619fe20044173806104e10bbe881959280c30bbc7f58f5301f6014cc0a8775107e0c1c19c80611fea17541b14339802211542308d871bad0c1e02982ef1fd660543b987c71ea603ec0cb92a11bae06ec79881d3042e17540308ff485df3d4c07d80530842101c6838fed05de065c1838ecb0a3a3fd40ec85d5042e1f1c9ef4307880e3fb42108f051a0d0bbe2038fed0842341c02c8f5300d2053409083ae85cf3fc417182e7239e341a173c053002260543b68799056208b40f481e702023b2a158c053032e06fc15842dd9e6206d43f042b1a542375a0eec5d327321f3a0dcd0eb1d95050602993df1e0a44047a994291b163cc2034cff70a963fcc0ee8ff109ea014c0dc8fed00d205048fa84231a0e4f7c880884f0a8617642e88f531fea07b40da8f312852057c765406983ba152c7fb81b91fda4a147f98ff109ea014c0088d871bae01a47f584231a0e4f7c42785430bb217447a98ff503da08b2034d5930086118403441b9a50a3fc427a80530022105c2048d071fd64c2c8fa803d302a14d46c3876f1fde25e440a81b884e3232c68342158022232a0eec1dd042a3fbc7f5839d09ea014ca8e926b1bae010c22e83c71026206c40e877529c655047f6821d8822341a10ad28503bf00440ef41dda50a00440ee81df894213520eec41d1a0e4a1400884051fda141c7f984f51fde07747fa84a509a907761d18053119203047a981c39b12375a0dcc39d078d040e0608d06820350a479840c1a43e5502029c0c11ea60404683810300a606067f8817f884a3fda08cd1cf1ea504060298ff100ab10a47fb40538202014c03c8d0680a70154029810101823d4c0088119045a17d42d08ff31b0e16aa08cc05500a604040608f5303d607a40bf8ecb045e058c91f8e9f1cc90156008805301823d4c08c817f00aa08aa0bfc10100f203047a981e91d9604046838e7102c617f47328d892182) (ReplayFast.packedGroup 6 0x3fac01b800100a60044c0a95411fe2375c2ff96792182361a01ec03b008600dc01e8d8b2616018201ec0651fea078c0218ff300823fb401d8feb000217340298f530c061044683803d00aa07743b987c717ce022e1b5807080cb00ec0218037000215c44718061829a015c1964055807a1f3a020c001008200ec63f4041806e01046eb80510372010c0a78055002200dc0208dd72cf21a9c1f7803b1fd60004029852f0b7a17140ce85ed1e620bbc7f8404180aa000402084cd1fe1015602a8fef002200dc6c38dd700a603041384055802200dc6c38dd700823fc41f780010b9a014c0308ecb00aa255c2f78f5300ca602c7984065acba50d2030c03b1fd600dc02994eb1a0e55043b6881d2c0a3fd4a1d806080ab004401b8d871bae01047f8803b1fd6014c94088270eea550402a8d06808300ec7f5803700021734247833901e21f34262403b806e014c3108fed00763fc4a738dd700ca3fbc081803b0081019601d97cb1fe100ee3108fed006e014c008803b10761dc46438fef00ca375caa0827080cb11cc6c3403b8c423fb4032808b00863fcc24784b700b200042e68053042a341c07b803b098a375c22a954107da1dcc21a884f0c7a1fdc2a2408b806e354a032cfed0086123c01b80010b9a004403283a900e63fbc96f8dd701e20442032c4f51fda010c7f9848f096e00042e680530a86212c426881d1076538c7f780690b7a0192034d5d10c0501962559797282e11546eb80f10989011e02995410eea20fc3b987c70ede1de40758037000217342628491092612347fa8ff91fde550c04585af1e623f6ca1a80c31ea500ee01b94e71fe200446c380010b9a03dc01d40438086104c7fb40439fda060400888cb1a0e123c1718037000217340298339302a47e44614037800217340298197006e375c02881bf03763d4c79881d300863fac0238ff101f6085c3e28771302a03fc683404780863fac01b8dd7037e3d4c0dd8f3103a600040cb85cd00a6011c683803d01e63bbc10b4047882200047f684cd00863fac1cd8065006e375c0df8f5303763cc40e9807f00a2065c0008011015e01a492f82c91ac617b47cd8fd51fea011c11d9605103e1d6c448809480d317340298fdb01f2085c3e2918b2c0a3fd416784292fc9010e01b8dd7037e3d4c0dd8f3103a6065c0008043080a01a420e8d0680d3173402980f3042e1f143e3877100d251047cd4069a3c211dcc3982c3059e3f6c7ea89572ad1010e01b8dd7037e3d4c0dd8f3103a601fc0cb80010b9a014c7f880fb042e1f143e48771107e010c7f68065091e45d40348d07288200ec1858f9b064e3f6a034cff100863fb424780371bae06fc7a980010b9a014c0cb80fb0022024a021c7d3006e375c0df8f5303763cc40e980010b9a014c0cb8ff101f6085c3e4883f0f8a1dc403794411f3600ec19384092d3d00ee22a8473052e131201bc001032e173401d8feb0086341c0348f53011a3fc407580532a8200dc3b98ff50f8e1c8a046c08d1e6201a47a980431a0e00ec7f58001012e10647f94097810e03ac0cb85cd00a60044aa0876f0ee61de43e38217298e075c7fa8fe9094a24242b28fd528423f6a046c069011a00042d195be80d3010c0da8f3105ce046c0ed805324de341c029876d2a81010e08c80691fe2000401d8feb008600440cb85cd00a6102c7f6848f0127024c4488eca8127075477c80130f8101a601d841d1fd5010e0788041883a3fc201dc03b01d603b408c8d068077065c00085cd00763fcc0218ecb0082109c20a8ff11fda123c04b4041832e17340298d0725423fc42fd8f5300823be2021c03b1fe600040cb85cd00a6004428e8ff51122341c9508ff10bf63d4c0ec821700831f143b895408077004401d8ecb00860104030cf310002173402995410ee61f1ca1a92571ea5010e01d8ecb032e00440da8f5300861154230845d1fe23fbc4488d07016e3fd42b997328087010c029801101ea01064488d068077000429c89050086065c029804110461df401d927701263fb47f8845508ba3fbc29a855d00c23cc40ed866080c3065ca0381b51fea3d4c05b821c8083065c00085cd00a644043e394291df23cc40da8f5280770e6c02185cd00a6564cb0283f507e2538c7f88ff50c96031424e8fef0bde3fe47a992c3054a4a5c7ed82ab2a023f52000c0530022000401d8feb00c201040cb806908aa11bc6eb804301ea341c20888911fda3b2c05c80930ef61ddc3ce849b285211a47fa40b98002014c020819700d21154030846f1bae00ec7f5804301ea341c2088fed0022224476580b901da4a047a98823036a440408040f5aa8203ac94e40698002077c030404180c20004008804108de361a020c01104e2375c0008061094200ec7f580110082103c7f6839b01ea135402b824d00a655043b7877901d600ec7f5804300d2017463984552266024c9e082a506aa189c34f94e51faa0aac14387d70fe903d6075805300223e6c26a8455226609449e040419bae000403084a101ea01040918f31003600bc02995410ede1de4075803b1fd6010c00080610942004426a813d08aa11b47ed913301260aac152819b1faa09947a98d192ae504f60918f3100a655043b7877901d600ec7f5804300020184250801109aa11548998093054a066c8fd822d1ea503d6037806901e9)))) (q (q (ReplayFast.packedGroup 6 0xcc439491b121562a2c5089393139501de0498b4f00ba2f3c18a86970df602544e680b7185e484457a88df1a7601dc1988bf9185a23bc386833b1842144421d867b208d02de1268093169e097c6158bcf172e1c241ae980f185d02be616972906ba4cea04ac095185604fc61840959862024c6128b4e8127024c618805d012a498a049c093012b0a9404a4093972e30bc0498bcf00ba1abc1f283410d865ca4a408c75105902561aa801515e9024e5cb95d5185d01de31395db185e2f3c38386b9062a281c36a95b900ed02167ac8cde80ef30bcaed96a680cb0d44186835d286d013e347869b16cd01060208711288e328c180940f09d601043888ca3288e0c04a07804f1f5e009436491f31c960d3400a90b080830194021804080cb009403286c300a501960278025241a4384a898d7680a741646b982851fa5013e02180250d4a51c4bfd861b05e608dc8f78f0a804b010c0128237009e022404280530d4a0b5a029c0850112406c063896e809f0094029848b07a23afc069844d08420f7c1f1840b06625edca35852f0c861cf43a0848b01a6033c0279107248606346704053804a19243a0984b28461914029861f01a201dc151875d1d820cc2029d23321d900ee28297eb21410096012804d21da032c01d810b00a610b41fd856280a7014c012804d21da032c470803b0c821d04c25890b01a24c04638967d2f6a328c06986c7021648b49158079008614e420a854f00ca024c8f7909f088a29ea049c05d0e060234049809480cb5ed41958064812719043a081cf01263a6c3268e6e812b422484a8e2320b2409c76f82a929a5024ebec828b0ac6068cbae834d28c2424c2ea86af1619014e012804d21da032c470803b0c821d04c25873d1216034498097b51946034c363810b01d2033c916922b008606ac00b80530a7210542b1839902be01c438d83952fbe22b41ac90b31dee136c24f8ebb0126025480e86d120490256bc197f9190a3d8c3ce8f892eca3c3a049ce9b1cf20ba474c40538c16025201dc025009a43b406583d10ac50096bda8ca3009a010c01d840b004a014c87683430d9a0192029c071002d0096026803b0816108431f83df07b61074bda8ca3008601e4876922b245a1b340298017012600949768095917a2dda049c0170e021b34195825f0126301c7338095038e4b5c0938097a20e14ba04acb77238222f47c087550a7e1c6455540938de62dda029c04d21da1b3406980d1245a01e4018802f2f6a01bc2268e4904be0a8c1b5824d00a60cac04a87012fb2023404991b50516116438b88b50fb2025c8478e9b0a7614fc10d40978c9a0a2204ad1ef01275f6404690951d524b6c711406580ca0002046d00f213e19348464065a0e641da01dc03b009a43b4068802f284e0a8c029d66d065d00ee029803b0a9e152c20a97b51946010c02690ed01a2109c29c922d005e5ed412f832b05460d1c277812d02f6034406986c700ba01e401883592ef2062422984812cfa0194b2f808d12721f2a046ce931b1e06946cc4065802e47bc724965311a221545e68e9300aa10ec58393ed153501565578c3d026a2c6a01dc03b00a704840939369221d00eebda8ca30076014c208922d022a010c195805523de1b0c03c922b16ee3aa479190891f2e427c71181d5034637c202ac4ef0a620cac09681f30b5a48b4038922b00aa1d54a58839480ab13bcbbc94948077014c208922d2f6a328c12680430de2199429386413086180c36187410d4a577c1958049039e48ac01d91ef0df22ddc7798a3707fa34d41878ef280773aa484c8f23211242947cb8e23214605940f185d30075014e02692748087154c387804300a6006c277978902421bdc198863725c9014e021973b0e1e154c87d873d00a60154a3585330916190202ad0fb0e7a014c02a804d21da033c0af40558c92190c1f1848b01962382029c0430aa65cec38790fb0e7a014c21983e307b610d425284d5019614cc35688e10a4a090c32140538086154c21983d121f61cf4ad3852f0c8641142b1404380860fec87d873d0ea61c3c2a9975326c614c487a84ef04c1011e5bd96d717bd010e021826321f61cf42a987310e1e0fec291804328ca190457785290e7e5cec1958047292a5db4bbc8034808f03540f98c910069010e291840307fe43ec39f873d0e1e15643a9973b0c92010c75f840b07c6011c02991070b964b7c5ff80e104ee340a029d7ad19c20cc2023c40921f61cf43a985272d72011c029878d0c6e2b92029c04708121464398832b2612011c20490fb0ea65ae428c840b074e0fb403687310a46149c19582471cee07fc7294047881243ec3a996b90e7e1cf428c85270a4614a4202840b074e00acacd81f328c252541ad8243048e010c1f6823d1ca5010e30f95c6808308dc8f7403d90321e5409d401380ea004c3b6403b88ba49fa01bc03900231f3c8d0925880030cbc000803700763fac0088ecb024200f47f8833918fe53ac683804727ae375a01ec0411fda103c7fb401180823fb401b80530022048c7988215007a3fc4207875f028100f610a8d070022048c798803b1fd6014c3af9814802300f47988065060e3d4c01d8feb00863fcc01b80010b9a014c00880550ee61f1ca1a8dd7010a0144b3c8d87029a01cc0ad4065807a3cc40298011285244043b982710076) (q (ReplayFast.packedGroup 6 0x39c074803b245a4d9496084f5170e2ddc620808d14ce6154a62876e811b27640b58e3c80771b0c01d8113072a102c1ac838d011a050472484591822304c35c90b6849719fc1a1824d2a060d341a3940b25820d64501803b05ae0e320c5c3312ea6056c1e78d31268e056c1f0928503164b34c198d8704d65144068827b0d9a4a143fb815b07c20f3c1ef854b11ca46fc9c7867f07a5062e196934702b60f841e7928504d6062c472829f03220b441bd83ea83f74d1c0ad83cf0a964a14271841b080a1074a7381fb0fee4f8ca2883312afe0aac378870f2ea634c4125829b23522f0a0fdc54b02b64d1ca73841d08360f841e783df04ae42bc0fd901925c20cbc0ed975305a603c486d919685a700d41a1873f0e820934155815d0bee1e7c9d383952a5a0a741ac91a911760b4c0199855283605bc19142d3a3de3c248be41fb8a96095c857934702b60f841e781430755056e2a58c7f2a3a42e498581fb0e821cfc169839907420fcc1f8834309ce056c1fd80970cfe3e8a04bd2652f6e025a1f9d51d0e820e641d090b905a61cfc2a5832b2fbe056c96e88ab07f6043c217439985a607ec63f854b250a48ac1f9938f063a0e6425d867e87e742e4a8e873f05a60fc42a5922b03f631fc94284e71c9a19fc21b43f186561cba169d51d0e7e152c9858c7f09c60b4c1f983f50e5e4f8c8f6815f07e10fd6a8583f385a64a140fd90b918fe152c9c7831d097619fc4658399a7ba10ca169d51d0e8247d494290b90e7e07ec2718c7f0a964c2c16982d904fa4b349358d87085e033c8b68cf707e20b646c4839506b21fdc9c780171b0e0fbc06983990e0e43d48f795c709fe183c328888311aa594a1f8c3430e1e52521f6d80300690fae8df93932b750eaeba983ab00690f4e8f78e950fa10f2607980f91a5d0f1ec1b8014875f0ebc61443bd80b6013421743b58c1e0ed21d8d44b1d0e051cb4343af953614f4622400983da00221d6cd67201a0a0c82643ab8482575c88840539aee544c02943a7af72544c16943a384de405a031c0631a850e7696092bf0a5d0e6e27590b0873353f41ca439380f2499416c438d98a6603c62c438187825674151420b84d6082a0e2c9e903890de6126930886270c4c6508d2c862738b418943639dd6058c696404589f201142a388510f2d0d6e187831516750d3e1f286772ffd0cee1a9925d07250ce62719166810b02147564323954a28f47208a62860f504c198430186020c1a184cf4f1eba09fc7b64307945e291c1068a4e86034e7c9058ab285e71abc62c413d827a06dc4c042ef8e1a452a174c6fb24710b9e33e877e85cb152c19142e38d5e310a10ec31504390b8617086af092e46e49ac88b50b5a16c43b38cc5027e2a945408a970e22100c6ea84eb2f350b8612482e1184a2912170d1b9116a220c1248c25046e096cb6b890f14a50b7612b82d885af298454e864b154619fc019834329024f2a0e2c68f23721c043579091275622d44da90b726b20b842ca8767038a1b4a167c31521210b2e3ac87510b3e4e940a4820b2c590b2643c862b217618ca15ec5871ab104f60f3813c85635d4c65742ad826a22fa155d51113a90aa61ef83ea8547164428042978846554a100c5a70401086e1a8821a83bf1d540ef42958b0a5d9a107c4b9041d0a2e2c9829484e31d54495426180de3af206bc0d71a9d08f62758e5e84775dbcaad423189da3d0a116c6990779087634c96fe84371a6c9834215b0d64f820ffc5911ad507ee2a5930c83d35d4c7bc41df819e1b020eec58f2ce9040e30d86a528e2040c67741dba6a61cfc9d941d9aea64274b3541c581fa12440e241d7975a0d745f241d39086215406141c78d264cda032c70b0d6201920e1c3d1278506e69fb92d308ae27120d2c1fb1bfd06762b886f683375ac41a89519100d061e33b97fc8303348c3948d2e82ff4f8cabf41518d625a620a0c28b1c4504f60db882481ef03dc596413b88aa1fda021c67d008504b639d9383101e12dc1bc81fb24e1049e91089d328d10486bdc915d05a5046658d8b0708762bc2088d483155d040eba4864282032a1cbe38a4281ff523469940fb805e40f207bc251176d02c616c97a7014e02c207ac6af0b521a9c17240f188061c449d8854b2f1103b620187110a6e1bd467740eb8b8e32a206ac32d065e443c091806081970a741b2834a818f1a3cb9a40c5ae7e45cc33940c1acf61a3c34c8697182e1a3c34b8c350182031439a871b115e210c42a80c30d1e1a5c62488af108616a439a80c7025e13f428184d707765db4a2f92c50942111ca4c81870656237c97b81fe818f02a499a40c389b20c22060c0c10186571434b868f0e022c4cabc8c48818b14fcae240c38d2e1a3c61a40c18d2e1a3cae28c350e6a14fc061871b115e210c27e86e50181030e34b80c2818314fc38a88af10861a5c39a80c10776030c28140c18a7e0302061c1352a4d03062cd87130d1e1a5c3468737162603049768bed040e478a060d12b03421d5a05bc3b10a59025616589c281273504141903080ef2e5c049972900ee02541a080afa9020002049c09507ca01de5cb8bcf012a024c5a7807718561a9412f97bb015d01de5e78b9706ba024c5a78077016e0af44e140b780ee47b419880b7236242ac5458a11272602e66a493171f0902de8f68095065a) (ReplayFast.packedGroup 6 0x36b44fb8675069101260098005003a01fc03e8081009236b46db829d2a5e36ec1b487471b5d012600293af0026065c05a800b00fa0204024834527b637bc6f2935b23461c9c6df8d9d23a237b2024d8370092034407281e88093001403d81890149007603d808300fa02046f58db3053a061400e4005806e0124009807d015a001401b807f010602046f58db3068a381405e9419039e371c2c085a7017e385c05d88f5120223e447e891306de1a4c11f40bf80fe020c03e80810e8e386c2538e130baa267c4dc89e514120dbc3499532817b004c03e80831b6602046f583451c0a061401b80bc8177020c03e816102de369428e8e14815b02b405d40bd80fa020c0408deb23fe172c70d87471c2d02ee0098db3010601f40408deb03120a7414f807b00da01f4041807b003e477447b83b303561b0c96882771bb902b601b8049ab12114201bc01300f606346d9807f010201f46d6829f006e16740c697990e1e465201bc5a52669004e33180a900fe020c04080370106004c4db93eb1381011627883ec806f28244f293491126216c974913900ed004e009818b13e5004e03f8083267e216441992f48023065c0ad80b5001602ec03f8083010217343a885a3002257ac00982c7008a3cd40dd81b71cea3d842a890210c1605bc01b82171a361f1420e87931dba407a022c751308e168c02485bd0ea2168c9368045043e231c19840458b461d442ad860480271d44c2385a3008a53b48c695df00264634024c7512e065cccab740458aa201146d995eb058a1d442d180490c0a06d4198404980fa020c02295eb058a37441608df50ea20124706808300fa0a1464584171c3101266d981f300fa020c70a85a304fe377417c80491792182ca8282850216322a024cdb3016a02fc05d80bd00f6020c03e81b5224200146d2816504d901162d180450396089410f85a3053a0a9c47597c2808b57ac1628751308e168c0c69703089e5ccc28880d30c024fbc39080ad0665004e2ba85732b6100460ad80110b461d4428a855b0282004cb888045009247840db860a8093168c041807d0102073c112848b1bd6322c13e80c51bba0a0c6fa40458ab61d44beb83a92bc61802009c15b0a2a050416581ab0ab60044af585a30b9a065c03e80810026073400292c1008a01246f68faf2a02577c6ef8e210c9a383a024c68d00fa02040248de91b463ebc0b28ddb04de23c2024c15b00fa020427c8959132e25dc186835d03350116041807d1c1638546d281650089004e2ad8197016a002c03f8081009205140db80132a76390c79b8f330272335a0a2c55b0b4649c49c097f31a41004e05a800b00fe020c00941418ea2481c0df40139e7a336c72381391e750046af587510026156c0088145028211c40da8db2837f0e3c0fd41458b4606fc23d40138b461d442ad8e61002213340a094f12f9a10bc0da88c7095e36cc23583fb08a500463a8855b0b4639840a285cd032e092c00981b50c0a2f240088c99076e3e92125cd8912e9004e05a8003017e02ec03f807d039636cc6da8c7d24ae365caef816b002636c2008c0030176020c03e8e151b8e004464541fb810601f404089631346285410d90cf2691056e0ad90e50106020451581fb04ea277c1258893269109d60ad890d03f71d043468a2b03f6251c0ad808300fa020413a8a1b1cda25b41aa9349061e3c7a13ac68d145607ec4a3815b010601f497e8895112622243f7883511aa09d44b686a7138e165431a9319078212dc4ef8fb10b5a5bd44c7427580fa02041aa92f88497056c3aa807f0106216c974984913f107ee125815b0b46020c03e809d2492277c4e38a2b03f61644349882f08ce0f047368a1a849725b451581fb11320b8a0fdc0830102551a0add1c3123607ec0ad91c313f2160c03f808300fa4cfc42e87bf0496277c01d934712da251c1aa8209035d092e0ad81fb238627e403f8083267e216c46b8857108a16c42c1807d0dfa136429e84fd1b0605840b6898f2ee21c241ac8749068e0d2435597b92582092c19a826f11165e840d5424b9b3601e465c41fba386283a0add1c302b505762c7858d1251056e507815b02b9062e041807d01024c6c9a5934882b7056c4a3934700ba28ac0c58a1b028e00520c5d24b01ea25b20adca0f02b625b40ae8a2b0316286c041938b033f0eec0d0418b81062a240d5898f09f628aa0aec08300fa02044e3931b105e219c9a48a2a82b71a6c1aa858f00fe01f40ad89df0dfa1cec3df81b1026a246a0adc58f00fe01f42cc891b041206bc3df873b0df6612c50d4141899a283206fc6b101bd00b611180cb0059046687b86af0dc64a7a08ad3fd132902365578111269101a695e85bd2f96577c034403baea6152c0c58257215e4d1c0ad83e1079e0f7c1dd928509c634c49d6832f25c21d0439f803b0e2203c48cb91d330a2144496085ad220e437c1a1860d25be43b413a808d0066045408c8b0921ce2baa08ccc970f860a0c848411598aa2a9c88b8b12811b53e41a180ab049a13fc3178877224e219c08a808d1636314472b8566822b044408c8c971b921f0c14181730f3e067a046d6370d1100ee0c5825702b60f3c698832f07be138c789870f06861bfc2a590af250a59fca8892e10e7e1d041f08035022a4eb412681fb0cfe1b0c35f815d0f3e172c12582c3053a))) (q (ReplayFast.packedGroup 6 0x184434886fb122e1fec3fe88331112449c00e8a93007a295c128921d07760f0c2a5930b1b7a2a6c08896f71486040486881c7267e1194270828f052205f4107403d95522abc543801d006f00ec549401d9546163434886fb0ff621f4c164011867e4c2412b82e4800b09a419840038006022c002400b8d1e21ca002c003000a1c5c3808002800b00144578011000600cc50a8003184a002a008d1630175002e4579163010602049a48003006622bc3f38a1512ce1a6c0018237049a01f404082b4800b020c0408005115e458c01b4005a372000e005815b0106020400187e510ce00da001c15b00160014001895106aa01f4040869b061e0ada005c00b000600141a980a300fe01f44768207129a57d440387b725e606bc0d4895f0b12164c097895d26722562005c00506a601fc03e8081061a004400582b70e6a06bc3de880d23a90046002820711e20c3403e808106ba1a6c0cd400b8fd6202c8ea400582b600144938003123e01f4040830d12460d7400587350335002e002815b124e000c48f800b125a1bf4008400b800a002c499815b124e000c48f830d06a201f4040821b0fd6202cb6e88e88017056c00289270006247c18680a300fa02043a8859f12460d74bbb819a8007007400580a302b601fc04180730006267c4f2858900f601dc01e87b90f6a1fcc89385670ad254a42d686e50dda1c3c2a6853112fe053c19e403d803a000c005807313ca16240ad899f06a601fc03e803d035d01ee4f2815b133e0d4c03f808300fa13642b6803d840e241a001c0a30ea201cc005807f0106020401e889310b601ec001809b0b124ba405283530d1e54ca052c15b0076265a04dc00b02b6020c040899b13d20d4caa785810b2a43a44db4003801601cc0518751007a224c42d807b106a22543df888902b6026c4cd8003133a26da04dc00b00e6028c3a8803d1126216c03d886702b601fc041858925d215a4370803b132e0d4c34787fc807b028c3a8800b0106020401e934900f701fc04189f30b124ba42b389d70b5a28a201ec0830102449c01e93490016056c4d689f3142a0d4c2c48218807b449c05187510016056c352803d135a27cc1a985890e8626742cf89c113ae1bf4b86403d8146020c040868b007901ce0028083010201cc42c888926922502039c00b000a24c403f808325d200ec496401d801600140ad801d124e24c40568922803b002c0ad807f010600741a9899b267e216444489ad0146056c041808125fa1a2c4d1803d830e06aa00ec58f0016056c03f808300fa00744cd933f10ba1efc0d7820911e90076005807f01064bcc10687b50f7a449c406933f014a0dd2009c6fb2711003e37d955880170a940518005002601cc00e800b1282270450483530b2a1a642cb937b2a561bec05e89888017020c040868f26921abc8b18c2280071a3c007800b000601fc041807d01020d4c2ca8635163e553c0d881af040e00f41e5401d82ba01ec347818b003a24a203dc94113824bcc97392f4803b020c040835325e61eec3df8889003901ce009815b135a264c0ad80050146062ca24899e8027028c0ad80830102166c35390e9002626b49a486af111e458c43d889b0e1e13ac039807b0aa6010cb9883b9016e268c25b81ab0b5a55c2039c59b00e6579203dc68f0d4e028c0ad807b0086268ca3786d5049a0c14058401389d6026c03980130e121c1c0d580c50dfe1b8c36e80a30b361a9c9bd807b0106020409c805d26622622039c15b03264c82009c09b0b5a028c2cd90e90d4e4dec0ad807b0106020405f805d00e602d41f688e50ae60d14bf6983f204604e400940738a9a01ca05fc0050106020405f888d269102fe4a08a0906a608340a2409b8146166c00286a726f615dc2bc8191017e050404d894114120d4c106858f028b4bcc3da87bf0f7a42cc43a880d0e924dbc2ef41418b36028c353937b2bca01ec04086dd0dc61bfc38387090356031409c805d13121abc17d40bf8b36001405186a726f6579403d8083017e1bfc38387090e8a06ac062813900ba23344a08a09041a450c9794139816a3552062c00506a6248a05fc59b0af206442bb80a3000a1a9c9bd809b128228241a9858f25e61efc01d89d70dfa1cec34b80431429026e223859b0d4e01ec04180810d1e4d24ab286af22c60d6444d88e5014e0f7404d8489087a12dc14e95f10dad02d605386a722a1028e00289470146164c2ca89df250a271a051c15b136600144a3835300fe01f404080b512da086c3f687bd014502d605a8a2a817b0c54b2740b582b626cc002894706a6020c040868f016a551c3fe40b582b626cc0418081000a251c1a9954f14361a3c03f807d0dbe1a2444a93690f7e598a051c1af040e246a002c0a30fca219c00280bc81470014051896d02b626cc03e80810435028e002807f00fa020405a818d1456028c6d68db32a5e1abc6dd40a3800a056c05a8a2b0176222446a89b3014603342d6953d131d02d600289f9016a216444480bd945602ee0418081269102d6002807f01064ba401d89de80230d4403e8081016900160ad8011000902d634d9726815b0d7403f8083267e46dcbb840a586ba25ea024c163157d00160028014806f4d244d6401d8d121b7c39d40138d6206aa002c0370026001400e80a512aa0122052c07f00fa020406780e3030a) (q (ReplayFast.packedGroup 6 0x26e32583e50cf6026c5ed9633240220142d690b30aa658243354047808e02ac37d80b10d2e0ba444d81b90306011c05580b10432219408f91c30285056e14286d482872dec9138bdc808f060c0a1859f001653e408f855b271e02c40ad8695008d056e00594f9023e156c0588315008e284cb0a931e8287047c2ad938f03061bec00580b102b61a5c174889b028606e618a97092c9e06b63578ba682872f040a1821317b9011e9c786fb04322194096804717b904b618a812c8307047c28a80ab07ca02c40c18ae71782300c0c3c20d001d060e08f86fb0a2a02c434e88731136060c0c38aff01762a520c3c11f043a060e28a83e517b233145ef41758df61cec3df87f50f4a082429e8135035a4ee453f817902ea06cc0f184dd11421ddc3d48182823f047c0dc818725f64a1456e41b9823e002c34b8c4a830f047c0dc8187061e2d820c3c0b1023e002c62586fb0ff607046058c510d5e061a0e0c6a713a231420dcc11f0016312c05882e911361b543578c5081fb0944ba2400b837212ec0dc825f023e02c407e8a891d7e19f456e8c29002e47bc62886fd00161a3c418889b051a0f5436a40fd82b606e408f80b1151207040218b0713ea30a46058017200e1bf438386b10c2a226c9048e511af21b5424880fd03ca0c2c09341c18d1e1a6460441b9823e02c40218b61160e01ec1878add18521bf43f880172d2219e46058d35049a01020adcf2d17ee1654579413b94d64a145a6411f823e02c409d89e716020714624413b846e3094a498ca32d4a06e4187824902a23132058c1c10162071c1a98bdb17460d545ad815b18961cdc62491b900fa22bc45b8c4722c61e9c0e987f702760cc43539251025e09a454b8c3f051a5ee484882090a824d2418281790806484c7cf41d3838e0d5405881c116b6095c12e815b189646e445690b30e6e31245d1807d188e1c04ba989652d560d642d683492b4203b20e0c11f02b62ea4384873718a2074c1988269051a5ee43578df913320704a6041d3823e056c6288ba90e1209340e7c6af02fb51bc43d817c838f056c0588b01023e2c1a0adc1c723862b6439b8ac902b62c120e3d1c301620d4c5ed873721fe2dec5ef87090d5e05f443d946f049a0cc4134828d2982590c0e0c35922c60d2444d8d910daa47cc8de86d8837f2dec03e8bde816302c458281bf01620d545af41bf81623094a138b0518a20d4c1a08bde816306fc54481bf01621cdc0e08353038e005c03e8ba8838f509c1a08bdd00fa2dea0e0c737160601f456441bf81621cdc0e081bf0d72071cb4d8ab8838f0d541a98b6123862cca0e0c1c106aa0d4c5b083e51665070655c8b0706a20f9456c40b1aea61cdc3808237184a098c12d8717115e22b48b190b32d4e02c40dfcb5d06aa2c0a0dccb5f092e2d720dbc6af187906c63578c5e835f4eec21b403d8a7a00f20d5c59d0d4e02a422383cd090d06a61a3834d06b205ecb34403d8b6200f2007d459101e003a0cdc6fb0d3e31ea0c5d5eb0029061e30881b883031abc0bec88f11a6583c6fc4163831a1674065822311b905861a381df057505767a28f2f0baa3d020add70b0d5e269a05fc0fd092202fa0abc15b17ae010c0ab415b82ae08dc0ad8bd30d6227fc12f8b3082b7055c54481570cf21c4c1908a91068640ba0abcbd1028604fc5eb41438aa6050c5e9867b0a2a100c0a2d36323d251ac29784eb29fe563a0a1cbd10d2e2de403e8bd480c7168473640038006018a0a0c00322e904e600181ee824f000cad24111800645da080c00329690326001916e818b000c06440bf80061e2a05dc6970df60c5419d40b7afba3b2205ac5a30c0102c6677861b04c902bea8883a6815b13b41fd9590814b46fc04a40a399120d1a050c0a10412081c5ec40a194de083454a409b988e145461f4097830234b2046c34107ca02ba045c2c529c9020e629826f17550206252860680ff4e7411387550f36134c265874d11820e5203dd75326aa138c0a18639029623841ef93a9250a152c284856307f644a404b842f20fe12848b685cb0a5d00de3578b1a80231a5c093400580f62aa45578cb107ae295c01b8005150e01ec5578aa907822d0c9c5982708724af4088400580f62aa45578cb107ae295c34b86fb123a03d43538a43038200443fd835314f24a14549800511365b7c25b807f0b360684a01983901420f743a6944c80ff2abc03d8aa919620f5c52b80f514861a5c37d80110d4e07043fd835314f223549288aa3250a2a4c42c8a9b2dee477cb28874e800b03d434b887922c60b24a378df90776093414681a100090046557807b155232c41eb8a5701ea290c35386970e72160400890e925da29e42c98589062a324c5498a9b06b20cfc2fc4011a6fe004402e407b94d21c246588aaf00fe01ec48e807d002e2a2433c8a571886226c44c9163216625941ac834706920a347d792c1011a603499389a5148633d4549407d80fa5b5a03fc07b155e32c4b4880170c2e29a4b5f807d910a220c8b188d52d4d01ee3478aae80e70f04164889b043900f60e9876b10d64c4a008caaf09d22aa40088a87003b03d41b6401188aa2474554803d1526004400e403d99622abc1e08157287e2a6c1469372803b2aa452b8a87003a027465f8a42803b295c00e8355002a290a00ec00315462a1c2c68aa9155e) (ReplayFast.packedGroup 6 0x315c0cd8aa8830f089c2a78af68233027462b81190b3a287405498470d4e061c0d581d307120b746a641d3b08e28741c581878356526204ec2270b460274510818d26e60b1c0e5409d813a16b459f409d813a492461b800b18c63064a6d935f0579047e0c381d3002a00ec08f93bf00ba0ec488541e386ea442cbaa8804823f047c62b418795520d445b7803b18ae061c39c81d3042208544df8709176d074e1ac834902f64c9c0058c57155208449a38c37042a1e3a0e3c1bf0d4e02a45f781890383318c1d886af143a34ec1fc8035062a4d049718016837f56ac60c911f037e00ec61b8c6329b607020dfc6a9037d07160df8c1917de56ac005858703722edc1ae8f2716de34eca85808b069906fead5800b038a4cbc0df41c582f6168c9768bef183256ac0058587223e06e463194db0d5e1f742d681c1186e406401d85491b162dbc429860283831abc0bd800b2dc2587c42c885b0dc6222446b960f269106fe2d192ed17de30642c3911f03723c9c5b7855d143a318ca6d9649002e069c69d92e307d906e665393be83372dbc0dc819b162a0ae461b813504120d542e682150b164efc15681ad0e76002c2d687bf2c2237520dcd71b183230dc2c593bf16de06e458a808f06aa0c7a0dcc18716de4efc61b858b0b9a0854b8d81ad03362c520d6c3552d01066e2e68014830f17342d68ca92fe9060e26c858b08b505d62e684ff0233306425e911f0b3a06346318ca9248216b421c8118828b17349d78145001606344fb8385264d040e2e6859b0d4e287458a82090e861d5c0d083dd079a02f4a26803522c20e0c1d28102828b173402e8c37055a00f458a414382f62cba09dc2071551047e1088aa8818f031c7dc811f13761abc37c8a232ad61c6c2d685b106b222bc45a800b110613ac6548aeb0fee4ef45a2834904ba5b5c0c988f31829047e2a082e0818f2e3425e80c70a82298a030c32f00c2040e2cd95e503265fb44a98986817b095c49d40af8df626f2055c04b0c1243b2046c8cb00674994198401d8b36002a008cb9d158e4ef4590400b8156002c008801d0aa64e3c04680af17b603d45ef4011803a154c9c7808d015e2f6c0088bd9178212f4005913902ae0f048c28bde802300742a9938f011a002c055913902ae2dec0578bdb0a2a00cc5ee8bc10d620f0400840ab803a154c9c7808d015e2f6c0058b33015602f46bd8bdc817b145481c805c815700742a9938f011a2ccc057813b17b50236055801d0a2a19ec1b5808c815f010c00e40ab803a002c05780ab017a0b9c59140bd81562e9435883150d364d045d340ab803a02bc005954b01560b9c5ae40abaa9602aa057c0af1746552c62340af817a002c0578ba70d221abc07a97092c722e2444d824d10f24c24c168b94817b02bc59180bd06b20d1c14688970fd221ec2b78ba6817b02bc591830d0d3e0d440d68c92815f007434b835d06d6522c4d586ab0d5e313433d840321fe19ba046c4030aa60512019c0a90d4e53c42668442803b0074038808d00660072046c08d001602bc058d39d1fbd02be0578015001502be612801c811b0074005808d0eaa089c38c8c48811b002c00a8c3f003a1c0438b88b5115a1d9c859801d0e02002c624868f198a42444b296df180a0c141ac84b7142d0076005801d268e30a200ec08d189602bc5b08251003a302c34e86fb0b2202c45f0876124f102c60468c4b003a302c1e080af16c2094405880af003a002c6058b6113f621e444d8fdf045a3112057c08d1896002c05e8c510c220cc4097801d007630a460589fb2a163f7c05740bd817a2ea412b800b1a760234625801d181627ec7ef8c4502060d643d98c5125c6184400b91ef14f9040e5d48709049a0234625980f18a102f65d48709049a0234625801d181600ec61483c12ce2314464f887721662592058c01d18160234625869d0c6502be1d795e6811b27ec005808d0143097c3ae87a10d4a2a240fe829f015e5aea04dc67902050236046800b002a3144357801d1b0a27ec5d48709013630a421886fd1ca23f7c3b0409b8016027400a408d80160d6404680151d8e002c4f5834705e21d542d192b52c2502361ac8c510d5e2d8400e8d8518162f843b08311068e0a3403d8c2908621bf4343951f08b2391200ec01d18961a8c62886af0016051c5b08015262a2f84ad6889921665c2c5d4401d801600746284065878218c4151400b823e470c08f80650016011e8a6873f2005002e0588047011a047c03285150016026c02e80a1017a2ccc09dd24b17bd02f602e835d0336061c5ac40a196462dec5d0830d2c820834b44409b81362e8a032c00b008e01940508ba517ba2d74055d5d51899028602380b11af61ac4599813b028501965ad8bdb188e01945d1408d95b22b240238ab9061a002c580869f0df6047c05893cf0fb6593c2d68b030a2a465c02e40478076023408f80ab07ca14540238455054a02c405e80a100ba1a5c007815717b205d453740bd823e02ac28a805d011a1a5c1f286fb01622b6405e8ac88157047c8e1808d01562f7434b81be8157047c0468047016202ac3588143139e552c1ab41438d2e0ba461140ab811a1a5c37d8047023e02c45818ba5062a0d749f3964f29ba16b4a788a38811b047c005808c808f047c0058047011b2c045d1809b188e09bc046954b17b5))))) (q (q (q (ReplayFast.packedGroup 6 0x433434186192a89000e8dc88ad21661c048e0813f2d5625940f286bb116a1d9cb6f88af22c621540018837098a03ac0bd966a827f2b0449a957914a903ae357843b217a1ba434140dd8eaa1a8c1ed82352c4a1962063c0670b02612c22482492245027661280a68043029c61280a7018e08dc12691b9116a1d9cb3e802113fe0c3c35586db096e0274a2391b9116a1d9c18786db228e09244ff88af0fce1c0460d958d08c627ba04ed5250b5a51dc1ac89eb264a0c9c04e4021818e029cb3e8237049a46e445690b301ba04fc075830513d60d648ae8021228a42dc94a85ad0d562dc4aa6952481d746e445a87d901d60a1a09fc70116760d6c6ba80eb82a2099c6518b7081bb031c053967d237222b485988b50ece1c041679091092e2594b6f830506b212dc4f58b390cf2009472540c7814e031c351940d07b608d4266910900f2153c21740c7899a029c35183db018308d42cb85bd2eae153c301935d0279029e09f80dd014e03040b080eb018e029c9d592852c05058606380dd027e16042c4800b02c25964970806998fe15240344161a50a031a075c0c7014e037409f8e2923724a1445687f7030e42cc76892c1126e120ca72834706b245142d6930f2bbe152c29740c7814e037409f80c1027e037405380eb237222b485988af22c61c040b080c7250e0d545b696a716d6455c005957914a103ae0b080a701d64eac06e80a7027e164c06040eb827e03aa063c13f00ba031c94393aa818f04fc060805d027e4eac94483550a762db4593871b02ea01f445788ad00162dac8b190b309d61c4437b860d2d561abc06385ad0d06166cbe44161814e59ea075cb51049230d2060cb1304922af2053c0dd027e1c4c38091b9115e210c0538b13007630d40608c550a7605d400580eb22561d5c553819f2f3903ae09f8b130a7646e445b887108be305a060c13f162630d406094f91a0a2fb409f8aa72af218a400540c1827e30d43538aa7018255e4682800b14422fb2053c0a7237222b485988b50ece22bc8b1870101ba04fc38996ab0d1e125cb6f86af12ca16b425b83592ea601c43aa871924920e444d0822104521fdc9b2808d04ba0d1c0b0828d058a4d2451092451c02065479292370801029e06e80eb237222b485980a700161abcbc540a7a37222b485988b50ece22bc8b187012d561a3cb6f8965018e16b425b928506b2029c21c93612691029e353859b17f652b42bb80a7017a13ca075d1b9115a42cc45a8767115e458c380813f13fa1a3cb5590912dbe1abc4b281e5062e0c2c248813906b220dc2628347051a433409340dd80e20664011813f01ba315469d879b007630d4b91800b019a03ac0b140dd80e2066401191b9115a42cc45a87670e0204fc848868f092e5b7c4b28305096e0d6450b80dd04ba095c0638a0118a64b8c3d940c7827e031a0ccc0b10029061e88780dc82eb14ec38d88b710e222bc42a8843033105161318236827746c403c82d8823f455c00541198aee002a081c69d04a502ce297840f0c0502065de96a91725008e3aa85a3004601e4bb4854f1cc1008e04089eb167e07e42d1822721ca0f64924939d0046037400295310bd2144c17f8a488047020401187550b4612c204ec32b2ed1020618d831d273a089c2d192ed059a072c2a7912501024982047d13d26f9016e047811f00b5023e02d8119030e315c00281a50076040a02dc00501662fbc50e805b1fbe4d1c62b819b028a05d202dc005001602cc5f78b1500b60274047411f8232016a059c11f01662c542d1813b034e0dac0e381c50d4e02a40e0411f8166047c58a413b81662c5408f81ab16de02cc58a8331049a04ec0dc8152827704ec00585870b0a30649428c3683572dbc186835101662c5409d800b025e05240028c37277e066c2c284d918ae0ae47eb87fd0fea436429c9127108a0d6414a8349077606fc26694e082a70d4415c92788167512c002813b032e02cc047805a8167065c09d8a1d0166016c19f820b21e102ce002820706a630dc682880728b1027601d8c3709b22874924809d0a9e30645db8c63007602f4a4786af002e100c38892e3016633bc12e8005073a0cb41988349069a4d9485597752f720dec52440b38c1a24fcad3408f8016315c156803b186d016e00280b300b6061c62b819b0b324b8202dc0b3066209345b7830f0d362c541aa800b299e162414694e5011e431402d949f277d02ce09780b304d20a3404792852825023e5b7830f0d362c541aa8c1902a6023c7418c6918d60c841bd91fb126e0d22059cb6f0d362c541aa8005030e315ca1e8209033613942cc92850166306404784bd0fbe06cc8828ad50f7e31b439d41a5800a061c62b8119162a082460c8c630d5e00ec10a80da830f04ec5f78a1d030e035e27287550b2e4eb42aa85bf01ae1704110827081af034406b4187800a046458a8c37026a164c9df944b02762fbc0c38b6f06aa1cec3df97570a9e05ec0d28af6830f04ec5f78755249222e209dc119162a04ec0c3944b02322c541a981ab100e1edc6828c3709ca00ec5b7850b29ee4a140979629183106ae08c8b1506a651620c3c18706ba2eda0c3c119287a0daca2d8c57162a0d4c1ba88070f6e512ca6e81e3277e16b42cc9055000a05ecb3a812f25c1046608c859d031a4dcc3318baf2a15046608c9347030e) (q (ReplayFast.packedGroup 6 0x3c406b855d0b0a009406c81b3000a0ab40fd92a701f621ac4218855002a0284a6180c300b60f040b04025804a06c400f80f1004a029c1a880eb0b0a1bf4439880709920372012c0eb004a161437e80dd003e03c41ae80d72422080c07d80170b4634ec0d3950b11ee095c67740258d1a00840d58025284d020610380048007000c04041b7800606da0a9c00302a5016e001805a806f000c01b400580060012109c003076103de00180f6802f000c00b420f8006514a105c00325f507f6001914e83f7000cc3341ef80065a8a0f1c0031df5074e001911e838f000c56e41c580060ae20e0c003290906fe00195f88373000c8f741b3800655f20d8c0032d0d06b600195608357000ca2541a5800627220d0c0031321067e00189488337000c5054199800627820cac0030a89061e0018be88307000c600417580062e4a0b1c003169505860018c1e82a3000c5e541498006304a0a2c00315e104fe0018b0e8273000c56140fb80062c6a078c00317e903ae0018c3c81bb000c5de40d98006317206bc003145903560018b84819b000c5cf40c780062d5a062c00316d102fe0018b3c814f000c5ba408f800625ba03fc0031761019e0018b2c80cb000c571406180062b4a02cc00315f9015600189da805b000c0108063289500860018e86803f000c5de8003003e002c03f8c3d09b2015462e85832afa0104001802d00ca097c02d824d00b2307c010800480b321dc081405580060194016825f00b6095c12e824d003e002c516802324923a1c8788c1f187a136402a8380805b000c00f8065066242ac5de8005005a008c13497b900b21a94544813b002e1b0c8f7820304de0d6468b8edb0692059c6c58f5e80b3000c00f800b145a0cc40168065004609ac92a8c3d09b200140108e87183e161c5de90ab025e016c1e082a3108e210443e9469002e0104022c5ad191d010689390b3053244da016c003003e002c0028021183e161c5de8331025e0194152836b144e28b462e957d005a2c6c0508149223e30f4c338067011e250c3fc836106be12e425f80c4805b000c62e801f00160194156803b18790086001801f00160194924928518ba017461e803d055a2c6a00fc00300ca007c0208021183e1a9c2cd832d074a5132010c00300422ef4016801722b647bc361867f074500b60018041005a2c6c2ca8bbd017e0cc4855812f0042016c516801f008a30f449d8ce1078218ac1a488d106b244dc2d680ec808b5144020c0650076000c00f802d163601940208c1f0d4e49242cd90e9289a06841c18c5d070a0dfc002820900c1010600180bf0042016c016824d008251140028bbd000630f41e0845507020b2437488852bce489c29c98670d9e005a020c003005a015200fc003003e31740168b1b0042016c032848304ba0cc461e8059000a068410498671e9a307a00fc01f00ca492411e402d80ca34ec0018065145a00b49b9939b053e13ca016c00300ca0634066859d044628b4255874d264d00860018065145a029c020859d031a25ac06c80450cce00b401040458b3a06341118c6f008a2082020c0651512000c03286a5144231740538c1f097a02fc516801723de1c1c7d4911b06b216b427584bb04be0d2405e804103264b040fe86f11ed5029e0538064817f000c0328e872896029e1ed81a080ff00ec032406780061bf462e800b2afa060a032c003014e31743aa806700b6019476385a3056601fc181406580062c6c5ba806700b6094437d80a718ba28b403280d7250a533c3c88c1e80cb000c033805b16ea41c4a2283b5002e029c62e82b90df61fd4422887b187a09443aa805501aa019460f854f22ae168432c84cd2f9a3d1a033c003014e31745ba807b00ce30f4b438c1f0dfa164418780bf163641c41758e830fe20934146801706620d346af8ce0817f000c0538c5d145a3f7a053c0030b9a0054838944f16ea2ef4053801723de1b0c8ad87f104de31d2053c003000a5a1c2e680151636513c5ba87110806029ca288331060e30f4c3390ab09d61bf490d81ac814f000c2018711000a173400a8b1b16ea443c00892c1073a016c0788539051630f204ec0030d5e2ef2038c0030d5e2dd202fc6b10361013e18783151671009692883428007029c61280a7000613a405380030c72029c001823707be096c9c290b88043167406c918704b1000e00180a7046e004612d890e8007029c61280110006029c37c8015237222bc010804f0e6e5d4c02f8071228e00945b34071962e2dc4c178c5880bf5d4c00a8497004a09245b2404f802a017437c8873009e25a4012c237028a5c8c1ed800b24b603ec1224021802a08dc12691b9116a1d9c37c8021004a451c5a4963116cd009658b8c1b05d62dc2010d1b9116a1d9c24b82490d5e2d946bc8b468023000c02e86f900ee46e445788b51106027400a8011236a52e44398f812d9624d2001c071013a00840538237028a037402f80030b2e288431d85bd0a9e4af4012907526b9017e81580a680071c040538021013a031c0a280dd2cfa4704001835513fe09248a38b170d56511a001c00b0e02029c010809d018e051406e967d238208dc12d8003212204fa001c701238209348dc88ad216622d43b387d9115e458c2e68317061604fc35789652d565b7c35d81e500060a2402f8139017e20dc3f184c50876) (ReplayFast.packedGroup 6 0x28402d80130d5e04640a4843b177e223c01d887b108a083c03b949121760a5208cc0130d5e028402d85b1069a0a3499788a4800705ec0c480030142016c06b81490402083c03b84d91722004a001c17b01ae16c400980030366234442a96e5034e04620d9c5b12de9069e21d933f2dc200ec03b418181e20604005418fa786005a0c0c1b3037e23720a1c31502a1046601d818281b3063409881fa81570cc405583472fc20d3408c81bb05a20dec9c940ab80261abc347828d133237e4a1f888f22c6221c44d80d90daa0c1413f82852392005c19897b90286340c055901682875ee4198829f054a050c16381811196105c304900529a6378a0c0cd171906197ca698cfa82870cc4ba982d9027604cc68b88fb0cad04a6126825f00b6004c357946f133221dc43d828d03020d34384817b165e01fa090c32f065a509c08c824d00b60a34373801281ef1d5c874801d06860cb4a13824d00b603dc0094119afc20d34082c1232fa503de357946f133258e443b828d030e050c1a640eb947e2a7ca6e8a7481cf0a7407280d10562270c926825704ba097c12686a705aa035c4c190ff069a038425b846f08f243a43ab80e702460cbc392839328364b64a1793f481cf1d5c1a697532fa600d40b08119307e154c65d8fe681af5d4c35385a9015234ecba783f90ed2131c26781e901ae039c2f082f527b5035e0c297e10cea27da031c0a90b521a9c0d38d3b07f24f6401a402d8146097c01684d301461a94094806300461d549c685f30bca035c3248667081e569a06bc6a5122a0f8c20d92df233a51c44c686ad01d6063c44f402d81461a9407b812900c6008c00b92ed01f6004c10586c3037200b418e80d705b20d6409092cd03a610ec67e9008805b04a405186a501ee24540fa82192fc2028c35280f7122a04a497681f504320aa40dc80170026185c07d8063005a00441468685111e2114b4986030a7251cc082818283eb08a4110874d21ad074e10181748253028c2e1825f0996028c03186a50eaa1b0c094861d25da03ec10384de8253132c35297fb0c8e571c7da83d1096a081c07d40f784be028e05192490cfe005c008801303721b0c83b8ea906563f4c07b81c500f9028e0e980a3002e004c03e8174814719fc00880a303721b0c83b8ea90b3e1d5419585551cc2014a051c05b004e005c30780110146041610b80cc814713640ff402781f606b4078854f023240ec00540118a9e00448728005025e009c051852f065e0df430184111531028e013835900224394a5f8105019a07d40af81292c1a080c00b4027814604bca5f90e5020a088419783870452004400283310692524c93292c113e214bc63c8409081e0ffc9ae85a101f64b3c0c1844b004d028e008812f0eaa180c1ca84d30439004605185e70eaa4394a5f8227072a04142d0812f060a060c2d686990022278c00b4227a97e4394082812f019a0d641018017002316b4066870906620934008805b149a004a051c0a303f24394a5f8105025e06643aa832f06ca0df42a78b4081474bb405190e5297e04bc00281050eaa0e5411485eb06620d241a3949324ca4b041628313061e031a051c12f01460cc210ec27306610866073875506ca5bac1a34105a1ca04bc0028135043204141988227028a4944346821c844f04148728219025e001409a833102721a8410ec139292601840348013249601f402d8ca3002d086687281052492001409a814500c2086434c8017043701f40094219a1ca0414544805b249205141e0821906b20d1c1468013006e50fa10cc10521ca01843848a8900b649240a283c10caa004a10bc017291e004a082cb3f025e153c1138755042e0e54bb49125044e168c0e481f30eaa2f24082939d1181085ebb49125020a1d542d1822717924e743a642158aba172a105c55d089d081e2ae8450801715e400541fb8af6002a0f1c57d0015077e2bf800a8323064400541c78ae6002a0dfc5c7001506ce2e4800a835b16f400541938326002a0c6c18d00150586278800a8263167400540fd8b32002a07dc597001503c6275800a81d702243a640d98d1e5b7a050d7530141035e06981de81871ac433640c199ce565a053c135000902062d6914913525bd2034c0a70102030410580692031030694280a78182016c05381be8183004c0608251018604e42c980c6818706fc040924901861a9c00985810e6a1abcb8484cd14be226a061c0650b26055a060c1bf01021abca37963910f2226c62180c10b26019492481388183031c9248156814f020405381c70d460f6c26680c0814f1eb4040c1ad250a0172012c0fd09521f52010c4d91101007e03b815729ba0162009c0210076004c07d808102c2009405340138026030c02d401381ae007c07880a706220d441b98807101e02040b080210f62004c06c858700161554bca40d781020584053801f01e20c441a8802106b24c9c1a3800b051a030c02d86fb06f2431a061c07b004102069428020804b008400f80f100f6016c1868ee0804302040d88081004a002c00f80c301020084012800b0b2e1a3406b81ab01d60d641a4834703220a740988f7511ca0fa468a40eb803e03c4a4580dd9512005a061d2350041020600f80f101d6030c07d8d05100e078c04094588187030c01286bd0015030e012800b003e198a012c0eb003e))) (q (ReplayFast.packedGroup 6 0x5c03e8051055a0332033c0132ea6007400f825d04be016c0338349069a07ec1ac828d27a5019e00e97530322064c01a83cd248e039c359406380c60164ba9801f04be016c1268c810025018e03086a70036494409481210156004c02d93eb00a20372030c0610025006e00d800c80c3051c07a805a80b31abc00940378d1e004a001c00300c21c2409f8037002600ac02c8069051a01c403d80670e960d64031834a80cf234c443806680f70a340d440718026000c01b8069051a00ac02c80610352016c0098003006e01a41468061033e007c1268071002e09bc4f64071849a03c402d861100060184384819f0d1e1c44121862d190250bc43b8439096e12f4859814500e21a9c00e83dd08fd01c63a4874b0b5a0d6407692c1069501a600180610e12067c034888f1112221c46a87490b62007c12680671332016a033c003033e5b5c03340699bf219a402d80678136005a031c08704be007e00d801f03220d9a00fc01b003e0d94c12404783c65bcc005401f8036000c1988013008e2a2403d80170372093c383828d0c2e01ec347801f0cd2222446a896506b20d24670813327aa3952028c07f0d1e01f2023c02b00b60cb4198812f003642ac0098003049e0a340318051008e223c6fc40658d4e007424240478356016c009800500d21e94422888700ca14f428183bb00ce011c10481790d5e590c8b1889b02b62662033c6a7003a08ea032c0130c2206dc066922122ca005c2d68711080603c429b405180360a340018d53017a04bc009800500d20b1c028803519c204941a48359074a00746c380d3089a077c2d68065108a019c0db88a480cf14f427e86e526f10196009886d111e590c01b81b70a7a4522031c28d0036004c02d81ab00c6492401340638c22066c03f86af22ca1c24a6081e5003e0d7c36a86d3062e1244093401b8056006a00fc89b1132458c85980c0803736ac0d580130036018c6d5805b0df6000c034873b0f7e1fec3b388890c221abcacb828d069a0d1c0bd8359003e08140328187014e077400240639b5606ac009805b000603dc03193f110f2226c35786d5040a050c662818680c7011c1a980a102ad011e02c83c1028900be14a811e80370034015854f000a000c1a19363065a0cbc12e8ce11e7e5c548de87ae801b003400d8017002606c4017807d00cd00be0dc81b100265a6c00b401b8036186cac1917b01e2018c7d78ca2803701a4015805b277e0714009801b03fa1fec43e87670ade01c410280be8037004c3889753080600bc37b80a30c46006c9b6808f2afe057c08f8005013e14e429b813900ce0204062402f805613bc078802f008d028e388802b11e649a473980470325027e009805b00d2492a047ce730dee5f4c311936c805f443c017936d2fa5011e198893b2cd63ca4082403b83ce5f4a017c02f22220904bf097d28057011c04f902b0056028c00b805b18fe0eec01d928503de152c89a806903fa4e1a015c02b0a96023a04fc02b0a96138c382804700764a1400b807b00b6183c3588d7b018a058c53e80668057152c97580fd09c600ac286935500760f84a53833129ca018ebf097d30699011e3ac870f0a9a4e3c271913900c6052c19c804714ee00ec117832124d25e0404f96970e7e4ecc20b8d7f25b20c046bd8324813f10242058d02811f138c38240638a9a14340ed87590e1e138c01d840912b605fa02ac4bd00ed0036001801501620154001800d0642542c87f863b1d6603441a18021a4ca5a7a006c00d011e018c2c286fd0006005498a821300421fec3b380130d5e070436a40218006005498a82130026015401083512e32542c06a825b00fa07649718016811f01ec02ac055011e000c04f40a187820542047c003011e1aa4006408f80b6000c010869f0df65364047815106a2094493c8585194e060a047c0130876016c00180210d52023c1288fac811f0eec1e08c7f00c50086009800301b200840b181c10d1e1abc1b6934100b65a4400b402188aa036402a85a30006008479f9715019e4f92010c00301b2542c12680a1002e0154047817b031a062465392e3018e158c02d80210025028600180d908aa07bc0e080a081b302c402a40cb8b625c5c2ed83bb031d018e00180c70d360c3c031801701431ac49a0801280c7015498a81570b46000c063800d2ea602840c1858700c6070ca3684a30ac502860019691013f0db402d406380b64efc1288152801b0634ba98003001a1bd43788e72801b015400681ad01b1003602a806302621d0c001800d00164f242f881cb069a54e404f85e10691003602a80630262000c0b0834d221e59ac22682a1155a027c2eb805b039600343234063a62a038c79f4055802a000e00980cb0006008c0318345031a06140bd80a100b647c41b49393234a0bfc9ed820b0076184434882a50d5e01540ba89ab02a10156357843b0fba587c8249023201216e42db815700aa0c64b8240638196062410080cb031a05ec00180232ea6028402d8347002606ac14686110232018cbf7889322c6216c44d90bd0286581a08cc01309b2055c0db8df922c6226c10240cb8006032c0118f3e8197000c10f80030b46072c0018023069a0b0ca854003800604c40c681190196088c0c04119800604c43ab8743000604c40c68119058e5c540e54119831a0d32001c0d70006) (q (ReplayFast.packedGroup 6 0x21c7d0826f1f96022e33d8a9e810f0144142828125163f82040c081000501ee00180010656473c03d8d4501033f04142828120663fec840867b2a2501ee02891bf14d900e6000832b025e05ac0b48039000601ec7a58ce901a204247b4827f1f223d5c01fc67b04f500e602880010656473c67f90ff14da343c0869478804701f4028853921fe0cc4040803f004600e403ac12b138500e601f9563010e0a0c7348f57022e00e403a91e50ed9021eab1803f1ed239f40ea8117007201d43b6876f0ee61e6487e87c702aa548c09b958117cd008e0018051066243fc0119265012a33a46878d2b1ad219ec0418055062a29d2041c051066e0dc452c402380a20cc406890ad0256008a01fc16502d23962011c051237e3dfc06890ad06620004043808300463a8c08b803e810f014400191bf000240cc6958a8500465cea01fc05101a242b48df80e90662000404180790046387c8408f91007e068c1b891688047000c0288079019e3cfc198824d0e3e19f433d8417010e2a140118a9e810f4b5c1ce40838006044c6b4867d22750206028833121fe48b40408cab1a1e059408b8083021a46fc6958d45066e0c5452c408380a248b4b8a813d191a00fc0f38095045634ac0cb80ef026e1e4c3bd830f012102060289715027a0cc40b58c41010602546fb8080810705ac074808180ea1dcc427819480fb0144041807d21fe0cc49b18ed3245a33241418081021a3ba2041c08300fb0144000832b2ea643fc8558ed31d8a01f413f828101a2033c0698ee92faa3322041c05100fe020c03c833126c648ac75a8eff1c6e369c774816f03460dc454292d71465020e03f808315d23322041c05100fe43fc1a3833126c63b4c141812b1dd1020602890ff06624d8c7698095299501fe02891bf21fe4d8c769807d066202549328ee90506332203ec0010656232c7628281199101ee67488cb1cb101c683e8729210101a600180011ad21ca46b240678d321a5c5c6406180c201742c4805a80c301840318b9900a2055c1a983152c2a30d2031c0430005018602886fb02ae0d4c34b83152c9e02ec52e405b800601442a8870f0ea203ec07881ad211501660288157041a0d4c0074057ac821cb2029c00325aa34e43948f1b1ad101162d880f08047522cbc38be28043352c69286d11a89000619680030046014ca90800107ca19ec8df80a50041000600185530006014ca9080010046015c9c786c5237e47c41b480a524ca1b2c0f580930f5e228a011c02300a6016413d8003008a0954ac2906708564e3ca79402380a6016413d8001008a015c01186c320d20bcc0018553129e470c022805b01fe10a4916917e80b7011495491cd22fd016600180450cf6419a02bc00300a6192c13d8001008a008c8e1872f129e154c39f80572262418c02c939120d2410417683ff082e10242078529042a237469990c320b6418477880e9302a124c8b8876d1e7220440e3843f20bd0166325804501c607440f981f703da47b43658f391de23dbc81490692082046c0b480f905be103c064849320c1015e001855323861c3c02980ad00b21b14ba98369065e43d40f8832d2222015c46d40598006192c3618553129e010c39791c30056014c13d8001008a008c831904120ca105c204840f20b641842e8807701060f04ac280ff04de471c3958b8a80a7000c8e180e100a60cb41978f3f0326015c0c6802b02990156137948b14b1014e029805500b6000c8e18045004616c4538831520520bdc83486af1541014e00180d10046014c02a980900020cb493282f504de5a7c33d805b0b622a7a02ac0e101ca008c10a804520ca602400082f5205a0344196926500a9014e07080e500460854068804500b6016483282f53012014a02dc0032386008cbb180d1065a49942a993630f5d01662d88a6080ab0a0c69e4053adaa49941964051a386000a022c0030aa6011200fc0030cfa007a022c003065a0cbc02b8359068e09041a481232ea60114356867d11c25b243994045865e42ac0018359068e0cb419780572ea60d240918241006a0114028871d046101463988002808b0d641a3832f065a090402b808b2ea60d2409180350e8600ac0de8d52806f0634670402f8006156c3a88a410c1500b600187511cc1008e9db8002803f1dfc00a401b836a08ba00bc003072e46fc87f867b00270c24932941a8023000c2a9867b0ce10036117891100a6485c192400580060cb438f86f6800700ac0068005049a097c02d8003019a1c2400981b702f9000e001800504be016c1268709039e004a001c00504be016c1268003003605d41e0810310fe21e4424889b002e01fc008802f0059005e6628012800b000c00b8a8900b6001406681a102ea007c009809d135d001600b80050036008c544805b049e0cc48558013051a18440229164800b1c240018051030601dc02a81b7033200dc002911a80a3005c544805b000601440d2801f01560cb2028c01700a24acc544805b2bce18440094051802e2a2402d853908061c44198812f22ce135c27b8012802f000c00d8017005a016402d805100fe033406f817480b3006c016805d002e5d4c00186a500a201fc0668a4b02ea12f4065801e80a300dc10d40058b62007a001c0630872006c03080bd0d4e00dc92880590026000c0338129024202ac002805b1512) (ReplayFast.packedGroup 6 0x314049892f1cb603c4382404787ce3a448e78f84807b04c401e80f1031a078ca048046807b00ac02e803d015206340cb812301c5065e0c681310395002e06386130015064e01c8d02832308443c1931c831f025435886af1772062e08c8010830f08445d5418580560172081c02b0161032e0768006816b00ac8da4089818e3292004c089018a1b3417e8789028a00249648103019602d20aeccb319a205946b74001a9f60002003c00700010326064800080db01b400040c58116031207ac079239e03d40f381cc818b03bc050801501de03a40ae80a1018a5d4c04a8d3b026624940c4839e830703bc050412380020cac091405786a2015c5cc835d0d3631dc885418182860c4a0bfc0cb0c0905f6076808682f70f1c1a382a10bad0336066800080c3018457c417981e214c200dc02b00350276518835d01390156108853d016101460288054805f0144017417580a229b2096c0512df90036028800c81d70144075404f80a2013a001c12d000505be0c5800282c701441924097812e000a0b0c05124a502b6056800282bb0144bb1415b869e000a0abc2ef0005055602881d682a7014456d415180a243ca0a6c0511421052e0288a1e8293273c001414780a247320a2c0511569050e0288a90827f01444b8413d80a22a1209cc051157d04de02891ec82670144b8a412b80a2262a094c0512191049e02889c2824b01449ba412380a2338a090c0511eb5047e02891f082370144939411980a24d8a08bc05109810456028941e82270144835410d80a24a62084c05125b1040e028898080d70144035410180a2397207fc05129e503f602897ae81f30144bf840f780a24a8a07ac0512f6103ce938800281df5cec00140ed80a246fa074c0512831039e268800281cb57ac00140e380a25b12070c0511e7d037eac8800281bb53c400140d980a2563206ac0512551034687d8002819f156c00140cd8e4a000a065c7510005032638f8002818f1c3c00140c58e1a000a060c05117c902fe0288ade817b01445f840b180a2055a055c051178d029e0288bc4814b01445f140a380a208ca050c051045d027e0288a72813b0144519409b80a229c2048c05114e9023e0288bea811719ec001408180a22e0203fc051163901f60288a5880f701445bf407180a20c82036c729000501a60288b3880a7014459a404580a22df201fc05115f500e6195800080470184563401b8046010c00d800300020cac04a803900d100de01b83488037014402985cd007e4d8c04a83490036011446591bd2362012c0698ce1031a16c410a8f19201a3e3c82681690105011602885cd00a60d2400d936300e201140b581731d69011602893630a72014c022806c80e301442e680530692006c0009363065633fc6648ce902d2011200dc051003501b6001809500020cac67f8fa105063f2c7d9871f04620012022c00300a200fc04a800126c614e4195805300fa1c7c33d867d046243241288005008a3d24024c349068e5d4c14f862500da0672002c00300a219f433d8349068e5d4c8f68321053e1894036839b000900fe000832b00a602040018001065600fa021c02300a601c4021805126c60d1c001805106620254ba9855300ea32248258ea11aca3c5c12e80488087000c02880710662014c04a834726c65d4c29c8c890e1e08c403a83bd008a000c0289363012a0044021870f0a463c4a022c0030e1e14c402283ac80e3014c0288003066202541a3936300f60244038407b80a2013404a834726c65d4c29c80758006090438780430462004431288da80a701442e691bf010e0254000807f00a60cac052926500ea01ecc2a808b03f207c41d685b128020572045c05100fe00041958095237e49940529855022e1734043807503aa4d8c08a836905b6022c1d685b3020203240798d2a811701440018f3f237e49948f89753042a1c3c2a980f1032610dc12188e6810f014495b407b800601448df809524ca02940008729193619ec33e871f26c647c42e685d3075a07e410a823101e23c4a03acf57291233a2029c051000602549b191bf06b217340008331119601ec029853900ea1c7c392867b011614c407885b11f92021c6b3408b80a20cc404a91f10b5a07e4995821527263cfc3a1818d1afe1a34bf3832480eb01446818d7103f24e4a029c00300a20cc48df88cb012a014c034c5532135014e00180010e5201a40438fc68047014400180010046023c03a8095013646fc19890ab14da232c04580530e520984034405380a6426a04dc0950072420204ac05121fd02060408d4480eb000c04780752a22457433d908080eb023c03a807180a2000c0009265237e01c203ac05100ea000c2a98c9a811f000c028800106b2023c195949326c60d1c048c5530121024e2a980028123402c7508f17066e426c001867d22763874644904b19360c3c91688a8811f0d647c5803906623f2c03ed00f050209fc6b491b1209d014e0288331215629b446580528073000c00087291f8e402c140827f00d2412c8d883308047014403e80230072022c1ac8a85069200bc01dc123036a00ec02d408b80060004195808f0116351401fcfc12362232c81980d104fe420401f8ffa81170144001808f00f646fc87f802f1196343c530826f011635a2047c051000601ec000832b010246fc87f802f14c2)))) (q (q (ReplayFast.packedGroup 6 0x25465c827f196e00e464a80d1198613e400c403180c6025c29c80c70066493c92b803109de3c4c19840118196025c29c803301ba170c2e2814900be04043658ae9012e14e40198cd1002232f202fc063012e14e401986c300d63344051805e80d7018c0af916d2355009e03580e7004e012409b803f008e0d2408283308093039407c81268077018c00380c7012e14e4019814f02160d6401d807100d602cc54c8231009101ae03581268077042c04b8165029e14e4019809500763274189833701a61ac4361815c8077025c085811106b200ec1a4411182d2053c29c8095021d042e04b8169029e14e401981110236042c9ff80cb021d042e08d810b012e14e40198a19007233e413f8d092be6045208dc0970a7200cc01f80fd022b1ac46a54111812e05a40a785390066025407f810b009e0524013810f0266079c0658a19036a0412087ca99007235fa085c0970a72349406580b681ff00fc093806b1395038e03180970a7200cc0ca884b0f32025408c80e301fe0144084c09114ca2a9434b88a31355014604b853900660144684811f24061ac468b40ff80c6033404b8539006604a40f080ef233e05643078329023a09bc38586b10ddd038e04b8539006632e407180ef04de01f40c78cd1062a03f465e40ef81220d7453240e3812e14e40198cc100a200fc75c809081c3018c358954b0e92281c53140978126025a06ad54b14c1025e01986c3012a344404b8d5701aa00cc6b7864d01b31abc05e40978066025c13c93ff2be6091c3ff409780c6035401983ef01b2023c0818007081235441e080ab012e01c401f814b026e03f4058814925621ffa04bc03301aa024408180971362013c01c808d195a04d405f40d980c6344406a803304de01ec34b818f0e0e47146b7824d01fa26c206ac0d51a8e0c5401f8d2c81ab00cc04a81191a22332c19b83151a5a03f40c78d6e81a70c54040402b8056060202ac02b00a9008e0158022806700cc0ab4077805601da068c02b29bd03360158a8c818b00ac6a940c38066046a05cc02b1d5d02c601990e8814700cc1c7409d80664eba04cc0330e8502360199846810700ac5fe40618056018203fc02b151d01d60158a5c80cb00ac5cd405d80562d4a021c02b186501060158b98806f1804019c0cd000d00be6dc93cd1ea1007e34b928c803300ac18a80b0802703240368429082e473c465802f0a650046358804e801b189c0b7836d0d51001e08c80950056001c008814b026e00fc038800d002603841a3804701f201ac15f82f1066204ec06a802f027a35c4a308215018e024c1188065035d004e0088013130a004401f80471db1004e008803f007246c476c400d80e24da412f815b0efe46c407e80ef001900460098011025e010446580ed007223fa009c02b002204bc00380411196042c00d8039239e0c2407680d3009646f401b802f042a04f42ea801e80230cc40088359068e018c89d807f0032004a00fd057202a3c840418f9480270cc40088359068e018c89d975300fe001c04e80750d010046008802b00fe001c04680ed002600cc08f8331049a007c9018063151a5e0c1e4805d21aa02645478a6515060c5402189ab0b223bb47f285cd05da1ad490881d50281010e54184d5153e12f40214099800e0144358901680bb00ac077805d0132035c084978702c502660158007151a007c09c91fd1fca31ec0288a52811b0cc4ba996b700ea0d1a03fd36b0306001c09981e7018a063403f80d3044a03b408786cd042a5adc09e85b1114d01fe09981e701de028a00fc00700fa080c0484007800e04bc00f803f023200cc03f8a02803f001c09780952ea60cc41a38119003e03bc0508a0300eb0134029401f800e04bc1988347008e046404a8075003e44ec0688093025627c2019c0ed006501fe03f80ed02fa0584198811900e901fe06295110661006600c80d080eb033c4f88079245a4b5a023cc89024d005e097836302e23282003c0070232016400b8347053a0a7c02380ff00f23954ba980c701260344118873d0c4a0e4c04c88da808f02540208047002e0d1c02c809519123c2a023c007002e0d1c14e8119012a016435786b101b22ee41ae80470082051c05c401786b2005c01f80950081016604a818a80a7024c03a40418326615200bc04701da0232003c0ef005601c403180070162005c096853d005604b409080b100ba024c75280391f9a014c26b80f11fae13f42d882af1082010403f405381261c1402786c30d62428a00bc02b0162005c02c80a4802f00ac058801700a6016629e809320a5005e1288fb700723a02003c02b00ba018c00386fd002e1a5c02c831106a212a4b27889b0153063c102405980c6001c00b8071062a00ac34b86fd00ba0054592896106ba593c05d89ab01863a0455d86ab16ca0254477979e802b00ac34b86fd00ba0844b45835300ae00545584057842214f434b870906ba26fc1bb81910b6616d44038809100a130c43c88430f4a1fcc859850309fa05dcadb83c5077e1ba437684dd0d6e18b488982390221005e37e8153002e2c9c09f8b6306ba14f4a4580a916d5005e015805d0d360d44b2781872d15001e015805d00e2018c0a18077042201645cc811516a20a4c02b8c3301da001c00b4059805601dc108805d00b25b6c0578ab71d0205f40da83488153) (q (ReplayFast.packedGroup 5 0x2400786fd0b460394346800b0b0a000c1a88007002e032406780f7000210bc0688149001a2daa000c00f0b4608940008007002e170c06480cf07f614a42919781062a0074038817506250076ba981751a7605ec08b4003819e000a00bc0cf006e05fc20780888017033c0d680f10015003e0318009001e005608180430d2e019405a89aa801f018c003806d003e0614004800f18a6030434b80bb062a2c2c051811902aa303c07f80172fba0ddc1e0862b100d003e031801f0012001429e800f011e005405180bf055a0a2c00e80b100d10056031808f0a7a001c03680ab07824a4425e886b00364f1c81f840f083641fc0b685ad0a5e45b474b400f80c600240c2801f042214f4003806d001e04d418a801517662b3c0c780af01b62ca40468b8e802b0844384835d137e06442d685b1097a03c40058131003a2bb2007c009003e0614003853d042224bc01480af01920c54007801500ae00f4086402980c603c4108800700da2ecc384835d062a26fc0c885ad097a002c00e8c14803f002400cc063030a2a7c0668091154a01fc34b80ef003100260028009003e0086031809f0252522a004c0050012004400fc7070d621a5c00f8db91136227443c88870ca6347200fc283050a27b2008c06300f60c54358942d26822ed2004c6b1000a001c036826f0022080c0a7816702d60d6404a8347010a00248094011800a09bc003806d0d62080c1ac809502320d1c76a8edb02e603f4004810e800b02540108005012e14e401980290022024407783151a4900460318097002214e4014811900a204a4358803100fa4a942e8801e8063001c064870701c216b42d881788057040c03f954b00e900a600380c90042001408c80110b9a025c29c853d00aa043c07480a12ea60d240c4817b046206d401a8d3b0055008600281190022173404b853900664ffc076808700420154087402180c600442e680970a7200cc9ff8359030a0334028809100fe2a9434b801980e631ec0758a8301ae294a002c03f024e0d24003804701f202641988029015a0012008c1190032025c29c80330022009c003802100e200fc0a6808d1532031401c80048043006404b8539006600440138095013a02840184019812e14e40198011004e00640be814502a2053407480a1023200840aa91d90d620572010c011003205340a880970a7200cc0a2817d0041006604b8539006600440138007018e046454c80390462006401f80048033025c29c8033002200640134031953200e45244027953e035404d401181c6009c00880198232025c29c8a9900720254524401181c6009c01d80110062018c04b80c7197a) (ReplayFast.packedGroup 4 0x10a400d808b001612f405582970872036404580810e1200343a488d122c62efc05e400b8002001c20b800f001a002c953886f10d21d9c859953d015100560008007082e022c00685cd00324a94007c5ad0b6203c406f400d80c6003402c8011176500360318059001a0084552400d8002018c00384170852024c02c80c70b9a006c006808f040612f41ac80a7069202741ce400d801614f402c87090b9a06141ae954b042226fc2d880288017018c081800b008201641ae948b0085002e02c802b0002040c2e68185001602bc030805d000e50142148083097a006a005c5cd001a002c2d892a4801b040caa580228017000403c813101ea065a004c06f00030164031800900160004084400b80c60052000c063001e001c0048001011e0204384800b0156052406e80690b5a094452680bc8017018c04780030016005c2d691f70179000e031808f0b4603ec05f84d9026a13dc05e400180c6002437e800f0002016c2c280030b5a037418a8e6706762b3c5888aed0e120d741e08655162d000e03185850dfa00140a485a1009e044c00194390d2e2eca002c00500c61cdc9f38066800b018c37e83150b0a0cec5888aed23ee2c5a000c00f000e033c00285a3002e17140008049001a2a6405b8039050a25f2006c5a3258245b40e4400180c6))) (q (q (ReplayFast.packedGroup 3 0x552c5d58025062a1a5c592802f280a2e2a00ac11900260cc2008c063001600140068011030a552c5d580bb159500460058026801b00040318005019e001c2148015001a16042d0954b0046019c0088021002e296a008d54b002202ec031954b00ce008c5628017862a00ba00ac001019e005c0034005800200540678007000a005e21485a301e643bc9168d20800b00040318061002a033c0038429082e00342d080fb002e00140844017819e16b40448602802b018c0058c53175a1a5c7f189aa801f0004bdb802d009651ac2d180b8801b0004061810701e5002e0008007082e003400792a50002001c20b8015001e) (ReplayFast.packedGroup 2 0x48b407380f3002a02ac0018090802b018c00880c70002002c049800d000a003c198922d0c0616b40738125049a281443b90b32b29004600384170001003600384290001002e03180050016000402280a500b2001c060826f13da093400a40098206001602c8063001200040058011001a01dc0c28005000e)) (q (ReplayFast.packedGroup 1 0x400381190025000e1ac800304060022001c003000a018c03d40098006001402c8063011d000e063801100020034049805900160024002800f0662) (ReplayFast.packedGroup 0 0xc000800502320254ba980528003001402680008007000c1a340058662)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40591 : (runProg 6 (evenMask 217) (s40591,get4 s40591 0) p40591).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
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
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h52 h56 h63 h64 h76 h84 h90 h91 h93 h94 h100 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s40591 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3611,Z7614,(R u1 Z3 1)⟩,⟨Z764,Z4652,Z764,Z764⟩,⟨(R u100 Z1797 100),Z5715,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2501,(R Z6996 u28 28),Z2501,Z2501⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3783,(R Z7789 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z973 20),(R Z4853 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1972,Z6717,Z1972,Z1972⟩,⟨Z2735,(R Z7126 u52 52),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z362 71),(R Z4019 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),Z5030,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2161,Z6802,Z2161,Z2161⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7261,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z621,(R Z4346 u91 91),Z621,Z621⟩,⟨Z1640,(R Z5438 u91 91),Z1640,Z1640⟩,⟨Z2348,Z6890,Z2348,Z2348⟩,⟨Z3380,Z7457,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3645,Z7674,(R u65 Z24 65)⟩,⟨Z794,Z4702,Z794,Z794⟩,⟨(R u100 Z1859 100),Z5761,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2547 121),Z7033,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z289,Z3830,(R Z7849 u52 52),Z289⟩,⟨(R u93 Z1060 93),(R (R Z4885 u76 76) u117 117),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2007 71),Z6737,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2792 62),Z7163,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4062 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5212 u91 91),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u107 Z2225 107),Z6828,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3107,(R Z7290 u52 52),Z3107,Z3107⟩⟩,⟨⟨Z661,Z4446,Z661,Z661⟩,⟨(R u1 Z1669 1),(R Z5481 u91 91),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u126 Z2388 126),Z6908,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3428,Z7496,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,(R Z7716 u52 52),(R u1 Z41 1)⟩,⟨(R u65 Z843 65),(R (R Z4747 u76 76) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1894,Z5818,Z1894,Z1894⟩,⟨(R Z2607 u122 122),Z7055,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u7 Z312 7),Z3874,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1106,(R Z4933 u117 117),Z1106,Z1106⟩,⟨(R u56 Z2046 56),Z6755,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u63 Z2843 63),Z7204,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z473,(R Z4107 u117 117),Z473,Z473⟩,⟨(R u90 Z1433 90),Z5260,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2261,(R Z6847 u28 28),Z2261,Z2261⟩,⟨(R u126 Z3207 126),(R Z7390 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z691,(R Z4539 u117 117),Z691,Z691⟩,⟨Z1729,Z5600,Z1729,Z1729⟩,⟨Z2431,Z6935,Z2431,Z2431⟩,⟨Z3469,Z7534,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3753,(R Z7736 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z909,(R (R Z4806 u76 76) u91 91),Z909,Z909⟩,⟨Z1937,Z5855,Z1937,Z1937⟩,⟨Z2646,Z7081,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z330 71),Z3947,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),(R Z4987 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2102 57),Z6782,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2936 57),(R Z7238 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z547,Z4228,Z547,Z547⟩,⟨(R u63 Z1572 63),Z5290,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2310,Z6871,Z2310,Z2310⟩,⟨Z3325,Z7428,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z722 7),Z4584,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1753 100),Z5630,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2479 u64 64),(R Z6969 u52 52),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3521,Z7583,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3616,Z7622,(R u1 Z7 1)⟩,⟨Z771,(R Z4659 u117 117),Z771,Z771⟩,⟨(R u100 Z1847 100),(R Z5728 u117 117),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2505,(R Z7007 u52 52),Z2505,Z2505⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3789,(R Z7817 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z4860 u76 76),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z1976,Z6723,Z1976,Z1976⟩,⟨(R Z2744 u61 61),Z7137,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4026 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u20 Z1187 20),Z5036,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2183 u122 122),Z6809,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7273,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4355 u91 91) u117 117),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1650,(R Z5456 u91 91),Z1650,Z1650⟩,⟨(R u62 Z2358 62),Z6894,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3386,(R Z7472 u52 52),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3661,(R Z7688 u28 28),(R u65 Z28 65)⟩,⟨Z804,(R Z4714 u117 117),Z804,Z804⟩,⟨(R u100 Z1863 100),Z5766,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2579,Z7040,Z2579,Z2579⟩⟩,⟨⟨Z293,Z3839,Z293,Z293⟩,⟨Z1078,(R Z4892 u76 76),Z1078,Z1078⟩,⟨(R u71 Z2016 71),Z6742,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7172 u52 52),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4079,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1251 57),(R Z5217 u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u107 Z2233 107),Z6833,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3117,(R Z7297 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z673,Z4451,Z673,Z673⟩,⟨(R u65 Z1692 65),(R Z5486 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2394 126),Z6913,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3441,(R Z7510 u52 52),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,Z7722,(R u65 Z62 65)⟩,⟨(R u65 Z856 65),(R Z4773 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1908,(R Z5824 u117 117),Z1908,Z1908⟩,⟨(R Z2612 u122 122),Z7064,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u7 Z317 7),Z3878,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1114,(R Z4958 u91 91),Z1114,Z1114⟩,⟨Z2058,Z6759,Z2058,Z2058⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7216,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u90 Z485 90),Z4116,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z5264 u117 117),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R u107 Z2269 107),(R Z6854 u52 52),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7400,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z701 u94 94),Z4548,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1735 u36 36),(R Z5604 u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u107 Z2440 107),Z6942,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3475,Z7558,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3758,(R Z7740 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z919 20),(R (R Z4811 u76 76) u91 91),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1951,Z6057,Z1951,Z1951⟩,⟨Z2658,Z7102,Z2658,Z2658⟩⟩,⟨⟨Z334,(R Z3975 u76 76),Z334,Z334⟩,⟨(R u7 Z1145 7),Z5005,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),Z6788,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2945 57),Z7243,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z553,(R Z4240 u117 117),Z553,Z553⟩,⟨(R (R Z1604 u91 91) u127 127),Z5296,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2320 u61 61),(R Z6876 u52 52),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3337,Z7439,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z736 71),Z4627,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1757,Z5636,Z1757,Z1757⟩,⟨Z2485,Z6974,Z2485,Z2485⟩,⟨Z3530,(R Z7588 u28 28),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R Z7628 u52 52),(R u1 Z15 1)⟩,⟨Z777,Z4675,Z777,Z777⟩,⟨(R u100 Z1851 100),(R Z5734 u117 117),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u57 Z2512 57),(R Z7020 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z268,Z3806,Z7829,Z268⟩,⟨Z1030,(R (R Z4864 u76 76) u117 117),Z1030,Z1030⟩,⟨(R u7 Z1986 7),(R Z6729 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2777 62),(R Z7143 u52 52),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4034 u76 76) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u56 Z1197 56),Z5042,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2188 u122 122),Z6814,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7278,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4364 u91 91),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1654 u94 94),(R (R Z5460 u91 91) u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u62 Z2365 62),Z6898,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3413,(R Z7481 u52 52),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,(R Z7696 u28 28),(R u65 Z32 65)⟩,⟨Z808,(R (R Z4736 u76 76) u91 91),Z808,Z808⟩,⟨(R u100 Z1867 100),Z5772,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2585,Z7044,Z2585,Z2585⟩⟩,⟨⟨Z297,Z3860,Z297,Z297⟩,⟨Z1088,(R Z4922 u91 91),Z1088,Z1088⟩,⟨(R u71 Z2022 71),(R Z6746 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7192 u28 28),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z444,Z4091,Z444,Z444⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z5237,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R u107 Z2238 107),Z6838,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3121 u122 122),(R Z7322 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z677,Z4462,Z677,Z677⟩,⟨(R u65 Z1700 65),(R Z5492 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2404 63),Z6925,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3447,Z7516,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3732,Z7727,(R u65 Z66 65)⟩,⟨(R u20 Z877 20),(R Z4778 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1922 u117 117),(R Z5833 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2634 u52 52),Z7073,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z321 71),Z3882,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1123 u94 94),(R (R Z4962 u91 91) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2071,Z6763,Z2071,Z2071⟩,⟨(R u56 Z2888 56),Z7220,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z496,Z4203,Z496,Z496⟩,⟨(R u62 Z1515 62),Z5271,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u107 Z2274 107),Z6859,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3302 126),Z7412,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z705,Z4570,Z705,Z705⟩,⟨(R u100 Z1741 100),Z5611,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2459,Z6953,Z2459,Z2459⟩,⟨Z3505,(R Z7564 u52 52),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3762,(R Z7750 u28 28),(R u20 Z155 20)⟩,⟨Z943,(R Z4831 u76 76),Z943,Z943⟩,⟨Z1956,Z6305,Z1956,Z1956⟩,⟨Z2663,Z7106,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z3991 u76 76) u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),Z5010,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),Z6793,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2955 121),(R Z7248 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z561,(R Z4318 u91 91),Z561,Z561⟩,⟨Z1614,(R Z5303 u117 117),Z1614,Z1614⟩,⟨Z2334,(R Z6881 u52 52),Z2334,Z2334⟩,⟨Z3353,(R Z7445 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z745 71),(R Z4634 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1787 u36 36) u43 43),(R Z5643 u117 117),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2490,(R Z6980 u52 52),Z2490,Z2490⟩,⟨Z3572,(R Z7592 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,Z7634,(R u65 Z20 65)⟩,⟨Z783,Z4686,Z783,Z783⟩,⟨(R u100 Z1855 100),Z5741,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u57 Z2525 57),(R Z7025 u52 52),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z285,Z3826,(R Z7842 u52 52),Z285⟩,⟨(R Z1049 u29 29),(R (R Z4879 u76 76) u117 117),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1993 7),Z6733,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7150 u52 52),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4042 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u56 Z1202 56),Z5049,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u107 Z2220 107),Z6818,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7284,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z653,Z4438,Z653,Z653⟩,⟨Z1659,(R Z5467 u91 91),Z1659,Z1659⟩,⟨(R u126 Z2380 126),Z6903,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3422,Z7490,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3690,Z7705,(R u1 Z37 1)⟩,⟨(R u1 Z814 1),(R Z4743 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,(R Z5779 u117 117),Z1871,Z1871⟩,⟨Z2598,Z7049,Z2598,Z2598⟩⟩,⟨⟨(R u7 Z306 7),Z3864,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1101,Z4929,Z1101,Z1101⟩,⟨Z2032,Z6751,Z2032,Z2032⟩,⟨(R u63 Z2836 63),Z7199,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z462,Z4099,Z462,Z462⟩,⟨(R Z1362 u28 28),Z5242,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2242,(R Z6843 u28 28),Z2242,Z2242⟩,⟨(R u62 Z3193 62),(R Z7353 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z682,Z4527,Z682,Z682⟩,⟨Z1706,(R (R Z5499 u91 91) u117 117),Z1706,Z1706⟩,⟨(R u63 Z2417 63),(R Z6930 u52 52),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3454,(R Z7522 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,(R Z7732 u52 52),(R u65 Z70 65)⟩,⟨Z897,(R (R Z4800 u76 76) u91 91),Z897,Z897⟩,⟨Z1928,(R Z5843 u117 117),Z1928,Z1928⟩,⟨Z2642,Z7077,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z326 71),Z3886,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1128 u94 94),Z4983,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2089 57),Z6768,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z7225 u52 52),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z518 u43 43),Z4215,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1553,Z5285,Z1553,Z1553⟩,⟨(R u100 Z2282 100),Z6866,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3317,Z7419,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z714 7),(R Z4576 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1749 100),Z5625,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2472,Z6962,Z2472,Z2472⟩,⟨Z3512,Z7572,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3776,Z7772,(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4836 u76 76),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1965,Z6713,Z1965,Z1965⟩,⟨(R u100 Z2695 100),(R Z7116 u52 52),(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4007 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),Z5016,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,Z6797,Z2151,Z2151⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7253 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4338 u91 91),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5433 u91 91),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2344 u125 125),Z6886,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3373,(R Z7450 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z751 71),Z4643,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1791 u43 43),Z5710,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2497,(R Z6990 u52 52),Z2497,Z2497⟩,⟨Z3601,(R Z7596 u28 28),Z3601,Z3601⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,Z7615,(R u1 Z4 1)⟩,⟨Z765,Z4654,Z765,Z765⟩,⟨(R u107 (R u100 Z1799 100) 107),Z5725,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨Z2502,(R (R Z6999 u28 28) u52 52),Z2502,Z2502⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3784,Z7791,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z976 20),(R Z4854 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1973,Z6718,Z1973,Z1973⟩,⟨(R Z2740 u61 61),Z7127,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4021 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),Z5031,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2162,(R Z6804 u52 52),Z2162,Z2162⟩,⟨(R u57 Z3020 57),(R Z7263 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4350 u91 91),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1641,(R (R Z5439 u91 91) u117 117),Z1641,Z1641⟩,⟨(R u62 Z2351 62),(R Z6891 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3382,Z7458,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3647,Z7677,(R u65 Z25 65)⟩,⟨Z798,Z4703,Z798,Z798⟩,⟨(R u100 Z1860 100),Z5762,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u121 Z2548 121),(R Z7036 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z290,Z3831,(R Z7851 u52 52),Z290⟩,⟨(R Z1072 u117 117),(R Z4887 u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2010 71),(R Z6738 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2815 126),(R Z7165 u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4063 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5214 u91 91),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 Z2226 107),(R Z6829 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3114,(R Z7292 u52 52),Z3114,Z3114⟩⟩,⟨⟨Z663,Z4447,Z663,Z663⟩,⟨(R u1 Z1672 1),(R Z5482 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2390 126),Z6909,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3430,Z7497,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,Z7717,(R u1 Z42 1)⟩,⟨(R u65 Z847 65),(R Z4749 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1898,(R Z5819 u117 117),Z1898,Z1898⟩,⟨(R Z2608 u122 122),Z7056,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u7 Z314 7),Z3875,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1108,Z4935,Z1108,Z1108⟩,⟨(R u56 Z2050 56),Z6756,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7206,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4108 u117 117),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z5261,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R (R Z2264 u36 36) u43 43),Z6849,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7393 u52 52),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z693,(R Z4540 u117 117),Z693,Z693⟩,⟨Z1731,Z5601,Z1731,Z1731⟩,⟨(R u107 Z2432 107),(R Z6936 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3470,Z7535,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3754,(R Z7737 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u90 Z910 90),(R (R Z4807 u76 76) u91 91),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1939,(R Z5858 u117 117),Z1939,Z1939⟩,⟨Z2647,Z7086,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z331 71),Z3955,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),Z4989,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6783 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z2939 57),Z7239,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z548,Z4231,Z548,Z548⟩,⟨(R Z1574 u29 29),Z5292,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2316 u61 61),Z6873,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3326,(R Z7434 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z723 7),Z4622,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1754 100),Z5632,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2480 u64 64),Z6970,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3524,Z7584,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3617,Z7623,(R u1 Z12 1)⟩,⟨Z772,Z4665,Z772,Z772⟩,⟨(R u100 Z1848 100),Z5730,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2506,Z7010,Z2506,Z2506⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3801,(R Z7821 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z4861 u76 76),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1977,Z6725,Z1977,Z1977⟩,⟨(R Z2745 u61 61),Z7138,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4030 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5037,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R Z2185 u122 122),Z6811,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3033 57),Z7274,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z632,(R (R Z4356 u91 91) u117 117),Z632,Z632⟩,⟨Z1651,(R Z5457 u91 91),Z1651,Z1651⟩,⟨(R u62 Z2360 62),Z6895,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3388,(R Z7477 u52 52),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3663,(R Z7693 u28 28),(R u65 Z29 65)⟩,⟨(R Z805 u76 76),(R Z4715 u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u100 Z1864 100),Z5768,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2581 u52 52),Z7041,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z294,Z3854,Z294,Z294⟩,⟨Z1079,(R (R Z4894 u76 76) u117 117),Z1079,Z1079⟩,⟨(R u71 Z2018 71),Z6743,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2825,Z7188,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z431 65),Z4082,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1328 90),(R (R Z5218 u91 91) u117 117),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u107 Z2234 107),Z6834,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3118 u122 122),Z7298,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z674,(R Z4454 u117 117),Z674,Z674⟩,⟨(R u65 Z1694 65),(R Z5488 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2396,Z6919,Z2396,Z2396⟩,⟨Z3443,(R Z7512 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3725,Z7723,(R u65 Z63 65)⟩,⟨(R Z859 u89 89),(R Z4774 u76 76),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1919,Z5826,Z1919,Z1919⟩,⟨Z2613,Z7069,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z318 71),Z3879,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1115,(R Z4959 u91 91),Z1115,Z1115⟩,⟨(R u100 Z2061 100),Z6760,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7217 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4194 u91 91),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5266,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u107 (R u100 Z2270 100) 107),Z6855,(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7406,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),Z4558,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1736 u36 36),Z5606,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2451 u127 127),(R Z6944 u52 52),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3495,(R Z7559 u52 52),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3759,(R Z7742 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z922 20),(R Z4827 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1952,(R Z6061 u28 28),Z1952,Z1952⟩,⟨Z2660,Z7103,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z335 7),(R Z3982 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),Z5006,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6789,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z2946 57),Z7244,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z555,Z4245,Z555,Z555⟩,⟨Z1606,Z5298,Z1606,Z1606⟩,⟨Z2325,Z6878,Z2325,Z2325⟩,⟨Z3341,Z7440,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z739 71),Z4630,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1758,Z5638,Z1758,Z1758⟩,⟨Z2487,Z6976,Z2487,Z2487⟩,⟨Z3531,(R Z7589 u28 28),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3632,Z7629,(R u1 Z16 1)⟩,⟨Z778,(R Z4677 u117 117),Z778,Z778⟩,⟨(R u100 Z1852 100),Z5736,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u57 Z2515 57),Z7022,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z269,Z3808,(R Z7830 u52 52),Z269⟩,⟨(R Z1044 u29 29),(R Z4866 u76 76),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1987 7),Z6730,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2780 62),Z7146,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z386,(R (R Z4035 u76 76) u117 117),Z386,Z386⟩,⟨(R u20 Z1199 20),(R Z5043 u117 117),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u107 Z2216 107),Z6815,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3071,Z7279,Z3071,Z3071⟩⟩,⟨⟨(R u93 Z644 93),Z4427,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1655 u94 94),(R Z5462 u91 91),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u62 Z2367 62),(R Z6899 u52 52),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3415,(R Z7484 u52 52),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3675,Z7700,(R u65 Z33 65)⟩,⟨(R Z809 u76 76),(R Z4738 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u100 Z1868 100),Z5774,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2586 u52 52),Z7046,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨Z298,Z3861,Z298,Z298⟩,⟨Z1098,Z4924,Z1098,Z1098⟩,⟨(R u71 Z2023 71),Z6747,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u56 Z2831 56),Z7193,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z447,Z4095,Z447,Z447⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5239,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u107 Z2239 107),(R Z6839 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3123 u122 122),Z7335,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z678,Z4463,Z678,Z678⟩,⟨(R u65 Z1701 65),(R Z5494 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2409 63),Z6926,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3449,Z7517,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R Z7728 u52 52),(R u65 Z67 65)⟩,⟨(R u20 Z880 20),(R Z4779 u76 76),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R Z1923 u117 117),Z5838,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2635 u52 52),Z7074,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z322 71),Z3883,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1124 u94 94),(R Z4964 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2074 100),Z6764,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z7222,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨Z499,Z4209,Z499,Z499⟩,⟨(R u62 Z1516 62),Z5272,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u107 (R u100 Z2276 100) 107),Z6863,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,⟨(R u126 Z3303 126),(R Z7413 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4571,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1743,Z5612,Z1743,Z1743⟩,⟨Z2461,(R Z6957 u52 52),Z2461,Z2461⟩,⟨Z3508,(R Z7566 u52 52),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3763,(R (R Z7752 u28 28) u52 52),(R u20 Z158 20)⟩,⟨Z956,(R Z4832 u76 76),Z956,Z956⟩,⟨Z1957,(R Z6409 u28 28),Z1957,Z1957⟩,⟨Z2664,Z7107,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z339 7),(R Z3998 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),Z5013,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),Z6794,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2956 121),(R Z7249 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z564,(R Z4326 u91 91),Z564,Z564⟩,⟨(R (R Z1628 u28 28) u64 64),Z5305,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2336,(R Z6883 u52 52),Z2336,Z2336⟩,⟨Z3355,(R Z7446 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z746 71),(R Z4635 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1788 u36 36),Z5645,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2491,Z6983,Z2491,Z2491⟩,⟨Z3575,(R Z7593 u28 28),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,Z7639,(R u65 Z21 65)⟩,⟨Z784,Z4687,Z784,Z784⟩,⟨(R u100 Z1856 100),(R Z5743 u117 117),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u121 Z2535 121),Z7026,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z286,Z3827,(R Z7844 u52 52),Z286⟩,⟨Z1050,(R Z4881 u76 76),Z1050,Z1050⟩,⟨(R u7 Z1995 7),Z6734,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7156 u52 52),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4043 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1210,(R Z5052 u117 117),Z1210,Z1210⟩,⟨(R u107 Z2221 107),Z6823,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7285 u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z654,Z4439,Z654,Z654⟩,⟨(R u1 Z1663 1),(R Z5468 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2382 126),Z6904,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3424,(R Z7491 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,Z7711,(R u1 Z38 1)⟩,⟨(R u1 Z817 1),(R Z4744 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,Z5781,Z1879,Z1879⟩,⟨Z2599,Z7050,Z2599,Z2599⟩⟩,⟨⟨(R u7 Z308 7),Z3866,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1102,Z4930,Z1102,Z1102⟩,⟨(R u56 Z2033 56),Z6752,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u63 Z2839 63),(R Z7200 u52 52),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R Z464 u26 26),Z4102,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R Z1363 u28 28),(R Z5243 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2254,(R Z6844 u28 28),Z2254,Z2254⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7371,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z683,Z4532,Z683,Z683⟩,⟨Z1712,(R Z5501 u91 91),Z1712,Z1712⟩,⟨(R Z2423 u43 43),Z6931,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3455,(R (R Z7529 u28 28) u52 52),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R Z7733 u28 28),(R u65 Z71 65)⟩,⟨(R u90 Z899 90),(R (R Z4802 u76 76) u91 91),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1930,Z5845,Z1930,Z1930⟩,⟨Z2643,Z7078,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z327 71),(R Z3895 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1129,Z4984,Z1129,Z1129⟩,⟨(R u57 Z2091 57),Z6773,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z7226,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),Z4221,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1559,Z5286,Z1559,Z1559⟩,⟨(R u100 Z2285 100),Z6868,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3319,Z7420,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z716 7),Z4581,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1750 100),Z5626,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2475 u64 64),Z6963,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3515,(R Z7578 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z194,Z3778,Z7778,Z194⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4849 u76 76),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1966,Z6714,Z1966,Z1966⟩,⟨(R u100 Z2700 100),Z7122,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4010 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),(R Z5017 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2157,Z6799,Z2157,Z2157⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7254 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z599,(R Z4339 u91 91),Z599,Z599⟩,⟨Z1637,(R Z5435 u91 91),Z1637,Z1637⟩,⟨(R Z2345 u125 125),Z6887,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3375,(R (R Z7451 u28 28) u52 52),Z3375,Z3375⟩⟩,⟨⟨Z758,Z4644,Z758,Z758⟩,⟨(R u107 (R u100 Z1793 100) 107),Z5711,(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨Z2498,(R Z6992 u28 28),Z2498,Z2498⟩,⟨Z3602,Z7600,Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,Z7617,(R u1 Z5 1)⟩,⟨Z768,Z4655,Z768,Z768⟩,⟨(R u100 Z1845 100),Z5726,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2503,Z7003,Z2503,Z2503⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3786,(R Z7792 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z982 20),(R (R Z4855 u76 76) u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1974,Z6719,Z1974,Z1974⟩,⟨(R Z2741 u61 61),(R Z7128 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4022 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,(R Z5032 u117 117),Z1182,Z1182⟩,⟨Z2175,Z6807,Z2175,Z2175⟩,⟨(R u57 Z3022 57),Z7266,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4351 u91 91),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1642,(R Z5441 u91 91),Z1642,Z1642⟩,⟨(R u62 Z2354 62),Z6892,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3384,(R Z7459 u52 52),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3649,(R Z7680 u52 52),(R u65 Z26 65)⟩,⟨Z799,Z4704,Z799,Z799⟩,⟨(R u100 Z1861 100),Z5763,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R Z2556 u117 117),Z7038,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z291,Z3832,(R Z7852 u52 52),Z291⟩,⟨Z1076,(R Z4889 u76 76),Z1076,Z1076⟩,⟨(R u71 Z2012 71),Z6739,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2816 126),(R Z7168 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4070,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5215 u91 91),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u107 Z2228 107),Z6830,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3115,Z7294,Z3115,Z3115⟩⟩,⟨⟨Z664,Z4448,Z664,Z664⟩,⟨(R u1 Z1674 1),(R Z5483 u91 91),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2391 126),Z6911,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3434,(R Z7499 u52 52),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,Z7719,(R u1 Z44 1)⟩,⟨(R u65 Z849 65),(R (R Z4769 u76 76) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,Z5821,Z1899,Z1899⟩,⟨(R Z2610 u122 122),Z7059,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u7 Z315 7),Z3876,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1109,(R Z4955 u91 91),Z1109,Z1109⟩,⟨(R Z2052 u36 36),Z6757,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7210,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u90 Z483 90),Z4114,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u93 Z1487 93),Z5262,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2267 u36 36) u43 43),Z6851,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨(R u63 Z3230 63),(R Z7395 u52 52),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z696,Z4546,Z696,Z696⟩,⟨Z1732,Z5602,Z1732,Z1732⟩,⟨(R u107 Z2434 107),Z6937,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3471,(R Z7537 u52 52),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3756,(R Z7738 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z913 u84 84),(R (R Z4808 u76 76) u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1948,(R Z5864 u117 117),Z1948,Z1948⟩,⟨Z2648,(R Z7097 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u71 Z332 71),Z3967,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),Z5002,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),Z6784,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2940 57),Z7240,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z550,Z4235,Z550,Z550⟩,⟨(R u93 Z1581 93),Z5293,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2318 u61 61),Z6874,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3328,Z7436,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z725 7),Z4623,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1755,Z5633,Z1755,Z1755⟩,⟨Z2482,(R Z6972 u28 28),Z2482,Z2482⟩,⟨Z3527,(R Z7586 u52 52),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3618,Z7624,(R u1 Z13 1)⟩,⟨Z774,Z4666,Z774,Z774⟩,⟨(R u100 Z1849 100),Z5732,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2507,Z7016,Z2507,Z2507⟩⟩,⟨⟨Z247,Z3803,(R Z7825 u52 52),Z247⟩,⟨Z1023,(R Z4862 u76 76),Z1023,Z1023⟩,⟨(R u7 Z1981 7),Z6726,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2772,Z7140,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z368 71),(R Z4031 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u20 Z1193 20),(R Z5038 u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2186 u122 122),Z6812,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z3046 121),Z7275,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4362 u91 91),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1652,(R Z5458 u91 91),Z1652,Z1652⟩,⟨(R u62 Z2362 62),Z6896,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3390,Z7479,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3670,(R Z7694 u28 28),(R u65 Z30 65)⟩,⟨(R Z806 u76 76),(R Z4716 u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1865 100),Z5769,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R Z2582 u52 52),Z7042,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨Z295,Z3858,Z295,Z295⟩,⟨Z1082,(R Z4896 u76 76),Z1082,Z1082⟩,⟨(R u71 Z2019 71),Z6744,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u56 Z2826 56),Z7189,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R Z436 u89 89),Z4083,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R Z5220 u91 91),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R u107 Z2236 107),Z6835,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3119 u122 122),Z7303,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z675,(R Z4455 u117 117),Z675,Z675⟩,⟨(R u65 Z1695 65),(R Z5489 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2401,Z6920,Z2401,Z2401⟩,⟨Z3445,Z7513,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3727,Z7724,(R u65 Z64 65)⟩,⟨Z864,(R Z4776 u76 76),Z864,Z864⟩,⟨(R Z1920 u117 117),(R Z5828 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2632,Z7071,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z319 71),Z3880,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1118,(R Z4960 u91 91),Z1118,Z1118⟩,⟨(R u100 Z2067 100),Z6761,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7218,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4195 u91 91),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5269,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u107 Z2271 107),Z6857,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7407,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),Z4564,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1739 100),Z5609,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2454,Z6946,Z2454,Z2454⟩,⟨Z3501,(R Z7562 u52 52),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3760,(R Z7743 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z924 20),(R Z4828 u76 76),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1953,Z6081,Z1953,Z1953⟩,⟨Z2661,Z7104,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z336 7),(R Z3983 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),Z5007,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6790,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z2947 57),(R Z7246 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z557,Z4247,Z557,Z557⟩,⟨Z1608,(R Z5299 u117 117),Z1608,Z1608⟩,⟨Z2330,(R Z6879 u52 52),Z2330,Z2330⟩,⟨Z3351,(R Z7442 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z740 71),Z4631,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1763,(R Z5639 u117 117),Z1763,Z1763⟩,⟨Z2488,Z6978,Z2488,Z2488⟩,⟨Z3533,(R Z7590 u28 28),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R Z7630 u52 52),(R u1 Z18 1)⟩,⟨Z779,(R Z4679 u117 117),Z779,Z779⟩,⟨(R u100 Z1853 100),Z5738,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u57 Z2516 57),Z7023,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z270,Z3809,(R Z7832 u52 52),Z270⟩,⟨Z1046,(R Z4876 u76 76),Z1046,Z1046⟩,⟨(R u7 Z1990 7),Z6731,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2781 62),Z7147,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z387,(R (R Z4036 u76 76) u117 117),Z387,Z387⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5045,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u107 Z2217 107),(R Z6816 u52 52),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7282,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z647,Z4430,Z647,Z647⟩,⟨(R Z1656 u94 94),(R Z5465 u91 91),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u62 Z2368 62),Z6900,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3417,(R Z7486 u52 52),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,Z7701,(R u65 Z34 65)⟩,⟨(R Z810 u76 76),(R Z4740 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u100 Z1869 100),(R Z5775 u117 117),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2587,Z7047,Z2587,Z2587⟩⟩,⟨⟨(R u7 Z302 7),Z3862,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1099,Z4926,Z1099,Z1099⟩,⟨Z2024,Z6749,Z2024,Z2024⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7197,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨Z453,Z4097,Z453,Z453⟩,⟨Z1352,Z5240,Z1352,Z1352⟩,⟨(R u107 Z2240 107),(R Z6840 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u62 Z3191 62),Z7337,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z679,Z4514,Z679,Z679⟩,⟨(R u65 Z1703 65),(R (R Z5495 u91 91) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2411 63),Z6928,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3451,Z7518,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,Z7729,(R u65 Z68 65)⟩,⟨(R Z889 u26 26),(R (R Z4780 u76 76) u117 117),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1924,(R Z5839 u117 117),Z1924,Z1924⟩,⟨(R Z2637 u52 52),Z7075,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z324 71),Z3884,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1126 u94 94),Z4980,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2080 u120 120),Z6766,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z7223,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨Z514,Z4211,Z514,Z514⟩,⟨(R u62 Z1520 62),(R Z5273 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u100 Z2279 100),Z6864,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 Z3306 126),Z7416,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4573 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1744,(R Z5613 u117 117),Z1744,Z1744⟩,⟨Z2463,Z6959,Z2463,Z2463⟩,⟨Z3509,(R Z7568 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3764,(R Z7754 u28 28),(R Z163 u36 36)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4833 u76 76),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1960,Z6445,Z1960,Z1960⟩,⟨Z2665,Z7112,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z340 7),(R Z3999 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),Z5014,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,Z6795,Z2136,Z2136⟩,⟨(R u121 Z2961 121),(R Z7250 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4330 u91 91),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5308 u117 117),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2339,Z6884,Z2339,Z2339⟩,⟨Z3359,(R Z7448 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z748 71),Z4641,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z5648 u117 117),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2493,Z6986,Z2493,Z2493⟩,⟨Z3598,(R Z7594 u28 28),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R Z7641 u52 52),(R u65 Z22 65)⟩,⟨Z787,Z4688,Z787,Z787⟩,⟨(R u100 Z1857 100),Z5745,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u121 Z2541 121),Z7027,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z287,Z3828,(R Z7846 u52 52),Z287⟩,⟨(R u93 Z1051 93),(R Z4883 u76 76),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1996 7),Z6735,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2789 62),Z7158,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4044 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1222,(R Z5209 u91 91),Z1222,Z1222⟩,⟨(R u107 Z2222 107),Z6824,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3102,(R Z7288 u52 52),Z3102,Z3102⟩⟩,⟨⟨Z655,Z4442,Z655,Z655⟩,⟨(R u1 Z1666 1),(R (R Z5469 u91 91) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2384 126),Z6905,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3425,Z7492,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3692,Z7713,(R u1 Z39 1)⟩,⟨(R u1 Z823 1),(R Z4745 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1888,(R Z5784 u117 117),Z1888,Z1888⟩,⟨Z2602,(R Z7051 u52 52),Z2602,Z2602⟩⟩,⟨⟨(R u7 Z309 7),Z3868,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1103,Z4931,Z1103,Z1103⟩,⟨(R u56 Z2044 56),Z6753,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u63 Z2840 63),Z7202,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R Z466 u26 26),Z4103,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R Z1364 u28 28),Z5245,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2255,(R Z6845 u28 28),Z2255,Z2255⟩,⟨(R u126 Z3201 126),Z7384,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z685,Z4534,Z685,Z685⟩,⟨Z1718,(R (R Z5504 u91 91) u117 117),Z1718,Z1718⟩,⟨(R u107 Z2428 107),Z6933,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3456,Z7531,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3741,(R Z7734 u28 28),Z88⟩,⟨(R u90 Z907 90),(R (R Z4803 u76 76) u91 91),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1931,(R Z5848 u117 117),Z1931,Z1931⟩,⟨Z2644,Z7079,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z328 71),Z3899,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),Z4985,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2093 57),Z6779,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2933 57),Z7227,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u107 Z532 107),Z4223,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u63 Z1560 63),Z5287,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2295,Z6869,Z2295,Z2295⟩,⟨Z3321,(R Z7421 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z719 7),Z4582,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1751 100),Z5627,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2477 u64 64),Z6965,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3517,Z7579,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3780,Z7787,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z969 u91 91),(R Z4851 u76 76),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1969,Z6715,Z1969,Z1969⟩,⟨(R u100 Z2706 100),Z7123,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4011 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),Z5019,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2159,Z6800,Z2159,Z2159⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7255 u28 28) u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z603,(R Z4342 u91 91),Z603,Z603⟩,⟨Z1638,(R Z5436 u91 91),Z1638,Z1638⟩,⟨(R Z2346 u125 125),Z6888,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3376,(R Z7452 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z761,Z4649,Z761,Z761⟩,⟨(R u100 Z1794 100),Z5712,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2499,(R Z6993 u28 28),Z2499,Z2499⟩,⟨Z3603,Z7601,Z3603,Z3603⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,(R Z7621 u52 52),(R u1 Z6 1)⟩,⟨Z770,(R Z4658 u117 117),Z770,Z770⟩,⟨(R u100 Z1846 100),Z5727,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2504,Z7005,Z2504,Z2504⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3787,(R Z7796 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z4857 u76 76),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1975,Z6720,Z1975,Z1975⟩,⟨(R Z2743 u61 61),(R Z7133 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4023 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u20 Z1183 20),Z5034,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2177,(R Z6808 u28 28),Z2177,Z2177⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7267,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z629,(R (R Z4354 u91 91) u117 117),Z629,Z629⟩,⟨Z1649,(R Z5454 u91 91),Z1649,Z1649⟩,⟨(R u62 Z2356 62),Z6893,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3385,(R Z7466 u52 52),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,(R Z7687 u52 52),(R u65 Z27 65)⟩,⟨Z800,(R Z4713 u117 117),Z800,Z800⟩,⟨(R u100 Z1862 100),(R Z5764 u117 117),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2560,Z7039,Z2560,Z2560⟩⟩,⟨⟨Z292,Z3837,Z292,Z292⟩,⟨Z1077,(R (R Z4890 u76 76) u117 117),Z1077,Z1077⟩,⟨(R u71 Z2013 71),Z6741,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2818 126),Z7169,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4071,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5216 u91 91),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u107 Z2232 107),Z6832,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3116,Z7296,Z3116,Z3116⟩⟩,⟨⟨Z670,Z4450,Z670,Z670⟩,⟨(R u65 Z1689 65),(R (R Z5484 u91 91) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2393 126),Z6912,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3437,Z7503,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,(R Z7721 u52 52),(R u1 Z45 1)⟩,⟨(R u65 Z853 65),(R Z4771 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1902,Z5823,Z1902,Z1902⟩,⟨(R Z2611 u122 122),Z7062,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z316 7),Z3877,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1112,(R Z4956 u91 91),Z1112,Z1112⟩,⟨(R u100 Z2057 100),Z6758,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7211,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z484,Z4115,Z484,Z484⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5263,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2268 u36 36),Z6852,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u63 Z3231 63),Z7398,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z699 u94 94),Z4547,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1734 u36 36),Z5603,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u107 Z2438 107),Z6940,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3472,Z7557,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3757,(R (R Z7739 u28 28) u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,(R (R (R Z4809 u76 76) u91 91) u117 117),Z917,Z917⟩,⟨Z1949,Z6041,Z1949,Z1949⟩,⟨Z2649,Z7101,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z333 71),(R Z3974 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1143 7),Z5004,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),Z6786,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2941 57),Z7241,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z551,(R Z4239 u117 117),Z551,Z551⟩,⟨(R u93 Z1582 93),(R Z5294 u117 117),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2319 u61 61),Z6875,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3335,Z7437,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z733 71),Z4625,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1756,(R Z5634 u117 117),Z1756,Z1756⟩,⟨Z2484,Z6973,Z2484,Z2484⟩,⟨Z3528,Z7587,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3619,(R Z7625 u52 52),(R u1 Z14 1)⟩,⟨Z776,Z4667,Z776,Z776⟩,⟨(R u100 Z1850 100),Z5733,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u57 Z2509 57),Z7018,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z267,Z3805,(R Z7828 u52 52),Z267⟩,⟨Z1027,(R Z4863 u76 76),Z1027,Z1027⟩,⟨(R u7 Z1984 7),Z6727,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7141,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4033 u76 76) u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5040,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2187 u122 122),Z6813,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7276 u52 52),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u93 Z637 93),(R Z4363 u91 91),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1653 u94 94),(R Z5459 u91 91),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u62 Z2364 62),Z6897,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3401,Z7480,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3671,(R (R Z7695 u28 28) u52 52),(R u65 Z31 65)⟩,⟨(R Z807 u76 76),(R Z4734 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u100 Z1866 100),(R Z5770 u117 117),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2584 u52 52),(R Z7043 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨Z296,Z3859,Z296,Z296⟩,⟨Z1087,(R (R Z4899 u76 76) u117 117),Z1087,Z1087⟩,⟨(R u71 Z2021 71),Z6745,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7191,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z440,Z4090,Z440,Z440⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5236,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u107 Z2237 107),(R Z6837 u52 52),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3120 u122 122),(R Z7305 u52 52),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z676,(R Z4456 u117 117),Z676,Z676⟩,⟨(R u65 Z1698 65),(R (R Z5490 u91 91) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2403,Z6923,Z2403,Z2403⟩,⟨Z3446,Z7515,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3729,(R Z7725 u52 52),(R u65 Z65 65)⟩,⟨(R u20 Z868 20),(R Z4777 u76 76),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R Z1921 u117 117),Z5830,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2633,(R Z7072 u28 28),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z320 71),Z3881,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1121,(R Z4961 u91 91),Z1121,Z1121⟩,⟨(R u100 Z2069 100),(R Z6762 u52 52),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u56 Z2882 56),Z7219,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z493,Z4201,Z493,Z493⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z5270,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R u107 (R u100 Z2273 100) 107),Z6858,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7409 u52 52),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z704 u94 94),Z4566,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1740 100),Z5610,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2458,Z6950,Z2458,Z2458⟩,⟨Z3503,Z7563,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z141,Z3761,(R Z7747 u28 28),Z141⟩,⟨(R u20 Z926 20),(R Z4830 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1954,Z6289,Z1954,Z1954⟩,⟨Z2662,(R Z7105 u52 52),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z3990 u76 76) u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),(R Z5008 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6791 u52 52),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7247,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z559,Z4248,Z559,Z559⟩,⟨Z1609,Z5301,Z1609,Z1609⟩,⟨Z2332,Z6880,Z2332,Z2332⟩,⟨Z3352,(R Z7444 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z742 71),(R Z4633 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,Z5641,Z1765,Z1765⟩,⟨Z2489,Z6979,Z2489,Z2489⟩,⟨Z3534,(R Z7591 u28 28),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R Z7632 u52 52),(R u65 Z19 65)⟩,⟨Z780,(R Z4680 u117 117),Z780,Z780⟩,⟨(R u100 Z1854 100),(R Z5739 u117 117),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u57 Z2518 57),Z7024,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z271,Z3823,Z7839,Z271⟩,⟨(R Z1047 u29 29),(R Z4877 u76 76),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1992 7),Z6732,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7148,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4041 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5047 u117 117),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u107 Z2219 107),Z6817,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7283,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z652,Z4431,Z652,Z652⟩,⟨(R Z1658 u94 94),(R Z5466 u91 91),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2377 126),Z6901,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3420,(R Z7488 u52 52),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3689,(R Z7703 u52 52),(R u1 Z36 1)⟩,⟨Z811,(R Z4741 u76 76),Z811,Z811⟩,⟨(R u100 Z1870 100),Z5777,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2596,Z7048,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z304 7),Z3863,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1100,Z4927,Z1100,Z1100⟩,⟨Z2030,Z6750,Z2030,Z2030⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7198,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R Z461 u26 26),Z4098,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1358,Z5241,Z1358,Z1358⟩,⟨(R u107 Z2241 107),(R Z6841 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 Z3192 62),Z7339,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z680,Z4523,Z680,Z680⟩,⟨(R u65 Z1704 65),(R Z5497 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2415 63),Z6929,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3452,(R Z7520 u52 52),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3737,(R Z7730 u52 52),(R u65 Z69 65)⟩,⟨(R u90 Z895 90),(R Z4782 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1925,Z5841,Z1925,Z1925⟩,⟨Z2640,Z7076,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z325 71),Z3885,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1127 u94 94),Z4981,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2083,Z6767,Z2083,Z2083⟩,⟨(R (R u56 Z2902 56) u64 64),Z7224,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),Z4213,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1521 u26 26) u29 29),Z5275,(R (R Z1521 u26 26) u29 29),(R (R Z1521 u26 26) u29 29)⟩,⟨Z2280,Z6865,Z2280,Z2280⟩,⟨(R (R Z3315 u120 120) u127 127),Z7418,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4575 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,Z5615,Z1746,Z1746⟩,⟨Z2469,(R Z6961 u28 28),Z2469,Z2469⟩,⟨Z3510,Z7571,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3775,(R (R Z7768 u28 28) u52 52),(R u100 Z180 100)⟩,⟨(R Z966 u84 84),(R (R Z4834 u76 76) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1963,Z6497,Z1963,Z1963⟩,⟨Z2694,Z7114,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z341 7),(R Z4006 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),Z5015,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2147,(R Z6796 u28 28),Z2147,Z2147⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z7252 u28 28),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4331 u91 91),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5432 u91 91),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2342 u125 125),Z6885,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3372,(R Z7449 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z749 71),Z4642,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1790 u36 36) u43 43),Z5709,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2495,Z6987,Z2495,Z2495⟩,⟨Z3599,(R (R Z7595 u28 28) u52 52),Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,Z7661,(R u65 Z23 65)⟩,⟨Z788,(R Z4695 u117 117),Z788,Z788⟩,⟨(R u100 Z1858 100),(R Z5748 u117 117),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u121 Z2542 121),(R Z7029 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z288,Z3829,(R Z7848 u52 52),Z288⟩,⟨(R u93 Z1054 93),(R Z4884 u76 76),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1997 7),Z6736,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2790 62),Z7159,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z410,Z4055,Z410,Z410⟩,⟨(R Z1229 u84 84),(R Z5211 u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2224 107),Z6825,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3106,Z7289,Z3106,Z3106⟩⟩,⟨⟨Z657,Z4443,Z657,Z657⟩,⟨(R u1 Z1668 1),(R Z5471 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2386 126),Z6906,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3427,Z7494,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,Z7714,(R u1 Z40 1)⟩,⟨(R u65 Z840 65),(R Z4746 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,Z5817,Z1893,Z1893⟩,⟨Z2605,Z7052,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z310 7),Z3873,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1105,Z4932,Z1105,Z1105⟩,⟨Z2045,(R Z6754 u28 28),Z2045,Z2045⟩,⟨(R u63 Z2842 63),Z7203,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4105 u117 117),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1366 u28 28),Z5258,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2258,(R (R Z6846 u28 28) u52 52),Z2258,Z2258⟩,⟨(R u126 Z3202 126),Z7387,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z689,Z4535,Z689,Z689⟩,⟨Z1720,Z5598,Z1720,Z1720⟩,⟨Z2429,Z6934,Z2429,Z2429⟩,⟨Z3458,Z7532,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3750,(R Z7735 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u90 Z908 90),(R (R Z4805 u76 76) u91 91),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1936,(R Z5853 u117 117),Z1936,Z1936⟩,⟨Z2645,(R Z7080 u52 52),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z329 71),(R Z3915 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z4986,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2100 57),Z6780,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2935 57),Z7234,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4227,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u63 Z1571 63),(R Z5288 u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2297,Z6870,Z2297,Z2297⟩,⟨Z3322,Z7422,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z720 7),Z4583,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1752 100),(R Z5628 u117 117),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2478 u64 64),Z6967,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3519,Z7581,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3782,Z7788,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z971 20),(R Z4852 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1971,Z6716,Z1971,Z1971⟩,⟨(R (R Z2714 u84 84) u120 120),Z7124,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4018 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),Z5029,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2160,Z6801,Z2160,Z2160⟩,⟨Z3018,Z7260,Z3018,Z3018⟩⟩,⟨⟨(R Z620 u29 29),(R Z4343 u91 91),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1639,(R Z5437 u91 91),Z1639,Z1639⟩,⟨(R Z2347 u125 125),Z6889,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3378,Z7456,Z3378,Z3378⟩⟩,⟨⟨Z762,Z4650,Z762,Z762⟩,⟨(R u107 (R u100 Z1796 100) 107),(R Z5713 u117 117),(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨Z2500,(R Z6995 u28 28),Z2500,Z2500⟩,⟨Z3609,(R Z7603 u52 52),Z3609,Z3609⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40591 ok40591)
