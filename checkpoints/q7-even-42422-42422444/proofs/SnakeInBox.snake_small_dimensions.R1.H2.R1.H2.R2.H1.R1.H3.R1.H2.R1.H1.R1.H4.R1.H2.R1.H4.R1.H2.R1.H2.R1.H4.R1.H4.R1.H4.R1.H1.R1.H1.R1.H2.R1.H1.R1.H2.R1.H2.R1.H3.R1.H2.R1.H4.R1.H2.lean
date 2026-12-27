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
private def s31050 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (node (lf 2617548835) (lf 1008911876761583680) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921925) (lf 8781587015776552484896) (lf 44535388921925) (lf 44535388921925)) (lf 7315742821)) (node (node (lf 1155211) (lf 112157300195339) (lf 1155211) (lf 1155211)) (node (lf 130304007577741) (lf 792710508083281932) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698586323) (lf 936856486981271620) (lf 14698586323) (lf 14698586323)) (lf 1153058409375531192)) (node (node (lf 14026940553) (lf 105560230330392) (lf 14026940553) (lf 14026940553)) (node (lf 1556634) (lf 6493920523659648335884) (lf 1556634) (lf 1556634)) (lf 122610245066955) (lf 3244321)) (node (node (lf 33537319477269) (lf 1008892085552283676) (lf 33537319477269) (lf 33537319477269)) (node (lf 125908377182403) (lf 1044939577087213588) (lf 125908377182403) (lf 125908377182403)) (lf 9445746397716005191840) (lf 3277145))) (node (node (node (lf 1204359) (lf 126450682494987) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 8486484170782192386124) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713566560397) (lf 828759099599880230) (lf 112713566560397) (lf 112713566560397)) (lf 909415)) (node (node (lf 112710479093893) (lf 1026940568519524363) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468967) (lf 7969660047360073564168) (lf 7449468967) (lf 7449468967)) (node (lf 119311307415701) (lf 1044957172628963398) (lf 119311307415701) (lf 119311307415701)) (lf 17248821441)) (node (node (lf 46731190542357) (lf 119853881704472) (lf 46731190542357) (lf 46731190542357)) (node (lf 1581121) (lf 6272586616372495335436) (lf 1581121) (lf 1581121)) (lf 6241820701) (lf 3375405)) (node (node (lf 990879889489084556) (lf 7822338316140471222316) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1468229558850871302) (lf 7969732112650693017622) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 1876069) (lf 3539297))) (node (node (node (lf 4630618117) (lf 864785690750451719) (lf 4630618117) (lf 4630618117)) (node (lf 3288637449) (lf 981901274113589332) (lf 3288637449) (lf 3288637449)) (node (lf 6376005711) (lf 1044953871946547238) (lf 6376005711) (lf 6376005711)) (lf 202317522370608)) (node (node (lf 1187979) (lf 125351439925259) (lf 1187979) (lf 1187979)) (node (lf 4362477613) (lf 8781370829800298774536) (lf 4362477613) (lf 4362477613)) (lf 14966907031) (lf 3178765)) (node (node (lf 1237139) (lf 8412490002516081475612) (lf 1237139) (lf 1237139)) (node (lf 141300197695665) (lf 8191120057635816423436) (lf 141300197695665) (lf 141300197695665)) (lf 12913153249393756454942) (lf 3522881)) (node (node (lf 12819112095) (lf 981879283881033772) (lf 12819112095) (lf 12819112095)) (node (lf 15637995657) (lf 8781623039076013375510) (lf 15637995657) (lf 15637995657)) (lf 1062977070777794724) (lf 3285391))) (node (node (node (lf 188423) (lf 1008911876090232843) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 1026940568922259546) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 7305793455477668479024) (lf 16040714439) (lf 16040714439)) (lf 991351)) (node (node (lf 1140957193) (lf 85769020735512) (lf 1140957193) (lf 1140957193)) (node (lf 1507476) (lf 7305703361494888349704) (lf 1507476) (lf 1507476)) (lf 16711885013) (lf 3277079)) (node (node (lf 85232590831888008332066826) (lf 8486421093999130017820) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161600707) (lf 8781559983183671934988) (lf 14161600707) (lf 14161600707)) (lf 12986944728738600452128) (lf 3375437)) (node (node (lf 87046200935750735069642768) (lf 8486421113790339317824) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1044953874766004360) (lf 7969741125347505913888) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 1044962122311188646) (lf 3539321)))) (node (node (node (node (lf 286727) (lf 94567060045848) (lf 286727) (lf 286727)) (node (lf 6644097059) (lf 9150611986836148224064) (lf 6644097059) (lf 6644097059)) (node (lf 51132727140421) (lf 7674593222366639472676) (lf 51132727140421) (lf 51132727140421)) (lf 893005)) (node (node (lf 1155085) (lf 1008922871206674439) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907596) (lf 1071944680097038368) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728707) (lf 1071965575314260038) (lf 1728707) (lf 1728707)) (lf 1711431637323710524)) (node (node (lf 1204243) (lf 1008918473160097816) (lf 1204243) (lf 1204243)) (node (lf 4362575901) (lf 7305577262904345001996) (lf 4362575901) (lf 4362575901)) (lf 999920078253867162) (lf 3211559)) (node (node (lf 85837127663781805736280076) (lf 9150611967044938924060) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15369674949) (lf 1044943975133790228) (lf 15369674949) (lf 15369674949)) (lf 1859683) (lf 3440987))) (node (node (node (lf 1335435) (lf 136347495104523) (lf 1335435) (lf 1335435)) (node (lf 125905692565637) (lf 8486511192379956658252) (lf 125905692565637) (lf 125905692565637)) (node (lf 121510062301325) (lf 8781442903887011250214) (lf 121510062301325) (lf 121510062301325)) (lf 7449960551)) (node (node (lf 7526974222789667537028) (lf 1117012562409111559) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819243183) (lf 6124994647185017716744) (lf 12819243183) (lf 12819243183)) (node (lf 972894631594852500) (lf 1071984268622544976) (lf 972894631594852500) (lf 972894631594852500)) (lf 3252619)) (node (node (lf 117108525670547) (lf 123152416636952) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738221944865) (lf 7969687071156861091852) (lf 35738221944865) (lf 35738221944865)) (lf 14832853197) (lf 3522861)) (node (node (lf 2214846491) (lf 8486421102795223040044) (lf 2214846491) (lf 2214846491)) (node (lf 1695943) (lf 7305703369191469744150) (lf 1695943) (lf 1695943)) (lf 107598678076771388835266596) (lf 3457381))) (node (node (node (lf 10000343173) (lf 1008900880973791243) (lf 10000343173) (lf 10000343173)) (node (lf 162730942431240) (lf 1008922871877861460) (lf 162730942431240) (lf 162730942431240)) (node (lf 7449731147) (lf 1044931881982099498) (lf 7449731147) (lf 7449731147)) (lf 974965)) (node (node (lf 1695889) (lf 126452897759334) (lf 1695889) (lf 1695889)) (node (lf 532529) (lf 7453223270889304653832) (lf 532529) (lf 532529)) (lf 122060287819926) (lf 3326221)) (node (node (lf 48929945346069) (lf 7527136358968959959068) (lf 48929945346069) (lf 48929945346069)) (node (lf 1153027620231119008) (lf 1044931879968833548) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 15101321423) (lf 3227973)) (node (node (lf 14966579355) (lf 1008900881645305900) (lf 14966579355) (lf 14966579355)) (node (lf 15638143173) (lf 8781370839695903424538) (lf 15638143173) (lf 15638143173)) (lf 13208400242012121219110) (lf 3457393))) (node (node (node (lf 1237127) (lf 1026926277485690944) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 1117012562409242714) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396644407632502292496) (lf 7969885249331675054128) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1693419988264583256)) (node (node (lf 2214731785) (lf 981879282806915096) (lf 2214731785) (lf 2214731785)) (node (lf 12416508055) (lf 8781442887394336833544) (lf 12416508055) (lf 12416508055)) (lf 15101272277) (lf 3162395)) (node (node (lf 10537361555) (lf 8265096193911231774748) (lf 10537361555) (lf 10537361555)) (node (lf 8338874188302428700867) (lf 5903633724897170210836) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 123710025179297) (lf 3178833)) (node (node (lf 123708011454623) (lf 8265096213702441074752) (lf 123708011454623) (lf 123708011454623)) (node (lf 99739700883462732043010058) (lf 1044931881311010848) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15638257893) (lf 3391869)))) (node (node (node (node (lf 286739) (lf 116553869885451) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 8043735291414593568844) (lf 11476983971) (lf 11476983971)) (node (lf 51132458639373) (lf 828759099465662500) (lf 51132458639373) (lf 51132458639373)) (lf 7315497005)) (node (node (lf 81000834017446539126980612) (lf 116555346771975) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 130854232694894) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 999917876880851032) (lf 1744981) (lf 1744981)) (lf 17181802716)) (node (node (lf 10134659219) (lf 1117004865827602456) (lf 10134659219) (lf 10134659219)) (node (lf 1432179870104141854) (lf 8191020978444014092300) (lf 1432179870104141854) (lf 1432179870104141854)) (lf 6510321755) (lf 3326247)) (node (node (lf 88521223397517) (lf 7527136367765052981292) (lf 88521223397517) (lf 88521223397517)) (node (lf 117111747289221) (lf 1071984264596013076) (lf 117111747289221) (lf 117111747289221)) (lf 7181492323) (lf 3162463))) (node (node (node (lf 1597603) (lf 918820090991050763) (lf 1597603) (lf 1597603)) (node (lf 6912598055) (lf 1026932872340865100) (lf 6912598055) (lf 6912598055)) (node (lf 8117504253868195217548) (lf 909828290939273254) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040902862)) (node (node (lf 139275) (lf 1026943869403299936) (lf 139275) (lf 139275)) (node (lf 16040452267) (lf 8781325793804024987656) (lf 16040452267) (lf 16040452267)) (lf 14564352199) (lf 3482023)) (node (node (lf 14295474325) (lf 1117018059967332376) (lf 14295474325) (lf 14295474325)) (node (lf 1441187618913386528) (lf 7453205258689818394636) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 15101304989) (lf 3277119)) (node (node (lf 2080595991) (lf 8265096202707324796972) (lf 2080595991) (lf 2080595991)) (node (lf 14564253893) (lf 127555698081814) (lf 14564253893) (lf 14564253893)) (lf 125909316706469) (lf 3424615))) (node (node (node (lf 11074117765) (lf 1116987273641295883) (lf 11074117765) (lf 11074117765)) (node (lf 96218878664867) (lf 9150611997831264501844) (lf 96218878664867) (lf 96218878664867)) (node (lf 14027448523) (lf 8781559999676346351658) (lf 14027448523) (lf 14027448523)) (lf 974931)) (node (node (lf 1302663) (lf 1117019160754192486) (lf 1302663) (lf 1302663)) (node (lf 106114751766673) (lf 828753600028393480) (lf 106114751766673) (lf 106114751766673)) (lf 53332287332377) (lf 3260687)) (node (node (lf 18143619751945) (lf 8412580074508629049372) (lf 18143619751945) (lf 18143619751945)) (node (lf 4765294659) (lf 1071957875780075532) (lf 4765294659) (lf 4765294659)) (lf 1008928926708908190) (lf 3211591)) (node (node (lf 1318945) (lf 9150611975841031946284) (lf 1318945) (lf 1318945)) (node (lf 14564335753) (lf 909828290133966874) (lf 14564335753) (lf 14564335753)) (lf 131407277777095) (lf 3359091))) (node (node (node (lf 9739988966106397196292) (lf 105560230330379) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90673421238059478307602444) (lf 1035951066711900256) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15101206733) (lf 1044946176036126768) (lf 15101206733) (lf 15101206733)) (lf 141303956185305)) (node (node (lf 5436088337) (lf 94565113888792) (lf 5436088337) (lf 5436088337)) (node (lf 12349390998) (lf 8781623031379431981064) (lf 12349390998) (lf 12349390998)) (lf 1794139) (lf 3375389)) (node (node (lf 14698143899) (lf 9150539909450900865052) (lf 14698143899) (lf 14698143899)) (node (lf 11953868503918561476612) (lf 7969669061156398088212) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 123709890961569) (lf 3342673)) (node (node (lf 123708011454609) (lf 9150539929242110165056) (lf 123708011454609) (lf 123708011454609)) (node (lf 120410282221763) (lf 1044939577892519968) (lf 120410282221763) (lf 120410282221763)) (lf 61030076604459) (lf 3506557)))) (node (node (node (node (lf 1138821) (lf 123151744958475) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 954875278302806092) (lf 1351717) (lf 1351717)) (node (lf 121510062301387) (lf 127555698196516) (lf 121510062301387) (lf 121510062301387)) (lf 130307430383788)) (node (node (lf 95118293082253) (lf 1008926169741606923) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 5903624711100845686792) (lf 3154468903) (lf 3154468903)) (node (lf 102762974708232082422267924) (lf 8781560013969997512772) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 210014640521278)) (node (node (lf 14161240211) (lf 116555346771992) (lf 14161240211) (lf 14161240211)) (node (lf 12953575599) (lf 7231799293808627335180) (lf 12953575599) (lf 12953575599)) (lf 6510321749) (lf 3522857)) (node (node (lf 121506840682645) (lf 8412580083304722071596) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630279) (lf 1044923084546768918) (lf 1630279) (lf 1630279)) (lf 15369789603) (lf 3408225))) (node (node (node (lf 2483101701) (lf 1026906483658555403) (lf 2483101701) (lf 2483101701)) (node (lf 1035923583015338118) (lf 1117004865827848268) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898083468) (lf 127555698212902) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 131407076245678)) (node (node (lf 385031) (lf 123152416636939) (lf 385031) (lf 385031)) (node (lf 1450033) (lf 6125039683181291503624) (lf 1450033) (lf 1450033)) (lf 14564253847) (lf 3211529)) (node (node (lf 10256524826167014998022) (lf 7527046286976412385308) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115691323553) (lf 7453232280287582666764) (lf 106115691323553) (lf 106115691323553)) (lf 1826911) (lf 3408193)) (node (node (lf 6375596055) (lf 9150539918246993887276) (lf 6375596055) (lf 6375596055)) (node (lf 15638077639) (lf 1044942875756363798) (lf 15638077639) (lf 15638077639)) (lf 1062977070778040516) (lf 3441003))) (node (node (node (lf 13221798021) (lf 954868679756480523) (lf 13221798021) (lf 13221798021)) (node (lf 783720904639398026) (lf 8412724223781565628506) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 972878686393663536) (lf 13893198023) (lf 13893198023)) (lf 1851602)) (node (node (lf 1695903) (lf 954848888546885656) (lf 1695903) (lf 1695903)) (node (lf 105564995960976) (lf 8191102041038283653128) (lf 105564995960976) (lf 105564995960976)) (lf 1549304248486494232) (lf 3277077)) (node (node (lf 10330573015638421454868) (lf 7822338307344378200092) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 13624713411) (lf 1044943974596919308) (lf 13624713411) (lf 13624713411)) (lf 53332689952801) (lf 3342663)) (node (node (lf 53330676293661) (lf 7822338327135587500096) (lf 53330676293661) (lf 53330676293661)) (node (lf 972891882010476680) (lf 7969732118148251156512) (lf 972891882010476680) (lf 972891882010476680)) (lf 127008828350631) (lf 3424633))) (node (node (node (lf 106507) (lf 981896878281670732) (lf 106507) (lf 106507)) (node (lf 130303739125925) (lf 9150621013826612281444) (lf 130303739125925) (lf 130303739125925)) (node (lf 1008921229322190992) (lf 1071984266475061296) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 140754200363224)) (node (node (lf 11879456909) (lf 981890277923356696) (lf 11879456909) (lf 11879456909)) (node (lf 16711688377) (lf 5903624713299868942348) (lf 16711688377) (lf 16711688377)) (lf 12765570287955625000986) (lf 3490077)) (node (node (lf 18143888236565) (lf 981870487788011548) (lf 18143888236565) (lf 18143888236565)) (node (lf 14295802051) (lf 828753600833699860) (lf 14295802051) (lf 14295802051)) (lf 141302345441441) (lf 3473749)) (node (node (lf 8265006124671624773776) (lf 981890278997311552) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 981897982156300426) (lf 1044943975939096608) (lf 981897982156300426) (lf 981897982156300426)) (lf 13355929156955920744490) (lf 3408255))))) (node (node (node (node (node (lf 90117) (lf 123154362793995) (lf 90117) (lf 90117)) (node (lf 2885984291) (lf 9150593972437638709312) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921869) (lf 8781623044573571514400) (lf 44535388921869) (lf 44535388921869)) (lf 7315742797)) (node (node (lf 1269899) (lf 112159515033676) (lf 1269899) (lf 1269899)) (node (lf 130303739076749) (lf 101164465954828) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 1071964475802632260) (lf 14295916739) (lf 14295916739)) (lf 893021)) (node (node (lf 11879587985) (lf 1116998268757737496) (lf 11879587985) (lf 11879587985)) (node (lf 12752076954) (lf 828743704692031500) (lf 12752076954) (lf 12752076954)) (lf 122610245066907) (lf 3277089)) (node (node (lf 85835946946058649289785356) (lf 9150593952646429409308) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 14295867589) (lf 7453367392674450538516) (lf 14295867589) (lf 14295867589)) (lf 9445746397716005126304) (lf 3342681))) (node (node (node (lf 1335431) (lf 9060565016) (lf 1335431) (lf 1335431)) (node (lf 15369281699) (lf 981896876067078220) (lf 15369281699) (lf 15369281699)) (node (lf 130305886871693) (lf 7674638259462424887334) (lf 130305886871693) (lf 130305886871693)) (lf 7449927759)) (node (node (lf 112711552835717) (lf 1035947767908483083) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449600047) (lf 1044916486537379848) (lf 7449600047) (lf 7449600047)) (node (lf 121510330671253) (lf 1071984267951456326) (lf 121510330671253) (lf 121510330671253)) (lf 141303889002688)) (node (node (lf 83418980732527781374738436) (lf 1117012562409111576) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738356260913) (lf 828747003226963980) (lf 35738356260913) (lf 35738356260913)) (lf 6241755165) (lf 3391789)) (node (node (lf 990878240020267148) (lf 8043699245025388494892) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736546106338197510) (lf 6494001593950499291158) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 55531981545509) (lf 3375461))) (node (node (node (lf 4630683653) (lf 864785690750451723) (lf 4630683653) (lf 4630683653)) (node (lf 162730942447652) (lf 9150566961834990714964) (lf 162730942447652) (lf 162730942447652)) (node (lf 7449747535) (lf 1044957170481479718) (lf 7449747535) (lf 7449747535)) (lf 1657385143260282928)) (node (node (lf 1187975) (lf 1117018060974129252) (lf 1187975) (lf 1187975)) (node (lf 401453) (lf 6125057697579801018376) (lf 401453) (lf 401453)) (lf 122060287918278) (lf 3195149)) (node (node (lf 1302679) (lf 8486276978811053899804) (lf 1302679) (lf 1302679)) (node (lf 141300197695649) (lf 1044928581433901068) (lf 141300197695649) (lf 141300197695649)) (lf 15101321435) (lf 3547567)) (node (node (lf 14966595743) (lf 9150566939844758159404) (lf 14966595743) (lf 14966595743)) (node (lf 14564335813) (lf 1071984264730230806) (lf 14564335813) (lf 14564335813)) (lf 1892455) (lf 3375473))) (node (node (node (lf 319495) (lf 1026926274868150279) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 9150612001129799385178) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 8781532981377116962864) (lf 16040845519) (lf 16040845519)) (lf 8121147495)) (node (node (lf 2214731789) (lf 1116978477548142616) (lf 2214731789) (lf 2214731789)) (node (lf 1343636) (lf 7453277314084833198088) (lf 1343636) (lf 1343636)) (lf 1843417) (lf 3293463)) (node (node (lf 10404368998033136959498) (lf 918820093004709916) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15235342531) (lf 1044949472155140108) (lf 15235342531) (lf 15235342531)) (lf 12986944727638820388896) (lf 3391821)) (node (node (lf 87046201075363972919787536) (lf 918839884214009920) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1663051) (lf 1044926383752790048) (lf 1663051) (lf 1663051)) (lf 1071984270166769830) (lf 3187075)))) (node (node (node (node (lf 155659) (lf 94560952975371) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 1035933474525855808) (lf 11208532131) (lf 11208532131)) (node (lf 59928820162629) (lf 7969741127546529169444) (lf 59928820162629) (lf 59928820162629)) (lf 892973)) (node (node (lf 42334217805837) (lf 1008922871206674443) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 101166210785318) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728659) (lf 936859785516154954) (lf 1728659) (lf 1728659)) (lf 2105581)) (node (node (lf 1543675923) (lf 1026932871938015256) (lf 1543675923) (lf 1543675923)) (node (lf 4094009373) (lf 7453151215494289850380) (lf 4094009373) (lf 4094009373)) (lf 999920078253801626) (lf 3227943)) (node (node (lf 85837127663780156267462668) (lf 1035913683316555804) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14295801989) (lf 7674755343157132083220) (lf 14295801989) (lf 14295801989)) (lf 6913040483) (lf 3473755))) (node (node (node (lf 1597579) (lf 136348770959384) (lf 1597579) (lf 1597579)) (node (lf 15369281669) (lf 1008918473831350348) (lf 15369281669) (lf 15369281669)) (node (lf 130306155323533) (lf 855785095410728998) (lf 130306155323533) (lf 130306155323533)) (lf 7449960527)) (node (node (lf 7527046280383705464964) (lf 1117012563415990362) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 6493929528659879837704) (lf 16040468655) (lf 16040468655)) (node (lf 990909030104334484) (lf 1071984269159415896) (lf 990909030104334484) (lf 990909030104334484)) (lf 3293443)) (node (node (lf 14295408787) (lf 1117015860944044056) (lf 14295408787) (lf 14295408787)) (node (lf 1441187619047702576) (lf 1044919785340747788) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 14832853149) (lf 3309885)) (node (node (lf 2214846487) (lf 918828889097732140) (lf 2214846487) (lf 2214846487)) (node (lf 15503843527) (lf 7969786155846221561878) (lf 15503843527) (lf 15503843527)) (lf 13134604257418382180388) (lf 3506533))) (node (node (node (lf 11074084997) (lf 1035922479140667403) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 9150593983432754987092) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 891813892698193962) (lf 6375989319) (lf 6375989319)) (lf 958563)) (node (node (lf 1302667) (lf 126450951569419) (lf 1302667) (lf 1302667)) (node (lf 401425) (lf 7969732104954111623176) (lf 401425) (lf 401425)) (lf 122059885166742) (lf 3162383)) (node (node (lf 18143619768329) (lf 7822284264148849655836) (lf 18143619768329) (lf 18143619768329)) (node (lf 1153027620231053472) (lf 882806691430170636) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 15101321375) (lf 3260741)) (node (node (lf 12819095703) (lf 9150593961442522431532) (lf 12819095703) (lf 12819095703)) (node (lf 14564237449) (lf 828753601236353050) (lf 14564237449) (lf 14564237449)) (lf 131407277777123) (lf 3482023))) (node (node (node (lf 1368199) (lf 1035933476472012864) (lf 1368199) (lf 1368199)) (node (lf 90673421184014633310388236) (lf 8486529217773582450784) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14027448525) (lf 1044943977012838448) (lf 14027448525) (lf 14027448525)) (lf 206716307161204)) (node (node (lf 3288473609) (lf 1008900880973791256) (lf 3288473609) (lf 3288473609)) (node (lf 104465954029718) (lf 972878683709308936) (lf 104465954029718) (lf 104465954029718)) (lf 136904298930389) (lf 3195163)) (node (node (lf 120407060603027) (lf 8412670146501176623132) (lf 120407060603027) (lf 120407060603027)) (node (lf 1613893) (lf 6051207677487115059220) (lf 1613893) (lf 1613893)) (lf 141302345490641) (lf 3211601)) (node (node (lf 106113677893777) (lf 8412670166292385923136) (lf 106113677893777) (lf 106113677893777)) (node (lf 99740291179273090748661770) (lf 936849888300892192) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16712016103) (lf 3416479)))) (node (node (node (node (lf 548883) (lf 119855827861528) (lf 548883) (lf 548883)) (node (lf 15235080355) (lf 8265096220299510841420) (lf 15235080355) (lf 15235080355)) (node (lf 100344827939109294114947084) (lf 7453277329477995986980) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15906676941)) (node (node (lf 81000834017453136398098442) (lf 116555346771979) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288719399) (lf 5460866824533992112136) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 1071975470918910040) (lf 48933972254741) (lf 48933972254741)) (lf 7449862207)) (node (node (lf 10403094675) (lf 981901273039798296) (lf 10403094675) (lf 10403094675)) (node (lf 1581247) (lf 1044916486805815308) (lf 1581247) (lf 1581247)) (lf 6241869909) (lf 3408169)) (node (node (lf 86322065875085) (lf 7822284272944942678060) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311429) (lf 1044919786011836438) (lf 125907840311429) (lf 125907840311429)) (lf 7181459491) (lf 3244383))) (node (node (node (lf 7158066364012550996100) (lf 954848888546885643) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 9150611993433217990732) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707800064226900869260) (lf 936849888703545382) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040902830)) (node (node (lf 253969) (lf 1035951068658057312) (lf 253969) (lf 253969)) (node (lf 12819226791) (lf 6125012661583527231496) (lf 12819226791) (lf 12819226791)) (lf 14564352151) (lf 3514795)) (node (node (lf 14295408773) (lf 126450951569432) (lf 14295408773) (lf 14295408773)) (node (lf 106115691389105) (lf 1044923083875680268) (lf 106115691389105) (lf 106115691389105)) (lf 14832804045) (lf 3309887)) (node (node (lf 4228112411) (lf 8412670155297269645356) (lf 4228112411) (lf 4228112411)) (node (lf 15637995717) (lf 1044939577221431318) (lf 15637995717) (lf 15637995717)) (lf 130307766132901) (lf 3457383))) (node (node (node (lf 13221601413) (lf 1116987274916986924) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 1035944469642133588) (lf 11745468587) (lf 11745468587)) (node (lf 14027448519) (lf 882806693846089776) (lf 14027448519) (lf 14027448519)) (lf 811091)) (node (node (lf 1433735) (lf 136348502524010) (lf 1433735) (lf 1433735)) (node (lf 864788446912544912) (lf 7305658325498614562824) (lf 864788446912544912) (lf 864788446912544912)) (lf 66526426865689) (lf 3293455)) (node (node (lf 48930482233365) (lf 8486367050803601473564) (lf 48930482233365) (lf 48930482233365)) (node (lf 5033730115) (lf 7453340366678639755276) (lf 5033730115) (lf 5033730115)) (lf 1843297) (lf 3227975)) (node (node (lf 35736342749209) (lf 1035922479409578028) (lf 35736342749209) (lf 35736342749209)) (node (lf 15638077577) (lf 8781559990880253329434) (lf 15638077577) (lf 15638077577)) (lf 131407277777063) (lf 3252619))) (node (node (node (lf 9731907717) (lf 1116998269764829248) (lf 9731907717) (lf 9731907717)) (node (lf 97318390292645) (lf 9150621011627589025888) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027432081) (lf 8191327243009885143088) (lf 14027432081) (lf 14027432081)) (lf 141303956185273)) (node (node (lf 5436219409) (lf 1116987273641295896) (lf 5436219409) (lf 5436219409)) (node (lf 12752044182) (lf 1071984263790706696) (lf 12752044182) (lf 12752044182)) (lf 52233044189259) (lf 3391773)) (node (node (lf 14698111123) (lf 8265123215508996046876) (lf 14698111123) (lf 14698111123)) (node (lf 11953940561512599404548) (lf 1044917586854330388) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 123709890896033) (lf 3375445)) (node (node (lf 864779649745649808) (lf 8265123235300205346880) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 120410416439491) (lf 1044942876427452448) (lf 120410416439491) (lf 120410416439491)) (lf 13355938164705535475786) (lf 3539325)))) (node (node (node (node (lf 1204357) (lf 123154631229464) (lf 1204357) (lf 1204357)) (node (lf 6778363941) (lf 9150539935839179931724) (lf 6778363941) (lf 6778363941)) (node (lf 130306155323595) (lf 1044953871812329508) (lf 130306155323595) (lf 130306155323595)) (lf 1957999)) (node (node (lf 112710479126669) (lf 1008926172627337306) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243499) (lf 6051198663690790535176) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726246480931749908) (lf 1071984267817238596) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 210014103650366)) (node (node (lf 945840594210685075) (lf 1117009263874179096) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12953575583) (lf 7453160222693544607756) (lf 12953575583) (lf 12953575583)) (lf 6510321741) (lf 3162411)) (node (node (lf 121506840682637) (lf 8486367059599694495788) (lf 121506840682637) (lf 121506840682637)) (node (lf 1468216364241534982) (lf 8781370837496880168982) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 15504007363) (lf 3440993))) (node (node (node (lf 4630585349) (lf 1035913683047514123) (lf 4630585349) (lf 4630585349)) (node (lf 3288653861) (lf 8265123246295321624660) (lf 3288653861) (lf 3288653861)) (node (lf 1695823) (lf 1071957877524906022) (lf 1695823) (lf 1695823)) (lf 131407076245678)) (node (node (lf 385055) (lf 1117015861950873696) (lf 385055) (lf 385055)) (node (lf 3288719405) (lf 6493974564656153624584) (lf 3288719405) (lf 3288719405)) (lf 14967005383) (lf 3227913)) (node (node (lf 10256524826167014998022) (lf 7822194192156302082076) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 141300197744817) (lf 828755799320117260) (lf 141300197744817) (lf 141300197744817)) (lf 6510338139) (lf 3440961)) (node (node (lf 6375858207) (lf 8265123224305089069100) (lf 6375858207) (lf 6375858207)) (node (lf 14027382921) (lf 1044943975268007958) (lf 14027382921) (lf 14027382921)) (lf 1062977070778040484) (lf 3457387))) (node (node (node (lf 7231862348606289805445) (lf 981890280943468608) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1417261) (lf 1008926170412744794) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 127555698294832) (lf 14966972619) (lf 14966972619)) (lf 991349)) (node (node (lf 1695919) (lf 1008892084880637976) (lf 1695919) (lf 1695919)) (node (lf 105564995944592) (lf 1044926382142177288) (lf 105564995944592) (lf 105564995944592)) (lf 1549304248956297240) (lf 3162391)) (node (node (lf 10330573015638421438472) (lf 8043699236229295472668) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 14161584323) (lf 7674755338759085572108) (lf 14161584323) (lf 14161584323)) (lf 53332287299617) (lf 3162443)) (node (node (lf 35736342700049) (lf 8043699256020504772672) (lf 35736342700049) (lf 35736342700049)) (node (lf 1044949476048404616) (lf 1044925284241145888) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 131407143297191) (lf 3449251))) (node (node (node (lf 221195) (lf 1008918473160097803) (lf 221195) (lf 221195)) (node (lf 130303739125901) (lf 1117018059967381604) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728595) (lf 972881985465417790) (lf 1728595) (lf 1728595)) (lf 140754200363192)) (node (node (lf 14026940557) (lf 1008911876090232856) (lf 14026940557) (lf 14026940557)) (node (lf 16711688377) (lf 6051198665889813790732) (lf 16711688377) (lf 16711688377)) (lf 12765570287955624935450) (lf 3522845)) (node (node (lf 18143888236557) (lf 9150566931048665137180) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369543875) (lf 1044926382947483668) (lf 15369543875) (lf 15369543875)) (lf 141302345375905) (lf 3490133)) (node (node (lf 1008911880453079184) (lf 9150566950839874437184) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 981896882577490058) (lf 1044946174962384928) (lf 981896882577490058) (lf 981896882577490058)) (lf 13355938164155175485482) (lf 3441023))))) (node (node (node (node (node (lf 155653) (lf 126452897726475) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 8486529200181396406336) (lf 2886000675) (lf 2886000675)) (node (lf 51132458688581) (lf 1071984265401319456) (lf 51132458688581) (lf 51132458688581)) (lf 7315742765)) (node (node (lf 1400971) (lf 1117004865827602443) (lf 1400971) (lf 1400971)) (node (lf 792728653582860428) (lf 936825696159399948) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916691) (lf 972886383511928902) (lf 14295916691) (lf 14295916691)) (lf 892989)) (node (node (lf 14027071633) (lf 954875276826345496) (lf 14027071633) (lf 14027071633)) (node (lf 1392794) (lf 7010429357724455305228) (lf 1392794) (lf 1392794)) (lf 122610245001371) (lf 3326241)) (node (node (lf 85837127537679366701088780) (lf 8486529180390187106332) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15369609413) (lf 7674728321559367811092) (lf 15369609413) (lf 15369609413)) (lf 9445746397715736690848) (lf 3359067))) (node (node (node (lf 1597575) (lf 7113736203) (lf 1597575) (lf 1597575)) (node (lf 11611185285) (lf 9150566957436944203852) (lf 11611185285) (lf 11611185285)) (node (lf 130306155323589) (lf 7969786164642314584102) (lf 130306155323589) (lf 130306155323589)) (lf 909391)) (node (node (lf 112711552966797) (lf 119853881704459) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702699) (lf 5903633718300100444168) (lf 11879702699) (lf 11879702699)) (node (lf 990910679573217476) (lf 1071984268219891786) (lf 990910679573217476) (lf 990910679573217476)) (lf 3195139)) (node (node (lf 10182981044251920580612) (lf 1026943867054456856) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35738356260897) (lf 7305604284502109274124) (lf 35738356260897) (lf 35738356260897)) (lf 15101305051) (lf 3457325)) (node (node (lf 990879889489035404) (lf 8265060173910305767468) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1630403) (lf 828753600967917590) (lf 1630403) (lf 1630403)) (lf 13134604257418382426180) (lf 3391845))) (node (node (node (lf 4630814725) (lf 981879285827190828) (lf 4630814725) (lf 4630814725)) (node (lf 162730271342600) (lf 8412724220483030745172) (lf 162730271342600) (lf 162730271342600)) (node (lf 5302214727) (lf 1071984265803972646) (lf 5302214727) (lf 5302214727)) (lf 202317522141232)) (node (node (lf 1302673) (lf 1117018059967332363) (lf 1302673) (lf 1302673)) (node (lf 4362477613) (lf 6493992579054663139336) (lf 4362477613) (lf 4362477613)) (lf 122060287918230) (lf 3244301)) (node (node (lf 18143619768341) (lf 774704904928591900) (lf 18143619768341) (lf 18143619768341)) (node (lf 141300197630113) (lf 828759097855049740) (lf 141300197630113) (lf 141300197630113)) (lf 123710025195727) (lf 3178821)) (node (node (lf 10671579287) (lf 8412724198492798189612) (lf 10671579287) (lf 10671579287)) (node (lf 15638077637) (lf 8191075029336124031002) (lf 15638077637) (lf 15638077637)) (lf 61029808136231) (lf 3408241))) (node (node (node (lf 581639) (lf 1026926277217255488) (lf 581639) (lf 581639)) (node (lf 33538393350181) (lf 1035947768177016922) (lf 33538393350181) (lf 33538393350181)) (node (lf 1712209) (lf 7453376415266868084784) (lf 1712209) (lf 1712209)) (lf 974951)) (node (node (lf 3288473613) (lf 864785690750451736) (lf 3288473613) (lf 3288473613)) (node (lf 12819308711) (lf 7969786148149640167432) (lf 12819308711) (lf 12819308711)) (lf 16711950553) (lf 3326231)) (node (node (lf 10671595675) (lf 9150503880653881835548) (lf 10671595675) (lf 10671595675)) (node (lf 14161633475) (lf 1044953870201716748) (lf 14161633475) (lf 14161633475)) (lf 123710025212113) (lf 3457357)) (node (node (lf 106113677910173) (lf 9150503900445091135552) (lf 106113677910173) (lf 106113677910173)) (node (lf 58829979623499) (lf 828759099197227040) (lf 58829979623499) (lf 58829979623499)) (lf 1071983720075411622) (lf 3219847)))) (node (node (node (node (lf 286731) (lf 105557411430411) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 9150620994035402981440) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 1044926384021225508) (lf 44535388872717) (lf 44535388872717)) (lf 7315693645)) (node (node (lf 80999653353768227677749252) (lf 1008922874092453972) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 101166881873968) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569923) (lf 1071967774337515594) (lf 14698569923) (lf 14698569923)) (lf 2105565)) (node (node (lf 1812111379) (lf 1035940071326973976) (lf 1812111379) (lf 1812111379)) (node (lf 1423172670715166748) (lf 7674512144379207122956) (lf 1423172670715166748) (lf 1423172670715166748)) (lf 990912328639266970) (lf 3260711)) (node (node (lf 85837127663781805736230924) (lf 9150620974244193681436) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15369543813) (lf 1044949472692011028) (lf 15369543813) (lf 15369543813)) (lf 7181475939) (lf 3490139))) (node (node (node (lf 1335443) (lf 774704900767711243) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 9150593979034708475980) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886822541) (lf 882806693175001126) (lf 130305886822541) (lf 130305886822541)) (lf 7449960495)) (node (node (lf 7527046286980976582794) (lf 1117012562409111563) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745452199) (lf 7969669054559328321544) (lf 11745452199) (lf 11745452199)) (node (lf 990910679573102740) (lf 1071984269562069086) (lf 990910679573102740) (lf 990910679573102740)) (lf 3318163)) (node (node (lf 10537312389) (lf 1035953265466703896) (lf 10537312389) (lf 10537312389)) (node (lf 1441187619047702560) (lf 8781343810401557757964) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 15101305045) (lf 3162431)) (node (node (lf 4228128799) (lf 9150503889449974857772) (lf 4228128799) (lf 4228128799)) (node (lf 1892551) (lf 1044931880639922198) (lf 1892551) (lf 1892551)) (lf 128108474425541) (lf 3539301))) (node (node (node (lf 13221568645) (lf 94565113888779) (lf 13221568645) (lf 13221568645)) (node (lf 10994466657705893576714) (lf 8486529211176512684116) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449731143) (lf 127555698245674) (lf 7449731143) (lf 7449731143)) (lf 958547)) (node (node (lf 1433739) (lf 1117019160485757030) (lf 1433739) (lf 1433739)) (node (lf 4362477585) (lf 1044925282630533128) (lf 4362477585) (lf 4362477585)) (lf 1777753) (lf 3211535)) (node (node (lf 48930482233367) (lf 8043645193033766928412) (lf 48930482233367) (lf 48930482233367)) (node (lf 1153027619828400288) (lf 909828289194442764) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 14967070927) (lf 3342661)) (node (node (lf 14966579351) (lf 8486529189186280128556) (lf 14966579351) (lf 14966579351)) (node (lf 15637979273) (lf 7453250302382673575962) (lf 15637979273) (lf 15637979273)) (lf 128108608643271) (lf 3506545))) (node (node (node (lf 1630343) (lf 1035933474257109003) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651596) (lf 1026943867457142880) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 123709085573325) (lf 8781541988576371720240) (lf 123709085573325) (lf 123709085573325)) (lf 1693419988264583256)) (node (node (lf 5435957257) (lf 1026915279751708696) (lf 5435957257) (lf 5435957257)) (node (lf 12752191654) (lf 127555697967112) (lf 12752191654) (lf 12752191654)) (lf 16711885013) (lf 3244315)) (node (node (lf 14698127515) (lf 8486457122796149047324) (lf 14698127515) (lf 14698127515)) (node (lf 55531042086981) (lf 6124994653782087483412) (lf 55531042086981) (lf 55531042086981)) (lf 123710025113761) (lf 3244369)) (node (node (lf 123705863938193) (lf 8486457142587358347328) (lf 123705863938193) (lf 123705863938193)) (node (lf 113813212455107) (lf 127555698163744) (lf 113813212455107) (lf 113813212455107)) (lf 16712016101) (lf 3441021)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119852807421963) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 8412670172889455689804) (lf 15235113123) (lf 15235113123)) (node (lf 100344827939107644646129676) (lf 7969786163542802956324) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 15906676909)) (node (node (lf 95117487743109) (lf 1117009263874179083) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228259887) (lf 6124949611188743929864) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726248130400632900) (lf 130857454469230) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 210014640652382)) (node (node (lf 14161191059) (lf 1026937269984591896) (lf 14161191059) (lf 14161191059)) (node (lf 12953575599) (lf 8781316788803793485836) (lf 12953575599) (lf 12953575599)) (lf 6241869901) (lf 3424553)) (node (node (lf 121506572230805) (lf 8043645201829859950636) (lf 121506572230805) (lf 121506572230805)) (node (lf 125908377182341) (lf 7969714098252183502870) (lf 125908377182341) (lf 125908377182341)) (lf 15504023779) (lf 3277151))) (node (node (node (lf 872488965) (lf 981870486713761803) (lf 872488965) (lf 872488965)) (node (lf 11745419427) (lf 1035940071595622476) (lf 11745419427) (lf 11745419427)) (node (lf 8707854109071898132620) (lf 972878685722574886) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 131407076245678)) (node (node (lf 647185) (lf 1035951066443415563) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 6493947543058389352456) (lf 16040452263) (lf 16040452263)) (lf 14967054535) (lf 3383707)) (node (node (lf 954848892909928580) (lf 1117019159478976536) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691389089) (lf 1044925282898968588) (lf 106115691389089) (lf 106115691389089)) (lf 14832803997) (lf 3350935)) (node (node (lf 6375596059) (lf 8486457131592242069548) (lf 6375596059) (lf 6375596059)) (node (lf 13356277897) (lf 7453367393773962166294) (lf 13356277897) (lf 13356277897)) (lf 128108474179749) (lf 3359083))) (node (node (node (lf 11074183301) (lf 918839882200645643) (lf 11074183301) (lf 11074183301)) (node (lf 11611234467) (lf 9150621005030519259220) (lf 11611234467) (lf 11611234467)) (node (lf 14966989007) (lf 909828291610361904) (lf 14966989007) (lf 14966989007)) (lf 13651122103079349665842)) (node (node (lf 1695879) (lf 136347495776267) (lf 1695879) (lf 1695879)) (node (lf 105564995961004) (lf 7674593206973476683784) (lf 105564995961004) (lf 105564995961004)) (lf 66526963769369) (lf 3326223)) (node (node (lf 48929945329673) (lf 864776897476165660) (lf 48929945329673) (lf 48929945329673)) (node (lf 5033746499) (lf 7453376395475658784780) (lf 5033746499) (lf 5033746499)) (lf 53332690018385) (lf 3260743)) (node (node (lf 35736342732825) (lf 9150620983040286703660) (lf 35736342732825) (lf 35736342732825)) (node (lf 15638143113) (lf 6125057710773940551712) (lf 15638143113) (lf 15638143113)) (lf 128108608413863) (lf 3375481))) (node (node (node (lf 79174032212100) (lf 1116998268757737483) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390292621) (lf 1117015860944126048) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556881) (lf 1044953872617635888) (lf 123709085556881) (lf 123709085556881)) (lf 141303956054201)) (node (node (lf 9731940489) (lf 918839882200645656) (lf 9731940489) (lf 9731940489)) (node (lf 1581241) (lf 5534689831825006821388) (lf 1581241) (lf 1581241)) (lf 52232909840411) (lf 3440925)) (node (node (lf 8043492070650799079562) (lf 8412697168098940895260) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11953940565910645915652) (lf 7969714097152671875092) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 141302345441489) (lf 3391829)) (node (node (lf 1008894837821505680) (lf 8412697187890150195264) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8043708269824413548682) (lf 8781532972581023940640) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 13355938164705535475754) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 125353386082328) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 8265123241897275113548) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912724082829) (lf 1071984265669754916) (lf 114912724082829) (lf 114912724082829)) (lf 7449960551)) (node (node (lf 112711552868493) (lf 1026940568519524359) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468971) (lf 6124985639985762959368) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400518164) (lf 7674755370644922777670) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 17249018081)) (node (node (lf 1220629) (lf 1008926169741606936) (lf 1220629) (lf 1220629)) (node (lf 1564847) (lf 7674521151578461880332) (lf 1564847) (lf 1564847)) (lf 6510321693) (lf 3195179)) (node (node (lf 121506572181645) (lf 864785693569187884) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736546106338197510) (lf 6125057705276382412822) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 15504007331) (lf 3490145))) (node (node (node (lf 1409392645) (lf 85769020735499) (lf 1409392645) (lf 1409392645)) (node (lf 2617548809) (lf 8412697198885266473044) (lf 2617548809) (lf 2617548809)) (node (lf 5436465227) (lf 1044939578295173158) (lf 5436465227) (lf 5436465227)) (lf 7449747505)) (node (node (lf 647199) (lf 1117015860944044043) (lf 647199) (lf 647199)) (node (lf 4362477615) (lf 7969714090555602108424) (lf 4362477615) (lf 4362477615)) (lf 14967005335) (lf 3260681)) (node (node (lf 1252017190694215686) (lf 8043555121041219354652) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 141300197744801) (lf 7453250294686092181516) (lf 141300197744801) (lf 141300197744801)) (lf 6376087631) (lf 3473729)) (node (node (lf 10805829787) (lf 8412697176895033917484) (lf 10805829787) (lf 10805829787)) (node (lf 15638143175) (lf 7674755344256643710998) (lf 15638143175) (lf 15638143175)) (lf 1044961022799544484) (lf 3506539))) (node (node (node (lf 1105927) (lf 981890277923356683) (lf 1105927) (lf 1105927)) (node (lf 26941055131685) (lf 9150593986731289870426) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 1071957878195994672) (lf 16040714443) (lf 16040714443)) (lf 958565)) (node (node (lf 7600842271574581133446) (lf 1026906483658555416) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12416491669) (lf 8781397851398063046664) (lf 12416491669) (lf 12416491669)) (lf 15101272277) (lf 3211543)) (node (node (lf 1269787) (lf 8265060165114212745244) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 7969903243938975268876) (lf 15235326147) (lf 15235326147)) (lf 12986944728738600517712) (lf 3195211)) (node (node (lf 53330676293657) (lf 8265060184905422045248) (lf 53330676293657) (lf 53330676293657)) (node (lf 1044953874094915720) (lf 6494001599448057430048) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 1071984270166999238) (lf 3473785))) (node (node (node (lf 352267) (lf 1008918476045942860) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 1117019159479009382) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 891820490707484740) (lf 6107603027) (lf 6107603027)) (lf 140754200232120)) (node (node (lf 10805715081) (lf 1026926274868150296) (lf 10805715081) (lf 10805715081)) (node (lf 12819194011) (lf 6124985642184786214924) (lf 12819194011) (lf 12819194011)) (lf 12765561280206010400794) (lf 3178785)) (node (node (lf 33537319477275) (lf 8412724189696705167388) (lf 33537319477275) (lf 33537319477275)) (node (lf 117111747289283) (lf 7969786154746709934100) (lf 117111747289283) (lf 117111747289283)) (lf 9445746397716005191888) (lf 3178841)) (node (node (lf 1008911880453062800) (lf 8412724209487914467392) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 981897982089117834) (lf 8781559994178788212768) (lf 981897982089117834) (lf 981897982089117834)) (lf 1941613) (lf 3473791))))) (node (node (node (node (node (lf 548869) (lf 85763786211339) (lf 548869) (lf 548869)) (node (lf 3422871587) (lf 1026926275271098432) (lf 3422871587) (lf 3422871587)) (node (lf 42336231399437) (lf 828753601907441700) (lf 42336231399437) (lf 42336231399437)) (lf 893029)) (node (node (lf 1663115) (lf 981901276059746388) (lf 1663115) (lf 1663115)) (node (lf 1062946280693907620) (lf 1071941381562155034) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1794259) (lf 127556637884486) (lf 1794259) (lf 1794259)) (lf 761917)) (node (node (lf 14027202705) (lf 981896874993221656) (lf 14027202705) (lf 14027202705)) (node (lf 4362575917) (lf 7231790286609372577804) (lf 4362575917) (lf 4362575917)) (lf 999920078253867210) (lf 3227941)) (node (node (lf 85837127663781805736280084) (lf 1026906484061798428) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13758931077) (lf 7674737328758622568468) (lf 13758931077) (lf 13758931077)) (lf 9445746396616225063072) (lf 3391835))) (node (node (node (lf 1204363) (lf 136348502523928) (lf 1204363) (lf 1204363)) (node (lf 15369347237) (lf 8412724216084984234060) (lf 15369347237) (lf 15369347237)) (node (lf 114912724033677) (lf 1044931881713664038) (lf 114912724033677) (lf 114912724033677)) (lf 909359)) (node (node (lf 6346382602072256233604) (lf 119856096428122) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 6051207670890045292552) (lf 11879702695) (lf 11879702695)) (node (lf 990910679573217428) (lf 1044953874765119568) (lf 990910679573217428) (lf 990910679573217428)) (lf 3227907)) (node (node (lf 10537312403) (lf 1035951066443415576) (lf 10537312403) (lf 10537312403)) (node (lf 35738356162593) (lf 7453178237092054122508) (lf 35738356162593) (lf 35738356162593)) (lf 14832853205) (lf 3506477)) (node (node (lf 1302559) (lf 8412634126500250615852) (lf 1302559) (lf 1302559)) (node (lf 15503777987) (lf 7969741119849947774998) (lf 15503777987) (lf 15503777987)) (lf 13134604257418382426148) (lf 3424613))) (node (node (node (lf 9463472261) (lf 981879282806915083) (lf 9463472261) (lf 9463472261)) (node (lf 162730942447624) (lf 8486511196778003169364) (lf 162730942447624) (lf 162730942447624)) (node (lf 6375989323) (lf 828759099868315690) (lf 6375989323) (lf 6375989323)) (lf 202317387923504)) (node (node (lf 1433745) (lf 1117018061242564708) (lf 1433745) (lf 1433745)) (node (lf 4362477585) (lf 828752500516749320) (lf 4362477585) (lf 4362477585)) (lf 118761350283414) (lf 3260685)) (node (node (lf 13745439023113) (lf 9150359765465805717532) (lf 13745439023113) (lf 13745439023113)) (node (lf 1153027620231119024) (lf 7010555458514021908492) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 123710025195679) (lf 3195205)) (node (node (lf 12819095707) (lf 8486511174787770613804) (lf 12819095707) (lf 12819095707)) (node (lf 14027366537) (lf 1044923084815204378) (lf 14027366537) (lf 14027366537)) (lf 13208400242012121219142) (lf 3441009))) (node (node (node (lf 1122439) (lf 1026926274868150283) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 9150621008329054142554) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223437) (lf 7674737344151785357360) (lf 6510223437) (lf 6510223437)) (lf 2039929)) (node (node (lf 5435957261) (lf 954857684640038936) (lf 5435957261) (lf 5435957261)) (node (lf 12819308695) (lf 1044931879700398088) (lf 12819308695) (lf 12819308695)) (lf 2040025) (lf 3490073)) (node (node (lf 120407194837147) (lf 8043735265026314502172) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235375299) (lf 1071984264059142156) (lf 15235375299) (lf 15235375299)) (lf 123710025179345) (lf 3490125)) (node (node (lf 123705863954589) (lf 8043735284817523802176) (lf 123705863954589) (lf 123705863954589)) (node (lf 58829979607107) (lf 7305703374689027883040) (lf 58829979607107) (lf 58829979607107)) (lf 136904835916005) (lf 3375485)))) (node (node (node (node (lf 548875) (lf 112155286503435) (lf 548875) (lf 548875)) (node (lf 15235063971) (lf 1116998268758081600) (lf 15235063971) (lf 15235063971)) (node (lf 51132727140365) (lf 1044928583044513828) (lf 51132727140365) (lf 51132727140365)) (lf 7315693613)) (node (node (lf 81000833945388945089052676) (lf 1035944469373550603) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 1071953476190060592) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 127557308973136) (lf 14698569875) (lf 14698569875)) (lf 1941725)) (node (node (lf 1812127763) (lf 112157300195352) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 7969660049559096819724) (lf 1564735) (lf 1564735)) (lf 1810525) (lf 3309863)) (node (node (lf 88521223397525) (lf 1116978477548781596) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377247941) (lf 1044953870738587668) (lf 125908377247941) (lf 125908377247941)) (lf 6778806339) (lf 3539291))) (node (node (node (lf 1597587) (lf 864776894657298443) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 8486529206778466173004) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132676) (lf 891813892429758502) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7449927759)) (node (node (lf 7527046286980775231620) (lf 1117012563684425818) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226795) (lf 1044917586049024008) (lf 12819226795) (lf 12819226795)) (lf 14967054547) (lf 3350935)) (node (node (lf 117108525670533) (lf 125351439925272) (lf 117108525670533) (lf 117108525670533)) (node (lf 1441187619047604256) (lf 6272613637970259607564) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 15101305037) (lf 3244351)) (node (node (lf 6375612447) (lf 8043735273822407524396) (lf 6375612447) (lf 6375612447)) (node (lf 14027382981) (lf 8781442895090918227990) (lf 14027382981) (lf 14027382981)) (lf 128108474425509) (lf 3359079))) (node (node (node (lf 10000375941) (lf 1116987274648551468) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 1026937270387376212) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 1071957877793341482) (lf 7449862223) (lf 7449862223)) (lf 974947)) (node (node (lf 1695883) (lf 1117019159478976523) (lf 1695883) (lf 1695883)) (node (lf 106114751783085) (lf 6494001586253917896712) (lf 106114751783085) (lf 106114751783085)) (lf 66526963769429) (lf 3244303)) (node (node (lf 48929945346057) (lf 8265006121918684200988) (lf 48929945346057) (lf 48929945346057)) (node (lf 1597507) (lf 936849886958714892) (lf 1597507) (lf 1597507)) (lf 14967070879) (lf 3162439)) (node (node (lf 14966841503) (lf 1026915280154820652) (lf 14966841503) (lf 14966841503)) (node (lf 15638143185) (lf 828759098794573850) (lf 15638143185) (lf 15638143185)) (lf 128108608643239) (lf 3539313))) (node (node (node (lf 1122313) (lf 105562176831552) (lf 1122313) (lf 1122313)) (node (lf 90673421238057828838834188) (lf 9150612004428334268512) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15101206735) (lf 7969903263730184568880) (lf 15101206735) (lf 15101206735)) (lf 206716307144792)) (node (node (lf 3288604689) (lf 1035922479140667416) (lf 3288604689) (lf 3288604689)) (node (lf 12752191638) (lf 1044953869933281288) (lf 12752191638) (lf 12752191638)) (lf 16711950553) (lf 3326235)) (node (node (lf 10671579283) (lf 954848890023739420) (lf 10671579283) (lf 10671579283)) (node (lf 55531042021381) (lf 6493929535256949604372) (lf 55531042021381) (lf 55531042021381)) (lf 141302345490593) (lf 3260753)) (node (node (lf 123708011454621) (lf 954868681233039424) (lf 123708011454621) (lf 123708011454621)) (node (lf 120410416455883) (lf 1071957877122252832) (lf 120410416455883) (lf 120410416455883)) (lf 136355080093924) (lf 3473789)))) (node (node (node (node (lf 1106053) (lf 119856096296984) (lf 1106053) (lf 1106053)) (node (lf 1017906985415508131) (lf 8486457149184428113996) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 114912724082885) (lf 1044931881579446308) (lf 114912724082885) (lf 114912724082885)) (lf 15906480301)) (node (node (lf 112709673787525) (lf 1008926172358901850) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449485359) (lf 5534689829625983565832) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400632852) (lf 1044943977952362558) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 210014640652350)) (node (node (lf 10403111059) (lf 1035944469373550616) (lf 10403111059) (lf 10403111059)) (node (lf 12953575583) (lf 6272568601973985820684) (lf 12953575583) (lf 12953575583)) (lf 6241869853) (lf 3457321)) (node (node (lf 88521223348365) (lf 8265006130714777223212) (lf 88521223348365) (lf 88521223348365)) (node (lf 8412670172895966150788) (lf 8191075027137100775446) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15369789635) (lf 3318163))) (node (node (node (lf 1409359877) (lf 1008892084880637963) (lf 1409359877) (lf 1409359877)) (node (lf 15503515811) (lf 9150621000632472748108) (lf 15503515811) (lf 15503515811)) (node (lf 8707854107422429315212) (lf 999900283486847014) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040706222)) (node (node (lf 385035) (lf 123154362876000) (lf 385035) (lf 385035)) (node (lf 16040583343) (lf 6051252706886319079432) (lf 16040583343) (lf 16040583343)) (lf 14967054487) (lf 3178761)) (node (node (lf 1237015) (lf 136347495776280) (lf 1237015) (lf 1237015)) (node (lf 141300197744825) (lf 828753600296828940) (lf 141300197744825) (lf 141300197744825)) (lf 14832738461) (lf 3375425)) (node (node (lf 4228112407) (lf 954857686116761644) (lf 4228112407) (lf 4228112407)) (node (lf 14564335815) (lf 7674728322658879438870) (lf 14564335815) (lf 14564335815)) (lf 130307497435301) (lf 3391851))) (node (node (node (lf 13221666949) (lf 954868679756480519) (lf 13221666949) (lf 13221666949)) (node (lf 11745452195) (lf 1117009263874359380) (lf 11745452195) (lf 11745452195)) (node (lf 16040730831) (lf 936849889374634032) (lf 16040730831) (lf 16040730831)) (lf 1859795)) (node (node (lf 1433759) (lf 136348770959466) (lf 1433759) (lf 1433759)) (node (lf 97318457409680) (lf 7969741112153366380552) (lf 97318457409680) (lf 97318457409680)) (lf 1549291054346960920) (lf 3195157)) (node (node (lf 48930482233353) (lf 9150449837458353291292) (lf 48930482233353) (lf 48930482233353)) (node (lf 13356277955) (lf 7674737324360576057356) (lf 13356277955) (lf 13356277955)) (lf 53332690018337) (lf 3293511)) (node (node (lf 53328528777241) (lf 1116987273641803820) (lf 53328528777241) (lf 53328528777241)) (node (lf 1044953874766020804) (lf 6493992592248802672672) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 131407143526567) (lf 3408249))) (node (node (node (lf 1138699) (lf 981896874993221643) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 1035953265735155812) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206673) (lf 8781623053369664536624) (lf 15101206673) (lf 15101206673)) (lf 136904835801273)) (node (node (lf 10805715085) (lf 954868679756480536) (lf 10805715085) (lf 10805715085)) (node (lf 2039993) (lf 5682263784414951669772) (lf 2039993) (lf 2039993)) (lf 12765570287955625001034) (lf 3473693)) (node (node (lf 1286173) (lf 8486484144393913319452) (lf 1286173) (lf 1286173)) (node (lf 13758931139) (lf 1044923084412551188) (lf 13758931139) (lf 13758931139)) (lf 123709622460577) (lf 3424597)) (node (node (lf 1008911880453079196) (lf 8486484164185122619456) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 927853687049044106) (lf 7674737335355692335136) (lf 927853687049044106) (lf 927853687049044106)) (lf 13355938164705535279146) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 126452897726488) (lf 1597573) (lf 1597573)) (node (lf 11611185315) (lf 8412697194487219961932) (lf 11611185315) (lf 11611185315)) (node (lf 130305886871749) (lf 828755801064947750) (lf 130305886871749) (lf 130305886871749)) (lf 909419)) (node (node (lf 95118293049477) (lf 1026940570868416602) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 6493920521460625080328) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 1044946177512521798) (lf 117112149942421) (lf 117112149942421)) (lf 17249018049)) (node (node (lf 46730922074131) (lf 1026940568519524376) (lf 46730922074131) (lf 46730922074131)) (node (lf 1564831) (lf 1044917586317459468) (lf 1564831) (lf 1564831)) (lf 6241820749) (lf 3309867)) (node (node (lf 990879889489084564) (lf 9150449846254446313516) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1468229558381068294) (lf 6493992586751244533782) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 1035953273856082082) (lf 3514795))) (node (node (node (lf 2483134469) (lf 1116978477548142603) (lf 2483134469) (lf 2483134469)) (node (lf 3288653833) (lf 8486484175180238897236) (lf 3288653833) (lf 3288653833)) (node (lf 5436465223) (lf 1044946175365038118) (lf 5436465223) (lf 5436465223)) (lf 202317522370640)) (node (node (lf 81605370723245044590002182) (lf 1035953265466703883) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 401455) (lf 1044923083607244808) (lf 401455) (lf 401455)) (lf 14161600663) (lf 3326217)) (node (node (lf 1252017190627065862) (lf 8264916049926136627228) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 106115288670369) (lf 7969759128750899150860) (lf 106115288670369) (lf 106115288670369)) (lf 6376087583) (lf 3506497)) (node (node (lf 10805829783) (lf 8486484153190006341676) (lf 10805829783) (lf 10805829783)) (node (lf 14564253833) (lf 1044949472826228758) (lf 14564253833) (lf 14564253833)) (lf 1062975421309026468) (lf 3539307))) (node (node (node (lf 73735) (lf 1008911878707740736) (lf 73735) (lf 73735)) (node (lf 33538393350187) (lf 8486529214475047567450) (lf 33538393350187) (lf 33538393350187)) (node (lf 14966972615) (lf 1044939578966261808) (lf 14966972615) (lf 14966972615)) (lf 958549)) (node (node (lf 1187857) (lf 1035913683047514136) (lf 1187857) (lf 1187857)) (node (lf 1507492) (lf 828759097586614280) (lf 1507492) (lf 1507492)) (lf 1777877) (lf 3227927)) (node (node (lf 10404098780955983101962) (lf 8412634117704157593628) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 13624729795) (lf 8191264172823892541452) (lf 13624729795) (lf 13624729795)) (lf 12986944728738600517664) (lf 3342667)) (node (node (lf 87045020344130017658339344) (lf 8412634137495366893632) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1044953874766020744) (lf 828753601639006240) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 1071984270166999206) (lf 3506553))) (node (node (node (lf 614411) (lf 1035940071326973963) (lf 614411) (lf 614411)) (node (lf 130304007577765) (lf 720652914045222924) (lf 130304007577765) (lf 130304007577765)) (node (lf 1745107) (lf 909834889216999492) (lf 1745107) (lf 1745107)) (lf 136904768684216)) (node (node (lf 11879456905) (lf 1035933474257109016) (lf 11879456905) (lf 11879456905)) (node (lf 1556650) (lf 6272559594774731063308) (lf 1556650) (lf 1556650)) (lf 122610379350171) (lf 3211553)) (node (node (lf 18143888187405) (lf 8486511165991677591580) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311491) (lf 1044931880505704468) (lf 125907840311491) (lf 125907840311491)) (lf 8302034753247350751392) (lf 3227993)) (node (node (lf 1335331) (lf 8486511185782886891584) (lf 1335331) (lf 1335331)) (node (lf 1679437) (lf 1044949473497317408) (lf 1679437) (lf 1679437)) (lf 893035) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p31050 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32d20bac08302e938de15b8d9c9c6b055c0f0415f80f604340bc815e9c671a8c34847258f961c92718c6a1198d38be30b82869c5b139c33c4e2b8d423322714c617085d389e36f872e9c4b1544711c4870a191cce3cb8732868f1a341a3475f8e6a1d7a374c7e30dd1388603c80e504ce00fc04641398216051409c4e1f805e0e5a70ec0830392382270dc04905c538661df85dc9c2f129c1cb4e15837e0372709c20b045938461d684c68da30ac431d40bf8da202fa6c9c04700ce364a707c04b19e538360258d129c17041c22980dc9c13041c703c45501b9381607f80758046007403a4d859b0a0242701c2ab05b11b663e086d89c0301f43544dff8e9e1ada6fec05f00fe1abc6f446cd817e1d4c3664dfb9b82078a65dc65b197537e608386ce8ebb1d443a9c7e50eb91b3e04282a501b90fe604383f88d9702fc36586cf0fc61f4c35b875300e2001c1cd43fd810e0ff26fbc06b054e03726facd9703c537be0d9807b1bdd37ce06d82d68f6f1edc3f58df18ff21a526f7c10f0d5137b606482d89bcf379c1fe4deb806a02426f4c43d00be35d21cec05f0739379e01280dc9bcb0ac431b46d58daa02fa09dc05f029604ea6f1c0c501ae0b5a6f0c6bb0ed9377e36580be9ba7374c05f4ddd826212aa6edc0d901ae18da6ecc0d901ae375e2e9863a9bab017c0a5813c9ba71b44398c7c10e61374606280d705b1373e12d82d29b9b1b7c3764d6b802a02fc6b586a48e3f1e5c38f47498fa61d223acc7350eb136166c280be9adb02fc6b6815e99cf02fc2348ce70d951cee39d83309b971aec362424d80fa09326e4c2430e2e1f726e3c103067e36ea6d7c65b1b5d37161838dc385820cc26e0c6df0e01355e03380491aad36a60338da89b7f040c16c4dbd8ee21cd43644dbb854e0b626c5c08101f209f46c5473b8fb21cea6dcc21905c536de3358db58d121f5c3f587e88e2f1f2c38b4d5f817e357c0384db3818a03446b94db1875a132a336c65b08fa134c289866c8d671acc3bd4daf8cc219aa3c3c7eb0f0d36b6164832a8fb31f6c3ec46d38da602fa6d5c11d05c11dd63f587749b5303fc6b94da789ba129a6d2c1ef0695357607b8d5c9b4700b400d822d05c5368622b86369b3f012c3864d9d88ae03726c1c0f51b05366e15b86368e1b019c03a80c90c6d18be03186d10e1a02fc31782328e371f8c38d4d99840a1714119470b8fa61c2a6cbc7010d771f4c35d4d9580c204ea6c9c0f500e91aa603086a89b2304142bb81fa8d871f943614d8f8fea1a6266bc65b1a861fd63448cd70fe9363665b87a29b17014405347098e121c763f2871c9b1307bc1a64d878c3e274a6c2c6cb0fc61b026c1c081008e029a6c0c0470092068a357c759017e1abc36a4d7f8d9e02fa6bec3511af702fc1ce86cf1af31f4c3a9470f8e1e1e5c3ab4d77832e07ca6bac355074535ce02480749ae3021c22880dc9adf35bc05f46df8fa61b7a6b7c6df0fa61b3a354c0bf0d9e1aa436f813e9abb02040cb8d5c8db71f8c36d4d5f9abe1ada375c7e50dd51d3e3f1874e9adb1bac6b5c7e50d9935a637e81e09acf02fc36786a90dbe04ea370c6e10f821c326b2c6db0fc61ada36bc6ff0fca1b5a67ec08719f91ab6356870e9ac71fe46b0c7eb0f6d357e3f186ca9abb013c0534d5b80d60acc10582389ab31ff43e4c6410d631ac43e44cb98cc21a5c65c86689aaf03f403a4d5588ca10ba65dc6611975354e1c18d518a6612926a7c4e10cf935361098658859b14dc1664d4b8bd619e2336c4970ef619b4359c6b30fbd352628e81d70abd351e04d84389a8b198c33446b58faa1ad43fa8d438cc21a62698c6890ac234c43f44d4185ee19f269fc69f05f219f269eccff006534ee1068051045934e623f84e11a6f04c42534d358aba34ce3ba8d318fd61e62697c5290d2134b617b82e08eef1f6c3bb47858f0a1fdc37846e78d661b9a695c055045934a63b98d278fee1e12692c1ef0b0d348e32c8d21805a00bc2cf4d1f8a6e026c0f681a0859b07ac04d81a083b70b340ed83309a3b0ab412c4d1b8d2a18fc3fa87f70f8534663ec87db0f35345e10683049a2b0c041828085041a0abc12c4d1380ce03fc03a4d118d1a14b40fb81f503820d1a2b9c35f0ae5343e043845906be0ff2686c0c501921542396c7e30e59342e06480d903e934260038005000210fc1cd813b1a0f1d54682c7c10dc1340e06780d50065340634487a70fb61fb267fc20f0cb133f622d83fc99f7118c06e4cf98a5e10d267bc65709891a0634f868099eb14ec2b04cf381fa33c603380748f231f8c3c84cef822204d20fec52f087107de0fe80c503ed33b630b869099d7040c19f82d899d311a43a78ce78fc61da2672c2ab0c7115ce043845907e915ae2bd85730d2115962b585650d21337e043835919bd338e0e1856d19c311542a84cdf882e11441fa4cdd8d120cac3f487eb0e71336e11582230065336629b869099af1fdc3f34cd58c060f942fb4cd38cb619ac2d38cd18fae1e963f587a4999f14543088ccd84d2332e34487250f961fba664c617198f14bc3484cc5838a071c1774cc38a2a0f9427e4cc18a2213e265fc46f08ee037265ec65b0cc2179430d8cbb8cd61a5c65cc7d5196f1fdc3fa4cb5823205d2659c483090a00ca658c60b058a191a657c2c50c1609a2334c65b0cd1) (ReplayFast.packedGroup 6 0x3c1e3458ee50f3622d4292866100fe01f4465861f1dea1ee43d98d610fb21ff43e286951e0b14e431f866908ca13342be4f0390763c06098888e9df7232c77ac61f0bed3b962ff88ca9dc30c3c76fc16d06013abe35081ef06911e6e77a888f099e04743cd811d1dc23bd444784cf1df63bbc451807f00fa157429c8ee50fae1bcc3ba8d61092e194c757807b00f23b7a772cef51dca223a77fc6f90fd13bf63cb87609df73bbc24388a29df31e642ae4ef59dea04c441d8ef783ae208277acee10cc2208426a85631de334643344ee19dc213544104ee19dc2223c33086690fae1f7c3ce8ef71de23bd277bcee1111e1bcc08e807b00f215640c28ef5826220ea779c53b09f53bae03d807f08f6120427e88a29dc3047403f807d099e3b843cc87751ac2125c32988cb0c3e17ea770c11d099e3bbc4518ee10ab23bac41d8ef19a922082777c07b00fe3ab423e87891ddb1ddc24b4eaf8d0a3aba775c559099e19840b68ee98cd219843ea8cb70d323b9e18783009dc3133c770855e9dbf062c76f4ee5899e19ba770c53b1146133c3308ee11dc71f5c3344ee1890e14e408e807b00f21bcc0c28edf90763b762958edb82da14223cdc7990f361dd43ec84970ca219a2209c4670c12104a76cc36b0b493b5e09784aa9dab16642cb80329d6f147475b4ed38f2e1f42768c4650ab93ab62898eac9d9f07b40f380dc9d9b13343344ecb82620b8a764c2c504d93b1e183886c9d8b01ec03f850f0a4a14b44518ead111d36d66da86689d87083412c4ec18c26232c75f88be9d7301fc03c8eb89d7f01fc03e8eb29d7b17f403f807900fa1a1c28d887f0c2e184c42588cb117e16342fc87bf0e52086c1374ebb8fb21ee275cc46708253ade03d8079061207640c44eb58fb219a2759c58d0bf13ac635086909d5f17e44654ead88fa13f2755c7650ded3aa604080f701b93a9e294850c9d4b014c0544ea387f20ff41ac81fc9d431b0c3a84b47852e0a8c5a34e078386041470347db80c21f6c683813e827300f403080e31d4204e436d86c09d4305fc0464e9f852a0c9c1884e9d852a0c9c74dc6d30e660c4274cc0e5080e01040484e9781ca3a5620380410fd93a4e29881a49d2300ec1d18e8f9bfe01c25aacb610b8a2d52023c04701513a3615584570c693a2e2a684870a0d3a2630b84368a07140c65a45858192031c31b457f8b0a1a342bf46ff811a1bfc0f04e87836e3652742c4870a4a150c2834e8381ce010420680909d0306fc19c81fa9cff041c16b4e7d8b3e196273dc33f1aba09f416f4e798102068a1b0c36306c219622b5cd5d032e013c140856a9adb01f414d8d6c8ad710a42b58e7503ed39de15483331cdd39d61a286909ce711fc252442b850210aa738c3410d2139be08382d89cdb040c19c82d89cd711043ad4e6981f20b62733c035081a39960388e639b96023a730c01919e1397e15582d29c2b01a470a4e5d81ae07ca72dc3391cb30aa46df4e578a661a4272ac33305520b62729c31701b9394615481cf1c1133ee0e78cfa9c9f137c23f8d529c9b156c2344e4b86a20e6a71bc1cb00d238da37fc6c30dfd392628f86889c8f118c71c4cfb856e33ea722cde108d1390e28a8cdc9c8310340474e3f820233c271ec55b03c138ee1418690885303ec0ce84290151370667f822c9ad3155c0f08dc11b29124e3ad8d688247124c0914e39856e18e2705cd951b9a05826fec04b19e137be1a883a29bd715ac0fd442b885602aa6efc7410d113666303879e9b0b1da42344d758c2633626b9c0fb084e02aa688c6890e820cb2657c35d06b619623fbc051050610b405547f3836a1d6a3f8c04919e11fbe087813e8e1f1c3c1d147ed80f23612317c2a10c5d1fae2228dfc8fcf03b423447e5853e37ba3f1c0651b311f6e2238d748fa714d46884139835604e23e5c06d1c1504ee0d5813a873b10fc1ce47c180f237aa038c05f00e116a632e85a8812301e4048424f80fa093a0b0c07b02c1058e03d8162873f01941cf408d80f202321f5c07f07d50e6e032839a874701941d143a180ca0e82119c063046504fe030813e827b018409e43e980fe0fa2047c079011d024e03c80928933197c24c449d8cbe127224dc65f0935125e32f84968cd7196c335466f8cb619ba24ac65f09291eee1838cae8b5719742d545a58cba16922d3c65d0b4d1ed60348d728f631f6c3d847158fb61c523d3c7db0f4d1e7e3f587e68ec71fac3b147238fd61c8a379c7eb0de51a9e3e986a68eff1f4c3bf47078fa61c1a3adc7e31bbd1d0e3f1875a8e831d0c3a047298e861ca238cc7430e311bee3a186fa8f3b1e7c3ce478d8f3e1e323bdc79f0ef51d9e3cf87668df31e7c37c47b38f961eea3d7c7cb0f651d963e587648f531f2c3d446558fee19523cbc7f70f691e0e3fb87ae8e6b1cd43c147718e6a1dc23a6c7350e990c363cb830c8f2b1f043ca47818f821e02381c7c10e051a963f286a48e8f1f943a346898fe61a223f4c7f10d111f9e3f486888fa31f9c344472b8fde1a22355c7ed0d1119563e88654861b1cac18640158d560052353c6a700291a96352801482bf06a40af4d398a6a34e268ec0851a390fd604383f4815f020405740ab810202aa1fbc08707ed0fee04383fa847301ac11c4259810a0962054c0810151029e04080a6815b02040564cb58106)) (q (ReplayFast.packedGroup 6 0x3b1e02c80329d8b166c32c4d6f835635bc09e4ebd8bea39ce1878cd784960bfa594c78d0ffe1e2c3d9861f0be6233e327869491970a0416dc0f901550b5616d80c705a9228e18982fe8c5714f43158694869b228c1a648bf88c6339245accb70d29228e7288586911f162c2d3486d8b921e0c3d1483b8abe1e743ff48218d3e1a421a4c52d1d610cd629684a484df19843364185890e14220c1c07900f6060c467826f10760cd479587bf0df62084184886d0d3e0bec170811d030a0744189834890ff187c34b48219e561ef445f8f2b0f7a232c43f87bf0df601ec03c826f10760cd40c5811d0f1a1d9c3d988a3116a3b14410872b0cbe223a465cf2b0f7a060c467869d114622d243fc3350df201e4137883b00f606240e8878d117e228c45a8ec50b0e11c4304887e917f0cd437c807904de20ec03d8189031622fc77b88b491471be445148bf84de20ec0c188cf09d63c8444748a3866a09bc787883a866b09bc41d8183119e1484291851d0a2e223c43f88b5114613ac425426f99ae22fc59488b50a620cd413788a300f601fc03e860711963bd42c687b90f7a1e9c3c685a51d5a0dac7394cd7965222d40c188cf179b1a74595c5ed1c592ca613788a300f601fc03e85111de63cb43c54a87894a195c2dc482180fe01e42568f0d06d60e0c45f887f0c1a105219ac18309ce233a137c183119e01ec03c852b066a09bc348869d116a2084338816d1652223c28c8a8716552ca60c188cf09c220860b68820909712046a948218306233c295826f0d221a7445a833500f601e4098888f104214642688a87165109be0c188cf00f201f42fe826f117e185477d884b0f7e1ca4161826d04d60c1c10c8ec684df17f42958183119e01ec03f807d04de185c465887f1dea187c3de876719ae3af428f88b5111e13ac24084a502da0de45e685091d8315141fb4cd78306233c03f80791d72105445a836b06da223c2778bd389021292137c183119e212c137830710da0bec0b68d1505bd09be425865d0bfa0cd466b8ec110fe09bc3948bd30d1109be42585fd0306233c03c807d04de09b410c82c51d8f21b417d82de99af197434585fd0306233c03c807d0f7e1ecc394872b04da3c4c75e82b910da22d40f782fb06992f4e28f8f00866b060c467833517a622d428c888f09c23c725e9c3350d0614ac0c188cf0d3a3b1c348888f0a3e21fc27784710c2e3b042c3884b0f7e07bc3948f1310d90cd629583350d222f4c77543358bfa335c19a88b51e163ae445f887f0cba3c9219accd70bfa060c467807f00f201f44658ef50f663b1c447865f1e4a1cac43f8335082a212c1b68615117d3b1e2758f1c99af01fc03e8ec697a714ac0c188cf00fe01f434e88b517a6212c052887f0c12335a763cf150ec12f4e0c188cf0d3e21b434e88b500f201f43058335058a09b439087291a4e1a2432e865f117e3b344474a878a56060c467807b00fe01f40c988cb0bfe3bd430f87bd0f661d9c75c887f014a212c5e683ef084618c43488a870d3e3b1c3954bcd979a2f4c15886329ce739cc4474f338c2a1a4278ac7971e293cc62d28f2f8f4e1ee2796c7b31e293cae03f807d1e293ca607d80aa9e4f1dec3f44f258bfa185c760884b0f660cd43954f238d3a1a42790c12110413c7e29d85110abd3c762938481094d060e0c187d71b5d060e0c188bf1ac2232c75fc6011d7d3c6e0b683049e331dd43d285a50ca6125278bc51f06da10526d3c47f1b4d060e03f807d03061f5c6b08f1591963bd62ff8ef49e271a0c343807900fa3b2277dc07f00fa17f477d4f11844e0b8a19ac307061621b441d816d05c2067c19a83009e1f01ec03c8ef703113bae0b681a29d9b01ec03f8ecd1dd63bcc4518527071212aa766c50f0a22146c451887f09020e3c25545f78c0a1f443cb85f68307198476681829e1701fc03e85fd0c2621fc66bc8cb1d723bf477a418399ae22d40c186610cd2133c4478ee9871212a623f84a899af060c7748f0b19ae3c361c484ac9e1719847664f058d4215f2774c52d19af223c786866e900b1cac3d985f88f3711fc25346f58f2e1c820c1c6f50f36228c0c1888f0a3e148443f883b1dd23c1423d8657091e123466b88bf0c262014777c7d70cdd201608e880500ee1dd424c836b02da16fc02a8d170065335e37a86831dde1f5c6b08cd69e0b1bd40c1888f0a4220ec3cd88a30a1e3bbc3ea8cb702da3b842848f038a72350a777c66f1dd3060c786888e83071984098866b0dea20ec291887f0a1e1a0c3eb8d611d82060c3484ee5871e16fa0c1c6f50d0e01e408e807b0de6060c28e88b50d4221b40ea882099af3afc465479b8dea145c2898f028deb047403d80790f361a1437a818b1e091bd678386f48f37335c451879b116a04747778f0b1dd220ec184886d0d421a442968ee49e1b134c4104f0b99ae228c08e865b00f601fc03c87d10fd2349c37c8ead03163c0a777ccd711461e6c77788b49e131aac783c7d91b5d3c16774883a9ddf1a3c345866100f601fc03e88cb0c3e3bd43dc87bd1ac21f643c687c51e0a13ea774ccd7114604740988ee5911e20842698eee99af3c1c2438ee50f3622d4292811d0cc2335c34886a110da0c2441d816d0262142444788210a72134c7744cd78cb61fa437c852500f601e40c5883b1dc205b466b85390a11) (ReplayFast.packedGroup 6 0x194c27e509982da142a609c0c70192096401883f695c7118c15880dc95932b8c564823f18252b8e11d823d15c50d2e17e834aa12f13a42be4fc183de3f0284ac16d20b9424e665826c8cfb13ac33e509189be1292847cd61211b1f14320508b8436183c44746cb8d96000c0078e8ea113003c1cd50878c0e1692842cebb0cd1420e3238f150cdd420635b8070a0ff3594038507d86a20e7a83dc45d0da141e623181cf0aa13f5e1028fd6a0e3144c838507786da3cda83ac5ff0c12181c51850738c1626da838c5210a3e256a837c52d094d41b608381030afd41ae2ca85dca0d30c141398d14a0cf29541b68a36a0cb3e94320404781ea011a831c04919dd418613985b520bf0834116505d8902142282dc659195e41662ce80328413198410443e986a610041f44d1d842234726bbc1bf01ee35da804c45b201118ce04380691a9a19641b380328c6318c406d863290db162c7a0862110d93736153823882c737340b15057881a0104073843f06a2392c3a88d790e8e1db41b884d108d135ae03d810f036235aa357c07b00ca06d43578e4aa0ab35e41cd505383ea3ac40f950518c1a16927e3c6630b163f1c335504f8c1a334a826c5370349412e11d8aa6a09303540698636a08f144c23e849495b7181c31f4acd95b62b9c11d8acca08b0d0c80641238246158a821c50502e941060d590409eaf093438f8f56a08303bc6b3503f8662158c81ec79d0e7d40ee18788b4a07306e46ca50378a5210d281ac6c3011940ce0bf80e3011d40c6203808ea05f195c255502d8a6640ae23f84aaa05303540698638a04f19bc78a863ea04b099c04850238b2a16e2810c6b10e821904342832aa03f08fc5804e719ce23fca80ec6210b8d406e03680692033195c2654c59847e31627c0c5391e1522d635a8dae8cab144c7c042098cd222d43ea42078412081c32a50178eaa35e46828d7f0016365280ac58d0c02169a809c5950b75404632b84c6a01f162c2d2500d81a2030c0fd500b8cc21a52804c5050aa1401e30b80a5087140161aa83e8a00714642af5001807601c41b987470d713e763078f9c9d433a840474e9185ee3fba611c2c9066130261a88e9095ab01ac0338ad5181209046114ba7847608f45724b9d861e0bca54dca9b02922a9a54fcaab02922a7a5b6c06b00d2019c56b8ba702962f8254ec06b00d2019c54e8aa902aa2db254ec06b00ce053c0a48a9c958701ac03480671586053c5ce4fff80da01a423f84c69ffb139c7fdcf0b1ff30354068806d00d2154424384c69fef08cc370813e994332842e28cac9feb0cac3a088009fe7034c06182d8982308fc11e8c109fe3089c16f4fef80d601a41784fed8c2a17027f5c5950bc13fa635e87550736001c0384e9f835a3a7a7f3c5d51ea93f9606c80c903f518ee06480c70c753f8e2108fe186b20fd27efc29701ca35fa7eec4f502c51fbe0d887ee9fb712241b386589fb314142b94fd7853208ca745c52907de3a2a7eac4e30afa3c2c65f4fd38cb23f4622e8fcf86ce0fda7e6c72b0f6617ca7e5c7b30f153f260358239005203727e3c7d70f4a16923c2c78503113f1623f86589aa713b46a94fc38b1a16927e0c5310b053efe0e08ecc9f7b17fc29d8fbd0ca619443db85f29f7b14ec2ff8b2909ed3eee34781a1033e013c0554f9f8b2a3e7a798c6070c3e163479885f29f7304ac17144f78a2214ec27b4fb78c3e3cdc2c687a30f2e17ca7dac61d0b2217ca7d9c617014a0a227d8c37b071a00ca70fc01b1c3d3ebe307830704360b041384fad80a602ba7d5c6290b913ea660f8c310be230ea7d3c5a71f4b1e9c3e34fa38d3e38b27d0c69f0cf53e7e2f485b89f3b086c2d54f9b823a125a5dbc4e70cf92c7604380830a56142a58ccbb7163a100458c4bb78806101c5db4f998246157a7cbc4e50cf93e5623885869f271dec24a4f918a6e10d27c7c6611b6d3dd604080850c2a3dd27c6c4e909493e2e04080830a6a04c40d14f898102020c7c44da78a5a369a730c0c11cc136de32d8db69f1314c40f781a09f0f1aac3ec866e9f0b0f9427b4f8389a23e0623e84969eff021c0418527090214322e5c5cb0cb13df639586b10c7d1f263e4872a9ef71cac3d485a49eef0a240668f769ef316342d34f7781820b627bac22705153dce76985f48feb1fd434b4f718e561ac43214f6f8a7613e27b6c0870106388a6e5c03500e2372c3e046b38d66125a7b5c0cd01820b5a7b4c6b10e553bb677686aa9e4f3c9c24a4f67855a084411c4f659aca36527b1c2a71ea93d8602980aa9ebf1814314879f0ff23d2a7aec2150cb13d6e32c821506093d663c387990abd3d5e03e82910da53d5610582389ea70d6c23f85e9072d3d462e283a09e9f14a40c24f4d80fe111c3ad427581f209d40554f4b8cca1a5a7a4c103038203727a3c33f05a93d160818f43838603727a0c607111d3cfe2d58f3d99a219aa79dc30706593ce61d280329e1701a47854edb890e3b6a69bc53109ba11fc69b4f378b1a16a279acecd01ba020c1824f2d880610045834f2b860e3c961628cdc9e43190478ac6b10fb93c4e3bb87b89d1f3a3c1cd4f0f961e053c57a4f0d847e2bf2785c06d09913c0608280f716193bee01a8403011d3bde27a83e882471e743f440438086048a766c085055e0372085c10b021e2bda6b3c0611acd))) (q (q (ReplayFast.packedGroup 6 0x40ce87d9032a3df008c10b825701b947a62888a42a06747bc8f54c59810600a48cd4aeb986a316457543959bba0e541c0838f0a6a04c41708e7905c616dc111869123d247ac819879aa3e3164430e85f49bbb14d423f8ddc89ef0f9427b51ef81a609628f1d1e3060207040cf51ed8106021418151eb806605a48cd51e99cf206940cf8f6102d2030c0194e79810639e28f3c599042d47960fd81a0a3c7067c0d180f703f544468888436a3c3272450091df858a0caa8eec2a504b1390e8d78a2b1392296c50082c51c85476e1ac83f6a3b3187c80551d78b3219628eac3e51f7946be2ff91aea3a716443148ebd1e9547462ff860b138146e62ff91b8a39f473c30186051359473e4eb861114714736328830f0bea33048acc24b22b1472e2f3867ea39327043088a229feb3fd434b51c78c3e0f9466a91bb0be6092c18786530606057466151c59a2a1702769c3e50a2a3b4c39587d104961ecc65b82ff061e46ea8e1cf211b5d470623f84e1094946fe310863ea32b073c1804d8f8c2643d227bc5110fa2349c39587b30a763bcc27b815d0ca619442fc8d8f049646528dec15d09f946ee30f85f30c9e1a5a8dcc60b13ad46de28c8511148146d64518313228946ce28e851b12c546c60eb8f98a35f182430589aaa34f11fc8d351ad8c16181c4e740a7809e029a8d5c1d7030d42b628e90aca353146c2888a1ea34f138426151a58b2229e28d1c193060546862ce8658a33f347417f51978cae465a8aad155233b044c182514b860e452a8cdc30506020abc12c51998a22146c4ed5197846e17928cac30f0605464e6688668a32304740c5518f8a3625fa8c6c65b1f0d462e12a828aa3130c7417f5187a30e259428d8982a30f148c28e8a2ca30b461428d851d12bd4616513852312f9460e29384812303016402a84aaa2ff14ec3c487fb1de645f66a1917b82ba3b9a8bcca3f0a2a285a8bbc6291f6a45d66b18f4aa18f431c12c5173935e14444d85171a2e2144428b8968a2e328ec28e89669e7b180479e8fc2a2df183c3cf4f939f861eae7c987aaa2d314848b44d478a6e351a8b6c5130a3e287a863c599218d45ae289851914b53c9e1b68f26a2d3144c28c8972a2cf05741258304a2cb11f4793516386da3c628b0c21b19a536d633083071b69457e18387e8a2bb144c28f85191439456e045818ca2b30574181515781ee029a8aac305223205d28a9c24b1d65449689287aaa2a3147c395514f9d7617ca3c1c7830fa945362c5866319a5452e0ee8122a2931d046e25147890e130a793c65f1e4d451668e82eca28705740c3514185620bfa89fce730d2d44f61d684c2a27707546e251338c0244ca89cc7a7204944de1898300a26b44d4307860d135544d64e78611146144ce3028603134d44c623d849692b344c489989590a3625a2899c51d0a46284a898c51f0a3214844ae512f92e2148c50d512d83b23442895c4510af944a615c8288a24f334433751258ef61272891cf191ddd44861b3859ea23f123c0b98508a23b0224146511b86be11641fb5119863e0bfa88bc6610cca29e288ac58d0c02340668085a69f9b16343008fcca22707640ea8924a2230ff42288438a16342c44a8510f83b22382778cef10abd3b5e29983911dad44363dc87a71f85442e3038f86a21305740d0510788e6037287fc02521fd441624480328e771cec3344eb38c023aca881c7970f8544060b281a0a1ff03541fe50fd86ce0ff284dc77b0f552016402864b0c9a17e47e584fc900b1f444028d27213543ee10a820d0b7542163319085214543e68718f079e0e1fea87bc657098543d61c28f9ea1e7188465c50f185de43be0e2811702e93c4e7898496a1db3f6c1fe50eb86d6126a874ceff0319408e2f39022a1cf3584872c7c50c7d438e33286210d2943867a08641047617223f6c0650fd9437e27384c2a1bb188450550db8c42294a86cccf107b1435e23e84f6a1ab00cc869c48b0cb1434623e8ead1a521252867c48b0282132a866ca750a7629a2865c1210cd9346668c866e8d6b1ad433445fb8b2218a42fd50c98c3e0822863c20d0b7d431623884ef0af9430e1c285bea183187c65c50bf88e642f61c38438a1773bd430f87b30ffa1a5a85cc6211e9535be0308d6ea16f181c34450b59e5e169a769cef50bfe3b4a859c66119a542c60eb88fca15f3aec77a50778cba41da856c1d9030d42ae1e783b70bc507e60de81f8a0ef180483b50a98f2e3bd283bc58d100935b63038a7a8dff038c37f4d69835e35a20d9c1b31ad91abe22586aea03b199480e4fe981da3fa27dbc6011f6d3f7e03c8fde9c6b03a471a47db83721f6a3f5c0ed0fd5409630090769d03040c740403f807e40927c1c5131f053ef630f8fbc9fbb06d47ee4b298bfe2ca27a8c44d1ea139060738e409e930aa47a44ef38a223bca75cc6091d71399e0738e66a14f0a6c12647e3853a1f8a67ac51119e93e362968f8ca13314ac84c50958a4e4252830c05920c10fa621e83e8a013072480450458392410a819c579208900f601e9032a00f14dc80350a5855633aa79bc6011e6d428e2ff8fb49db714ac76d442b81f610aa3e0c0e10f8142862708ffe9f2f1a747cb45038392140a214c04f08514276211827b1827304c84e80aaa13f0fe41fb848106b212aa84ec01d003e096406d83f6a137) (ReplayFast.packedGroup 6 0x22d21cac39502da485c8cd4d4588ce278a694c60522bd335e358873c947f197c28c8f869477144c23e82e30b7e047487548ab8582221e3448cdd0e521f1e1878cd704d11a062448cda872b1f1c30990f5070a221c3408395139229c444bc60b14750e561ca861f0bfe225c8fc89b0912f184c29b91f911d6271c26990851a8a0f8c6aa47c7910e480434087c714b647ec4dd47c7910e0e548ae8681245a31643e388b7149247fc49484d30cde28fc3eb47c7910e48041ca92470d02198444392010f8e3ad4269890907ca490c47547c78c3e1e243dc87c70ff6471c9224887910e184c87a8681072a225c45589c114ca474451dc62123f122ae29d923f14a6246431084d50411225e30990f5112e474445591fb135d22ae8e884cf0cde187c3eb87dd0faa35843588cb723a649444df48978c260e1429b853b247e41cc92b48878d020e5444391af115627045118897124122ae8d7923f136e286444b8918908b211432d8db510b5221e1ca8681235e221c30f88ab135e284444b89129157133c8fc89a308ce409a443c395110e1a0244bc4d52495221e29d923f1f7a0f9486484d512091a061ca88870d0229d445b8a490bda197c9028fa313922804183925b1c851a064438681070a184c87a8e9114fa275c534853b23720b0c3108d5921c51a06443868114d214ec1ca8a57147246dc233893709a248ec77c4681872a46dc2f68681148227048e48a230cbe2484268846722963e8c4fc4681a35e17b41ca8ffd0d0226dc50c891908ce225c7d189ee912f07746e2903d19e91a062f691b708fa225c17d82df05c21a0468a811d099a05746948496912f197c62c922d23fe17b48db921109a223c4487890108ce38b4483868b0c42408c4994887872a3d7c44389bb14ba225c51d86050bda197c902915d058622ac7d189f2915749744dd48879ebe221c1c2861321ea3a444e1925f14cd221e7af839522ba47244438a25115e270c52188ab245a47fc45588af0c3e119c49182c309a2190c3e28a3f8eea196423d848b0912125c66d811d05c5241e16283071ee1221e1ca915d245a31642f691c9120e221c4d78a11058647fc233861f0c861f143e18d61196e474c7169253147d241e2f68fa30cbe472481984671346241c92a89daa067187c32f91c92066265447482c909a2077432187cd0ac540ce30f922d18b217b48e482c30c861f143e18d610f3e32dc18391d31c5a216c4fb868b23fe408a7afcf5f237647f430990f52066272c539925f8c0a18a490fc2c3238b19043e292390f8540ce30983850bda47142dc80830b2e40ca8ddcf5f240246ec51683e52486272a8ddd201072a491c2f68fa30cbe48041ca915d2376487c4ee89a524bb0c1c66e925b861e0bfc68e925985ee0bb28ddc61f24020f948dd92592442265a92cd20124a1494e34590229ebf3d7c9298d750d3e46e430983850a6e14ec92bcfbd0c3e0f8c75e842f08ca18fa929c39524ae494c92b8f5f0a7614447de861f07ca2444268923b0ff21a6c187914591460bd48a252579ebe17b47d14f5f9ebe0e146ba86130d463a462f691c50b72170404181690b2e3a42917c30709a248ba92ac30703ba48768a486889ebf0e5490e8f5f24a7475450d4f5f8cbe48742888fbd07ca27944d683071ebd48761ca8ffd0bda487492984cd05ee19fa929c53b0a2247544ec89a1120a07742af903d1b89487662c922d23fe4844268853b235e3ef430f83e51d7a488447a50238cb2122c81152118bda14ec288923b0f3215742af846503a248740ae8f6f0f121ddc23e8c590bda411c24b836b023a48442dc85bd02d21a3c74881a51b260d841ed525185861902927c4890cb1493622883f8a497119c1619082a493187c8e152479362284c1f29242a48b487c32052438c3e0b0c8dd8640a433187c1619218a48345ec7b752058c2648140b4922d18b247fc2dc85bb06fe336a91fc53b0a3219842678eb50f121fec8be8f6ea47b0f8c1b5842ea47711f43ba8787092a125c7b7836b023a057490852399ac248de65b91d2a46b0b143e450338c2640cc18281691d2248ce17b82de9d233a4466d52319a4e13e2917c1dd1f3148b6096822b05c534d669a9046a4571e243bb90468f9b1e743e65229858a26ba913c0530345489668e922385ca0bfa910c2c90c81487e16189a4a43b48143458e2ca4370b0432052199d7a1902811c5e70b2a408c2dd8fb1075a082c2f04ebd8f8a1f0c6b08cb70d2a1a6c3278ebca3771f143e18d61196e3bd473991ba9be31e7c6f85217890e475a78ac45b07ed35168df8f151a89484e2ca9214a3ef0eb41ef4f5fa39e1fa43c68f6f02ba484c4d691cf0fa21e5c7af91f7146d477610691dca42b0eb42ee51f7a3ee17a41d685e11a3a0c127afcf5f0c52164475e520783ba0cc28aed15d240d484e1f290d6a42347dc68a919b0b7e0074347920ca41f11f4660520d833e068c07b80aaa41711f466152098c3e18fa903d2070a36144450852079426145451d4d299a523dba902d1f71a2a16ea901c5950cb147268e486030c0a268a7b7c47d1edd480690086030c0a2692900ca2b0c2227228ffc5990b2e47aa839c5ff20e547f629b8613003e02841c991109e13144c78451fb8c3e47e616191c2a3ef16648cd51f58a32144c52e51f38a32144c4f950fb87de10ba868c51321a1)) (q (ReplayFast.packedGroup 6 0x3cec89991f51a5144ce00a88cf1396280c183919f02da0c04182830f0496086c16090b5a2660caa467d09b119d34a630f825e919f3cec28c80151a52275c4cf88f309a207748dd89c30a76233c2af89ad0f3214dc85a4f25890e1962694c519002a467c32e91bb1a52283c5349135126d34a628c8015233e19748cc83071a521e348ea8f6f02ba0c041878f24a3ab146492a8922a39b122476251998a3200548cf89fb23320c0417f815d04963dbc3c587b30c3e471a8ccc01513f614ec28c830f233205747b7878d0ffe187c34d5199802a240c46789e50a6e467c8f191990ef21ea47bcc21b1ef1467e307860113ad23a618388e8a33304747c18902a28b14ec4914f3b9e76426e18991449e77005479d8a4aa07b14e423d8edc9e7726e44f88fa70cba3cec521851121353cee4f88a5713723e9c32e816d06020c14187824b1e761ce481e8d610a363acc50d83e3090e3a9a8b3cd1505c5457e6de8468a2b31d0c360503386da40cc639849c9e27345418282e30496047478946b3899e1464171811d0d6619ba88ac1930861097e307865d04be1e7c3e891150f8a1e5c320825d238d443688691c69eaf0a447ab509ba4aa246a81ecf2b13e13cee79d81dd123540ce32e90329f4f183c30089b69f33092c1344cd18cd233447bc4f5f8cd21f5c716c7a50eea3de4639849699eb426c812401589ee00541ca8cf51c5a34e45224e2d99ea00541ca91bb14b227f400a839519ea29b430f89c5058a0c1c302865f0a261f2267ac4f71a7233d400a91bb13922804183860f0cba29248b5879f0e720bdc716830f23c13cde05f87950a8138b68cf82ec99eb46ec00a84f719ea38b275ac2f70bd619fa716ce2d1a720bdc16f82191ebe144c30f8dab13d138b66f389f299eb33d44cb8de78c3e36ac6dcc219246533d630f8cf49b57180416490651ef1358e30c86909a8b021c6f34d358f4e3d0200ac4f7002933d6342825f84363de47d2825e934f13843cd483b8bd638b227bc69f05f62eda1f3c83b0d3109968e38d630d3500561ca91bb002a09944d390231a8a36ac8d48d3919ea13dc32f83e689ef13dc69a892e99eb242c50a8cf50a76077432f8f989b57408c69c9158934f441c6d58307134e47544e74dab940e47544ef4d45940e277c8ea89f49a6b077429d851109ee3e642688e9099eb134475a4cc182620b82639c11d1b711f3e3288cc084cb0e5400a90232376099469c915d0f9e14ec639903d1a6a26ac478846706da07742688fa719e934d629d8f3698e7197418388e90f3e1aac39c87771b860774487891908fa0db417b8dab0935048e233812284cb408c8cc8d3918e609944c891d51339099629d921104ca278c4808d4506da134469a4fa79a66411a132c53b04ca23a2639cfa71329233e2689026802b00541ca8537235a46ec69c914b18e645641f3865f119e273c49791358a7648ba467c53b0c3e047c183913511d9047e29d865f0f3e047c3fc88ce87cf26cc48a8a4f058a0f9a8acd14b137a247c51e830703ba197c90e4c73940e26644fa88fd13d6187c29d84d109ce0b541618c7318ee118c83c8de505fd3af63e287f90c820c8c34d48e98a2219743cf87d10ff2349c3cb853b0b1a187c34d91cd0d29005600a83950a6e46b48dd8d390f9e144429d88e9207a3af4478913583ba13448018799216b1dd43c38f831ede04740ae91e29d7b0e548d680151a7246ec3e7853b11d240f4288865d0b1a187c08f8ebd0c820c8c34d87f90f0e35847b791670be940f64db8f378c3e3af491048e98a22197429b83070f3e1f4439c8d271b8607440ee88e922be3dba474c51112323ef417b8f3704320b7a3e7c7cf11d226bc4e084d10c3e139c16a82c918ee31d42f586308f9f197418382c50f9e14643cf87390f8a370c0ee89211083187c32047cf858a244c52083e783ba187c320830723fe1f3a1b7c4e70cfd047e29d85110f3e1f443fc8d270f2e1a6c7b785f5061e456200ac65d072a14dc8d691bb02ee34e485a88e5108621044ca899d13261344288853b0b1a187c7de913507ce0574907903d0f121e2c3c6836f0f4e1ddc3d987e91ef23e0c2fa830d0406047c00a50b5872a46b469c91bb1f4e14ec90890b51202134427382d5058631d42f5863121ba31da85ac395235a34e48dd8fa70a764844288865d0c3e42d43cf87d10ff2349c920869aa16b46ec1ca91ad1f4e14ec132c61f1d7a097e2c6864104be099485a91c6a42348644f74fa793f2163430f8f711f4e494289ad1e3060a3d6c08e824b08f63c4e78991c69e6f0f8c16283070cba1a24394827101121eec39587a91e6e17c41b59135120d48161839206a2bf057418281a1049602248af5201828e2eaa8d6c5ff235947fe3a08dc2a3f305a4041813120b612aa8e4c51922e5471e2c685f4a37705b42438f5b9eb6466a8afc30722a70b14849514b8a32144451e4cd799ae0caa89cc59b23d544d623284309d2346dc74851338e721c8c134510793ea0c1c4de50f588ba43b2875c46b220d43467568fcb0be5421624d909b1f8540f6915920ea06744e4355502787ca0db482390d10ef205743d991530609408e89991349ee3086c4ca4f5f8cba4452748ca4f13de26dc74889189df328f44d789e71d22244a75ac90513b2268450a8e918cba4952721c4c5098e117c2a84d558a72) (ReplayFast.packedGroup 6 0x92c7694fa782da14327c3c3951f253b0600a848102da466c0188ec09ef3008c7664f5f924614544884ec18a624254760850c9da70f8c2fc455f98b2157a748c9ab238e0f8c12591a3086126ae2c685f289e726ac2794db5860e36da4d5cd37002913ce00a84f30d4214c434891350c3123a6289851f144513ce8d688e923763a4427989ab0a26147c8b089a32066288a4d5ced31f0e3de46da89aa9da745847af89e31b6b0db489144f39d2219746da86871da613cc50c8515148113ce33787dd0d621f5c6b0858d2192187c32085f309e648a2769c9d913ce3b4c4f74db58cba3e9c4f78db5136d3a4688591150a26458428986871d22270433782c5229d45864fc8e918c3e32e4337830f0fae3a4417f5115a2c200547c38f79222a27027c3c65d1f0d458600a916113f24456337847d0fae1dd43c391151e31458669489951ebf198423e8f5ea217442c4f789b7058a0c1c337914f8fae1f8439187411e270cac18782ff04963c4a885c58d1f4e374c4d790c90c3e19bc279914e9ba719846e95033858a409e30f8f210cdd3e9e32e8d2913263e1e30f8f8721820c8c8e14f79860e19748854f1384361eea6b1c4e31f2923a600a85311e26408c7d3914922c23de44eb8a6908fa358c8a4891f11d13de600a8f131f4e452448f91611f9600548a490230cba40cc81389ad13ca0c1c35587a71ef140ce32e862d144a1aac3bb9032a2c33c4c7d38015204614c44dc8a57143645846b1c6a11ac545864f883072292290c32e8ed2a293150c76d4f13a13e3c4a89cc24b22193c4e7898015226b11c489950e58f4a4392899c6a103de14c48934f13a33e197400a91bb220e3c4c4eb8a0f14d20c1c289847d0d561f448b287771a4e44561b58497023a138c2389167205711f4289853102ba13e4756853907c615fc0c884309e27441c8dd8f129f2715fc2c385490d1643b467c4f138b1a467c00a85311f36267c4e1851308fa187c789815d08e243441f18dab1f2608641b5911505c53e6e8158f9aa24f138c2c34f9b9f3627ea883c9f1137240ac52b509f802a426617b8f96a0b33164180919b060a0b9410a91eea07b187c6d5502b8c3e086c6d54fcb8d4214c46b14fa7802a14c430c8f229ee305948ca4f27a4621f4237ac6f504d93b5e3a9876a9a970c7418f89bc89df1a742778d4a947f1fe434b49bd98b200540b6919b1a3e008c06e83ef0a8a426248fc91f0a26145450d491f9486147c51248e994ae283c51c83071e4d227e0c88434872b11d423680dc841314d4253411f9f96330a00ac209023e0e5400a8a6f14da27142aec60523f5047e1048015072a047c53d88e90aba144428c8a61113e293a474c4d5125d1576422855c913f14d4240816d212a143422d8131147d15761ca80150412047c53d8a4f113e0e5400a8209023e29ec2ae8a4e913f48fc530411fa136047c104839518b226f434185111ee223a423f91a9113e247c76b866109aa19a43eb87d51ac232dc8e9855f14bd3dc610483952376452a4dec9bd08fe14d41ca813105c612ac02c8cd19f8a083c11649bd823e08241ca91bb19a226f4302918d099e135448a49bd936648fc4de4cd199a2441c183923f136533464f5923f13e9047e422811e947f14d425581a30842427a467c659059b166c82c420984123dc41668535119e27240988daf0fae1e947ce836b205523a6240816d1eb5233e7b882cd026218042c6866105c6086466942cd9ee2198410488e9139229243078a3f1252134c33487d70fba1e9438b86b1059a296c336811d05c6086484582c3122629c412188cf0c8128fe10488e91392183c5248f710cba28fc2698928947f2724500830714923e1c8dd916a91d33dc4330820911d228fc6684f9b8a2634a2668c9b109a623aa474cf71041223a433086690fae1dd43008dd319a226c410c851308fa3e6c17148e99ee223a433082091ba626ea474c66102da14ac1808305061e092c4744f71823e04c41718d15002a082453a919f02620b8c10c85350b1a22ec23f84ab06d601642d487a3196e1e5c8e991f914e53be623e8eb38fae1f543c38cb722fa13e2748c24b1ac2471a6e9c6010436334251fc58d0c02458235ac6610d69244e89385a691d319a43eb87d51ac232dc7598d4307c614e4285455f9d8a46848f542cd98b205b468a919b060a34741664209908a047c104909b0abd211609885350f37137c3cd46b380b23702316c9fb060e270a2afc519099e157491f855f138227e43078307147d157e28c84cf0aba48fc3308c590c0228fc668866904321f5c3ea82e30d66358465b812d08f6474c7b88845060e19644df859d22711576330816d0602345418782e3023a19a43eb87d50eea32dc24b903d1a85082684d91331f4e0e547489133023e19841ca82090a2245cc4f3891303ba135433491490fc108267d3820909aa239c47b88e9122508267d386610cb619a47c387d70faa1f7c6b08cb70f3a3afc77c853b0c5608246a1855f0aba18b419281ad01e20c4442b8dd2a267047c6aac16d06020c3c6aa8eda9e773aec75948cf8c36162418bc3ad045e179208fc395002a233c537811f2136282208fca5114f627443028519060e46ec531861f023d0b360b68305042a00c418083170a563b6c243854d0a1a47bc16683f693970eb41eb48cfa13600544678a751396)))) (q (q (q (ReplayFast.packedGroup 6 0x38f28ffc04b23f7031c67851f99c26408617a805505c1103e20782709003188485c82c90ffa408440051ef855637b46724f1586b23c528f5c68b050d44ae2a2912b0a0d47561d685e4a38f1a748ea51bf8a42048424e51718cae142428683671e2945a622d83f4a1cf04c478e48eba1ce23ac26788e6a1cf135426989b09d3706ec2208e9aa1c332cc25250a3861e08bc176505d8916131a6c6d0b91b1a3d02824c2f505c11b2e17a82de8b8f187c33085911b5e32ec44f88030fae1f740dd8d610f5e1ac42e380650d95188e2c687a90f66188c2d3500da1ce17ca7abc059155939960348301022e00ca71ac2530029365e0c981749abf112c7254c77887e392a636c44506aa0e6a634c4071cc9318e2ab81af1c69318608b904497cf0cf43484baf837204fa5d4c52720b92e860a58ba096571af40384add8d5a08ca45dc29f062122ce28d879e9163365c038485f828e051455f464589ce3c2a311d1390432092c14342eba092188c32288bb0d3e0bac59588b085d7217c45986650c4222dc85c830f00d601a417c82ea916f162c30387f90ff61ff43d287b10d62438242fc06d00d617ac2f146458c8a22cc331866b0faa32dc3ee86b10f5e1f5c6b090e30c4242e40dd880300ba22dc365c6210cc617fc85185910bea46fc8e184470b92081436548038586182c8e1464580da01ac32285e48d9703cc7ab46458cc201ac03685e30bd222c430380670b12334c45b861f2386090411d8adc8c47217c164862300d601b42f185e91162181c2f588bb2386187c45b462390be0b2406180d305b2200c4599169175208c47fe88bb0bde198c2d0866b0fba1f543f086b1196e1d04311806d00d2019c8718621217231b45d78ae90c8a06dc225814f0d952ea6459885f0592030c06982d900d618846144623859245a4036806900ce01741188c6318d22b845d48c6d079e40341e4862318ce2f9c63080ed0356052c01d8d5e98c745a403480670b8a190463b8645175e2ba43428609079203b41988c6302960d44800516980da01ac63c8c6b0b8a309a856c3092159431629790c490db19944364fe9887e3fa20b5c52b02d5339e0528ce6935718044d54fa78a563e9a89cc601238d3f063508fc09f8745a48b84ee58c023f0a072c6131dc900fe072803e9d73146c75c51078a4a441a80bc61522712f4e2938bd29d3b06b474e443380c2405a218c4330d1e10c28f2c03b00e13a3e0a58fe91a0a04ec00980051d1d478e0258d3ca2df19748b751e18cba1e7a8efc5150d5547562728678a35308642d551a385563d128ccc5ff0c1228e27ffc08301023ffa8bec081010e10da8b3c083010e14328b2c14105e1432686489db0a3e279a8b0c1ef1d25453e23e849aa273166411085baa26b04540d15123806605a41804aef98362bbc11e8c40a22b14ec75950d7a456435a885c4d51425441e2a18184a193144c28a89d8a12b0e0424184aa8d3332dc3248698a0b3020c0428304a06740cc525851b143540ce28c851f14593ffe06080cb23c92ab60438aac9c8305a409381a2972b040c0fd416b824e05ac0d145b980b216e25bac3610912130a5b8c0411c812ab61ac803295432ab45ba8aa102962dc2556cfff155a05445ca4fff828a051c55e4f9b8be2093a7cac36507e93e4e32c8681a1a61a027c8c30723bd3166159823898230fc42174adf8a56123c0b58adf1e2a143256fc52b18b214241fb816b1a05059e0b38508958f2b7c5638c11180d3e1e2dd85970b320b8c7bcc127006535ce0298d729e1312cc32c4adf95be090411d8ad09e0f2bb462d8ebd847e30e2751c535196600cc09484a69d23089c1464e538d363d2c533853b14e5370e0528f9095bf30846088ade8d9703b403286ca99fb045432c4ce78a6e3a2262cc52b0a0d26f604c81a0913f3c1c8054891862a394a427c5311d611dee00b802500ce01b41cb83d88abf187c68d409b802a14c427984cd01361a840f78f94813713cc266809b137a316400a85311b4e11fc7e2812f094a3d6c7ff855f06fa3e1a0e9c6611e79026e8d684f3109e074c4db90950135074e279884f235a1dec00a855307fe13340e984d3137a19744808921060e3c220e9c9ef058a0c1c4488893123236bc8e187dd0fc2189431386b10e8232c46e181db03a6339a427d1ad002a1dec30f86610b1a14c42388daf19a63cf465d87d704320dac1878d611d220b8a3bdd1ad09e6026e2668c59002a14c467e89bd0ef6275c4cf884f1372187c238889f1ac63e4c2bf868b01363dc42a490ed01ba10bc18e836b22720bfa44fc9bd002a33f44e1851308fa275c30f858d0cba07b40f3889f0a7215247bc815d1e4e13e43c38ebc913f005423889bd0a6215f4345889f07521324751815d032243441f18cf89d470c0468a82e705bd227e00a81e703da14c4876889f1ef11dee26689bd002a33f432e85311d46295c507893714d20c1c23e85130fd21a24238877a937b00540b689bd0602347c68a846d063e416416f43ed87da33e2751c4cd002a33f4883801508e226f467e8f9a937b05b41809033063a26f23bdc77b0e82370c0e881531ac615fc24d868b0a920dac876842e99fb1a746a043ed9d460fb467e509589a623c2819c015232a079c2bf4f2788fa144c7934f798602466c7bc83049f0f167c0b2818f03263d748c48f869da7) (ReplayFast.packedGroup 6 0x4c8499286fd26394c9603a8afd00c6069c3ad844b26470ee45845321864239ba98fc0751e194c760f18557079e2c3a98dd31b162518be589862f26370f3c989462f834e04f403a8afd034e036406b86e31a0a1ab411e823f15f62c045818e7f19d609cc57c8aff01d201f41028fd70c5e170c6728b14a63309cc73f53178382072c57c814b15e94c3e07780eb25d32be43858a929bb34b445824d6f8baa08e203ad2e500ea2a4c6b793111bb22c5203ac0750b861c2c57c8b130ba6175458a8b0925d2053497cc3d5161d4ba61e68b070e162be4964844d06a203c498783a3160a1d540e381cf1a0a042c5d78b1080eb031406b807504714b1e2268b149adf069c06b8a93258e3d5411c8f6715f6376457f824125d22c5403e829d16022bd4581931905ca39bc6b78b0d15f24be407681bd0216359a963cb130ba62c549638b130ba62c542ea8b09089a4c5a98cca9316060904580833f066635bc57c53179612170c0d3813d0dca4c563ac83a09bb3376458952e7961e4c4c549870b15f2053457a8b0325ce2c3c9898a930e162be40a68af5038a2bdc14f8b1302ae2a4c1e68b0707820f4c5848b0d01e21aba989cb0f1e1e055c0df8af8a6234c440a592c795ea072c58281cd258d4c4657c81c1160a070c9634d6f96262a4c0748b0501ae376458a82a3261e2c242ea82391ece2bfc95f807d1622113c6b7530f834e0a8c22684331ade01f40078aff0746170c7b3530d84e60b5a985cb0d020e09045805309852a0a8c5808b15020e115c6fb53079ec64ba457d4e1582063852982c43d06a60faa981c43f25bf1db4965cd791c953fde3498b148e172c4c1e08b0925be2bf49658b150e1608ec58190a516011c2e7078afa802306dc030800d1afe1aa4385801104650036005800d1fed4c062e98b12a5ef041c586843f08824bdc58452ff9c8e2c5297ec0df01fe2a4c0818af9029606ac91492fb8d6e1b6c09e52f9887e110458492bf16214bde2608b10a5eb2c341dc8b12a5e7021c5858b1307a62c34978c3c11e5a2c22977c06701fe0372976c1ad052a1d6a975c07d053635fa6fcc29305322c046fc8afea5d308f458192e785d22bf2763ccaf1d8d4b9658182e915e93cb61e68f2d01e210f41ea8b0f1c9a4a943b652e38c722c52922c28f05220a4c14b8aff15fa491458a52e186662c0a96fd2cb162a0ad42e98239003a33ca965d2df25962c0296fc3cd160e113472587570d5a383457d92df054e4b7296fcafd054217141008232a5bb36fc96dc33f16051c3e0338df70d9e2bf43878afea5b318f458a52d787aa2c4a96ac2e916054b4e22683a0a5a30b9458152cf95fe0bf457b52cd847e2c4c54992cb8c7a4b261e98b0ca42f0b9c58147e395263d541208afa8e1f2c4c1e68b0707820f4c58492170b8a0d4438787e2a58f1a4c58852c584fa35ca46cc8d911b6133c47152c385be0b84729c05502691a5e34b86611ca54b0626984d5148912c62588658a57f12ec6a64b69829e05540ab8b6882cf14ac0b352bd9e5a2e125c5d2bd1716101c58652bd881a100458552bb94ea134452b52b9835604f295bc059072d372e0708dcaa56b1dac3a983eaa5673d9c7b1828aa07f0c2428e903ea56305c418052af9ace10cc956c0130735306660c8c39047a2bb28bec5511eda03725bdcb7f154608fc5bd489b8a42148c50b41238a36048a2b1c4670ac50e3e3098533071e45f243ec389212121e644d887d0a2221e244dc5150a36226a837c4e920dd4aae29286909f9b19747e652a98c2e3362953c60b1e554a966bc8c6ca54705ec0f052a19af20e8a817c533071e40bc072529f93d214744a55193a3263b9294ec9710a32260a94dc51d0a3225aa21ac439086a0dac1f18f309aa7354c1c1848322214a6694a929784aa0bfa2bac48106fa0cd42ba8c10a52b00cc0b9830086970d2c1445293851603e405447c98cb61f22948c6070c814a3e495846712214a3611785c8a517094c17f4f3f8c0e3cfa944c74f0ef937fe6ff8c6ca50f07bc2c052858e9e1d12674cce918d94a0e2138ea49d43039c63684031d414a0607691e4a4ff291c26a8916a4fb133c2698926a4f7044c82246238572188a93cc21b202949de1b2850107f949d667e80329e333c64771527384aa0c12938c615044e404a8d1c6150b754656299838f09493e5623191a2984f07248ca4c0d890e3e52566cacd181a08fc11e8c16981b30341208c26972f06c40d481b5172d49be02f80eb052202fa936c5250a6205d2870c53521c13ca60288f28a4d7369c29684dd24d3015c25252678c3e17d2932c4631b35498e30985c0a4c3044c08a8508a4bf14d4255509188fe424268dc6210cca346a1b4c3f106d149760d680f10da9496e60c8c5b047630e23e7c53b196e349c3e78694994b15f40828580993f197c290879e987f30fc64f85c5194948a601c8070975748a40ab814b175548a692d8aaa9743105c9144aa7954e055c5d0525b829a2b92553cacb029a2a9a92bc035011949560878d94a4a7116c2828fe0a48f116c7f052458422174c11c524389e205d2920c5cf0cb148ee38181e2a4630a7c3ad522f86aa11141d1522b806a01c2914c45123b5487636782fea43301f403d8b20a42f110c2268b569bf706ac6fd8d94a4231d3436448df92fe237c0ee895299c307346704e3d81e2)) (q (ReplayFast.packedGroup 6 0x4bd473b82a315ea008401387e516222cac0d581b715f22c147a48b010c7a4bfa595c7e5162212d41518f5115263c3c9748af50212365468286bd1e8d1f9697482a315ea06e422092e305462bd405b81090fca36545958d668fcb0a8c3f24e7785462bd405b81090876117c22c845316222c2c58681b900fe4ba46b38e7715e93f769878f47a3ca4c6a73bce7715261f963f28f0e9cef1c2c1df907f15f11b863708fd6965734140018b2a9bf307ec57c4dd99cee2c0a151c2a31e8d1bbe58086ed847e2a4a353c021004e01d406f92e901ba115c58642a3822e3b9a05cc5d90cb102de05b80b9162a0a8c6ec4201827e341c63640b9816e0a3c0169301047102de1478afd05422c5431b8afd05422c5422e8b0b08c22c241aa8463162200846fc8b0d05322bfc1498b01053e2c1405c80b702120bf457b84f51fba1bb4377875f07d22c1c8348afb04021a9c01c8a93079a2c4a6fcc2a1162a01d422b8df89f3706e40dd8af51e8f485c5824e8780be155422092e90eb61da43f38dc707fe15cc2788f3689634afc588821309622c3c2aa8b1504222bfc1d98b071c8a343c2438d4c9c8b110c2328b0b1716371c2f88353256937562f78b128f97465c8d0471b888611342248b0d16122c2c04387ca8d5f06dc0a586af0e361adc36d8dd48e374ba403846af836e01849748003000e001401c8d9515f61b9436f8f630eb2170c1ce8b090bb62c54356c443054635fa126c6b70e9e39dc1dc83c5160a2c24583829f06a21ab457f8205049a0aac58a844d0b8a0e8a126c6ad15fe1adc38d8e7f04b60932356c2a5263118ce3108b09087e4ba458986270d261ab43578b0500fa4b3a14dc2fd15fd016e5838b0906a210fc032808725d201d422d829b162a3a1c57c805b00ce03fc9778df70d9e0aa457e8aff160a17140d692a125d5016e043845b05362c547438af916122c1c232807515260f6472285c30b8a2bf47b182a71bee2bec02d8239005a4bf493b863315e9391621f92e91c893a1e23280750e16040c1ec856925b607ea14dc45b16122c1c232807505564bbc1ec829b1cb34b7457c429b80ea116c15592ef152610fc974829b0b8639167228c08853710fc03292e920f6391c57f8b0500fa06b414d8d7f0d764794722c14b096e2bd26f5c46907fe36742b94dc7a5d211945858b8b087a11a26cec4f10a8135f61558d9c917f0f4c589433f86a211342e183a30eb21afc01d87c915f222fc57e833f147f4b3458048bf80760d4422685c307461d6435f84cd117e2c04075807105d23c3a45fc03b0f92371c57c47c981d2055c038433f8e162a4c083807515fa08f45818afb1e8e0cfc13f8dea8dab1b540dd81af160a2be49708e588dab4ba42268065053a01f405f86d51a0a1d643e488bf0b8a2bf49838af5255a2eba45fc07d053a113403292e9262a1b523e4c06525d21b543ac87358b860e82356d2e900ca1c2c1e68af9160e06bc6be462f853a3e6a219c5c308662bf415382d905ae4acc30a85ef05f22c0a219c5c30b8a22fc58a423188660e6a0bec6ad1fad01d63178b0d00ea110458887c9161205f425a8b0e82fb18bc586807508822c440e78b05039a2bd40e18af90392042c974855b029a4c4c6fd40758c5e2c34974807515fa069c118931d15f239145498e8725ce2c140e581c7039e2bd457b810b1622156498892d7161e35a46b38d9502fa0a8437287710e6a11a426d84d70c12327c3308a3ea5af391496b8a92a6231f24584814d077e2c3a973c62f161a4ba41188e87263a2be43e48b0900ea2bf403181a7053e02fc381931115ea073458885592626078c25c92e6a627031406b8321064e0b6458052e7839a4b9c588531180ea2bf43178b0d25d20a7c008507f829a2c3a743c62f161a4ba403a8afd00f602dc57b81c5038e2bd40088b049c8b4c7457c862f161a4ba4722807b0006002c57b81c5038e2bd4582814b20fe3a1a722cb13263a2be43178b0d25d21f24584807515fa4c4458a85d107662c1c989829f05322c1457f81cf262e41ec58891e51716156472253138f922c241d98b070c5e2c34974807515fa018c0d38d7f0d7647941de9312a62318bc58692e90f922c2403a8afd00c6069c98882a11afe1aec8f283b3160d4c763178b0d25d201d457e81a70e1606fc0de81c115262bd457b810b160a01ec14f8d67047e2c0c9888b01214a2c52974c0ed01e24ba2118c7c9161208c4971ca931ea30f0458942319ea201d41188afc9ea31f245848f5125c64c6e58383b316254b8e989807515fa018c0d391e50d6e1b6c3ad807b00162bdc6ca81c515e93d463e48b090fcb0ef458947c98c5e2c3421f87c915ea071457b807b034e01d457e8063037e2be407881cb160a0a7c6bf8d7901b2035c1d08f510b864b8a3e4c62f161a1f9457c843f01e23a3c54987c925734b5c58747e58c5e2c3421f80750fca2bf23e4c62f161a10fc03a8afd0f922be43f2c70b037a07045498af7160a03b43f247c98c5e2c3421f807515fa018c0d380f10ab6053495c86e50dbe1d643b887350e020e6c7a8846909ae136c71e81e3001e182428f83091afe0a4c3e4462f8c5e2c4a95cc14d257118be31783d3152518be03a8afd0c5e2c145818e77203d18be589807515fa069c06b829f0c5e2bd40e281cd037e2bdc5888af900f603a498d931f1602) (ReplayFast.packedGroup 6 0x2bfc04286cf1bee2bf4319806915ea016c54983a90fd60a7c37143a9835606dc1d44433886610ec5858b09161a18bc6dd8afc8c5f092c16b805b152637a43a8871d040a380c58a82ff0c5e0aa46e7443b856e10ec31987e505b118ce03a8ff30d9d10ee15b8075010e37dc21d8afc8867092c2198b028877016c549823d15f62c0c199863305fd0ade58480db05b237cc15b843b15f91b8e9708b048877016c549823d15f62c0c139843386660bfa15bc2d70876036c5898433161a396402d8a9301d20adc60483c5160d10ce06d805b15264b74126c24d15f10ea63718b0485af10cc57e82d71c062c542e28b0908662bf458982d71c062c5415083b9077a0ecc5868b07075201d403686cf15fe2c3c387808701ba1f9615482fe8e1f2c3403a8e450aa6156c6fc43a988be11645888b0b00fe1f6a16bc3a905ae0aa436ac2a505fd042e3e4810a875310cc57e8b1300b62a4c02f8075059e1b5458692e90e1e2c2403683b3160e00ec1d48aff00fa0a6410287db1622117c06e8083010e2bdc58584c1087a0d4c6b58af48fb70ecc58383bd161e016c5498f9b1d0d0ea6036807507521b3a387c43315fa170c2e2863116291b56589813b162a171499144338b862c4c1538f631ece10cc5868e6f05ae0a2c30a8dd5079e34fa219c5c316263d9c57f80750c622c541538fc90e1e2c2402d8a930daa10cc588470f854e016c54986a916551c2e6a682388dc70ce457c404d809a33c202dc05b16251b865808afb0c670a9498642ab8eb241f202dc6e300b62c0492283d3161a4ba43858af90dc22bd497c8231887e06ac0a68231001e4aba118c14d0461016e3858af925e60aac02d8b1485570f4c586870b15f201d47a882ab16123cb4585405b879a2c1c1e98b0d0e162be41e08b090c663cb4588805b16151b86964870b15f201d43708b0101fe4bcc3f282ab0fb62c54588845b0e1d1f963858af925e22c2a3edc6e116021c2c57c92f300ea0aac58a83c1079a18cc58342ab88ba0aac97746e18dc21b8e1e08b088dc31b841e68b068dc30d4421f8b030e162be41738b0507361d543988e9e846306ac11846af887e37ba354c6a908c22c4c258c4b11add1aa615180751f91106603a845f08320a9c1518fc8883312d458084c1257e2bd47878fdd0d6e1b6c20c46a7a5d20acc15682b5160a2bfc58a81b700fa1ab220cc239056604f40db8b04856f052c97242a382062be4083829b961a093658182e905ca2bd43578b0482fb113414b930f049a2bfc03e817d05ca2c141748af51e1e06dc957424d9ece05f20b1c5d10c6904ee0b18101152604ec5808b1308ae3c340638dd682c704ec5808b1308ae01d40b18afd047e22fc5494163856a174c7e4413b96263a342e98afd07a62a4c1e783c5161e2c1c01d8b03214a2be43e4824d047a2bea085d2db15f102de0d78f4c8167041c6be4011952600440598b0100da2c242228b0b00d62bf458180d3018610ec11e8afb05ae09fc7388565083211e2008c0b700ea00441558e08816f021c5858b13088a4c8a059c06b1e19004657c8a931602052c05a80bd047e2bf40598b05064e00442a985671bf6078c587800500431c0435d87c880232be45498011017a10ec03a8551027613c4085802115ed02ce57c8a93047e2bf400880b7016604ee8048b0b088a2c242ed92bf047102ce08580b315ed02de09b843b00ea159c1ca8e470bb62c242228b0b181a131a059c0bd20f213c4010c1630275004615a8f0c801b00bc3f28b091cee2bdc006843b0896111421f8b1116162c3428283f508e24022006ce7715ee0a8c57a80b7021200840138075001a2c440598011162a3d1c23180dd05362c347808e1d02022be45808a930296410214dc011162a1a9c57e800d16220084013829b15f21c2c7ca86ee853702cc0088b151e8e0034588829b0fca2c241518af5016e04240d58e8f1ace41fc5494011801a2c44059829b1cee2bdc3f28b0905462bd400d8021056e2c0470e8b0d00222be47478d1315250046059800d16220adc58082a315ea1a9c57e829b016e1f9458485c5002239b458242b78d4e05f69668afc81671a9c57e87e516120a8c57a80b701660adc58a85c500222c141548a3e81671a9c57e87e516120a8c57a810901664c3c58082ab054a04fc58a8aff0dc617140be42b785462bd405b8109056e0ac45828aff036e3802353c6a7055a2bfc03e80b7054e2c0498782a315ea0acc58281b702121aa2353ce7715ee046401682390cb2173c589429b8042009c03a80df25d2037422a8b0c801b003457e86a705660a8c57a81b91cee2bdc05b81090dc21aa403e829a8dc300b437046a7801a2bf401686a7261e2c0415386e18fb6170c11c46a7960a04241518af5037202dc3548f471fed00368348b010fca2c243538b150b8a1b841518af5037202dc08487db001a1aa2370c2a315ea04241528aff0dc22eba353d06916020a8c57a81b9016e042415586a70d523d1e73b8af7005e01fc7a38b0aa0d30a8c57a81b9016e0424987823f15261c2c57c90691ace41fe0a692b8a0d301f457f8e7715ee0a8c57a810905fa2c145d78e279c4e3a7a7a3c45d02e60ff23edc7e516120a8c57a81090042009c03a80df25d20374586845508a22c443ed8b0a9cef0574151848b02352cae2298b0c8173046405c47e5875a))) (q (q (ReplayFast.packedGroup 6 0x305e2989286981f182c3554c0986121aaa5f9c481230637025eec5e71f452f5e2ff902697ab187c3108a7c975f18844994b9d8b223eaa0b3c54f02cd2d26185808b0a46332c138490985862422385c6070c3e439477244fb8a2a13ea159c2ef05e20acc3854b4397be2e940a58ad0823f0f9408f85f2966b0bec7cb4b338a3a24ea595c7130e72090c195822f17392c5602083712422023a3dbc61f0f6d2c4e6ac869a962310fc7474b0f83560782586c38524c52c2e26284c302823ce24cbc30b0612265a584cb1917692c1e00e802d02692c160638e5c960704b409382cc815b03dc0564b01887214a41fe84308daf187c89c45578896155c1cd928909ad0fd622883f480430084631404382a638f436b804295ff111c77b419f8342013c0cf4afd80aa01440d14afb86da421257cc11522091b463688e3905fd2bde76a82270ba52bd6089817495772ccc2038bf29573044c0de8174956f03dc054c04f01512a4e5128611138513e6288853b1eb213e253fca7f15262aec11e8bdc9527090411d8ab894ff2f5c55b823f17a928fe016801b04592426305862120ca422a482c4670c7d22fe6228c1d047a2bca45dcf6705e51f9633582c91b911f8e1b690508fb7408436547ad844a1cb609682e28e3b0b7c1778225028200ca38dc66f02b21b9c3ef47198436183c16085a712261eb43a087191b8a055c124470f875a3faa377ccd70c811bb61d684e309911b8e93e927e84bb021c22d8f428217042c5a48b3504ba2d0a370c47103f91b564828909099e2442354c1bd03e91a9e53f90e889f70f9459484fa8c6712043308f1d095613341b591928c5f11fc8ca45db824e3c422eac5ff23e1174e30a85be8a0305a420c44ff821e382a258c36b07c6339a21dc2e306d646a2219c30722dd106600d812724190ea610f918a8747089409982e2867f4a74290851d14950b5e16b80328023028400882d799660df492f42ad8c2e0052151d1f523d2292a14dc65f1e4d0a4e30b8dc2849b11040dd875a8277044c6cb410b821631241318c168217099c1308c0e80eb03c4735405b8a5210e2008c0810142448a006c4211ec10016002805b1526003457e8293053e0a6411e8b01160a2bfc57d8b0306660cfa006c00d15f2001408580c100b62a4c03a92d1160a0a54984829b1601003608581031602001414a8b0505260932002c00d000a0044584810b0192031c03a871b162a2c4c2e88ce4801b00140068afd00b61bba006c10b00b62a4c0068afb26160044584805b152611042218b11162a176c20c401182762bd4085805b087e11342258b0d1e022c540088b10801b082c08580c704722c4c7f385d3258e2c22002c00d000a09369688afc800b003409d8af50216037c02d8a9300be08fc580810315f2052c0d582a30eb61adc12680051acd0a8e03e807b259d093608580df00b601c4549400d960a0a8c57e800d0016000c09d8af5036e042c06f805b15260934580810315f2052c7b28070849b003403e8aff001604ec57a81b70216016c549824d1e022be40a58e271b2909365898f670ba64b62006c13b15ea06dc08580df018e016c549805f1afe35e4156824d001a2c04583824116262bec7f38f551612170c35742ad8216037c02d8a9300be2c34780810715f23a74580400d80b62a4c08580c30182003412682d716010936085805b1526040c12642a382762bd458281b70216037c02d8a9300be0a8c11e823f15f62c4c58082ad0eb6359c35b800500e10ab6085813b15ea037c02d8a9300fa002c57f8d9520c2341458386bd23c90a8e09d8af50216016c549814b15f2040c80f413ba5aa2bf41d482a3021604ec0818af901be016c549805f16060b9c58281ad053e1d6c03e8aff07460c8415643a982164bdc09d43a3a5aa2bf402d8a93047a2bec09d833f84e60b52156d2d515fa0a8c396810b0276040c57c8313160a06b445d42a38216016c549813b055a0a8c57e42ad8ed21adc085813b02062be406f805b152608f45898afb16060ab4587815723ca2c1c83082e705fd0ab6085813b02062be40838b0d01be032406180c1001a12e425984b71e122c2467f8b11087e3b1c2ac8469160e0ffc7e78dc682772c0496a82ac8217042c09d82ad95fa016c376417d89fe05d209dc10b02760a3c1568aff02fa2c3403e80cd16260ea458483a3067d0ea602d8a930baa1f6c20c8b10867f2c1c02d8a93160604ec15a8b1502fa2c34221805f06a20ba457a90550d4d05f609d82b5162a042c02d8a9316262c0c1dc83cf078a2c245878b07067e05f21d1c06b00b62a4c00682d784822bec15bc20b1d8d04ee035810b261e016c549805f00ea0adc5868d71161601fc16b8b09088a0d54120813b15f62c0c58a8f5505ca0ba414b85c3160a2bd40db8d7a85af4bd415bcb130216016c5498075056e2c2416b85c30ba6173c58a829716060b941748b0515ea1a4c32c81b716221fac585845b0a02351216bc10b00b61f8a15bc4b10baa01d42308fc88217016c5498b011626042c15b8b0d05ae2bf415385d50d510b5e16b8b031602395417f42d780b62a4c11e86e0856f2c0458983b902170b5c5898b09056e04ec58a83a9078a2c1c1a8805b15260f14583803b079e2c3c22683a30eb21afc08543a9856e376436a82d8856f0adc58482d700ea2c3421d8b0b0866) (ReplayFast.packedGroup 6 0x33c40638f5507aa0b741df870d0532384c6c982b704b6170c06480c11b660f44033861b0bba166c1668b8d16020fdc08485d725a61d5468287ef027e06ac5e345d798fa1d7c2eb86c90dca3a0c3f78b248ebf01846338b57193a2fdc14b844903563a5a2ebc5d709e215445bf813f0dba1b0c7418b588baf1d7c1f4863d18c90ade025820b017233c40638f5505ba0a64709827917120c1214cc0c107aa161414c4139a0222e4a05cc20b056e0b841058231172e04e4172870d0096019c8f68301017233c406280c90bae41ac70985dd0b364a6423283d71732138c2a845d78bae2e4a5ccc1372032177255dcabb17f52e1e32e865f14a12e1621e840308d236f40484b6389d214b42564139809633c408080c1041608c45cb8e0f0b861c3403383ad172616541668e1317fe04240d5813f0dca1d6409c8b8520fa2e1a09cc25b009633c40808d9302722d8a5cbc04b0416019c2e78cf101822e4e92790d4971f29bc53d8fbd14c52d9632c848f891e12340194b199b9e2f92386c70d05d2012c67880c71eaa0304105806705c2044458c470d809633c40638f550e1a2c7e2f587ed85ee0dba386cd93009633c40338e0d0182031c0648f550fda0b943868b0916ca0fdc6c78e130c2e0a22584c3651d891c3638687ed05ea2c7c0258cf1018e3d5408080c11b263834118820b0432019c2188b0901720f5c26691cd0066046486992030b1241d45c78b9313c92e3e5c9891313bd02e61d380b900651c360258cf1018e1c345c74b9385922eb25c7c067009633c406080c71eaa1fb416e8b8f163e04041188e1913952e3e32b8ef6963f1fb4172804b19e2031c7aa80c10416019c2e783011632046432c4b19a39a00ca584cb1916122c7c58d47ed8fda2e260258cf1018e3d54060806717122e36166811305c12e260258cf10182082c0338b890cb11fb60258cf1018e1c343f64b8995f20b823f6c5d9009633c40638f5504623e84709825b05c247343f64b1f881a2ef23f6c04b19e2031c7aa810101be03240608d931c1a383c1058f650b9e2ee45df8bad163e2e645c98bc317762e2402081a908860a5c3f64b8987fe2c641fb8bb5081a2c6a2ecc04b19e2031c7aa80c1041617641d38f6505c12e0630b86e084630f341184b7f826e06ac5cb81b917892d9668e929907f90ade02582b6968f40d43a842b7a3f608e2118d1ff1eaa367c15b83cb076a012c83582310bba384c34786170cae166c70b42b787960ed415b8137168e04542634b47809633c4105806701823b1a15bc067168e1ed408880c1056d2d1e16e8bb084633f3c1da83cb194a17742cd8657078e012c709825b00ce383c1708e0d19e2364c17282e901820324180905b02e604241fe823117e22fe45cc8bfb036e0802118c231177e2eec5d98bad163e110c03280791c0108c65bf813916ca2d8c5ac8b4704612dfe5c08b8f171a2e245bf8295046132960258e1304b632945c88e0f05c230146c982e916ce04e45e14fcfa0d60ed47cf4ca585ba325214cd06b0b2a0d847b2424f8a4a1a742438543194a1312102c2050532093a601c14f18052f260d881ab17913f2632b90f72236141a7d5c5ed06dd3e862f4906a9f3711741fb4f6f82e6123c08d4ae3810a2b8a3f9c07b0fe502de21e80f1016e3612205c40b080217ca7b2c067009249d2650d12f0a42147c4b24c439942310a7b0c481091e04d27acc3771821341e6838dee9ea301f41488d7e8ebb39b43ae8c6c9dff42b428e8efe9e9b147c1b691250fc53d1e7a38a330c2227427a3c60f0c1a26b2302d19f13a2181453d4f438c121f42604c60718113ce623386469e5b133c32a4f278bd2404a54bcb6902a6053454b4f218282046a652c581037e3292787cf0f0e013c6603d84f5088e3cda787c6df1bdd3c3623f8334994b32940f985809e0314748964ef782360b32776c2d905092dde5bb885f17312c4e30f8b129dd34a7c2908519129d3a7e269910a9d3b29143008a489d1f181c2ff892e9bb33764500898103aa24a26f9c1a91be53a36305921a99cb18346724b9d8cca2e72010c03b004108c607882309d0f17fc9334d1b8c0e346a73bc07d24dd39c6292912a95bf00b456f409b8b42026a279c5a109e539b622290049cd710049824c178d42305a697c6171a5d34ee13b8d3a9cbf041c72f4d91837e364272ec0e12455396622e8de49cab137c7744e458d3a431255bc197156d2ae60c78ab89c7301e490c4e2788fe49aa70ec0fb2505382e03391e284cb180413249078c16241a704c611249538060778e9c95bf006c56f4c118a5230426b1c52f1ac5104e28d84129bf7154c8e44df98c0244326fbc5131edd025e04b90be9a7b015469e4df381c64a8a6f7c1b124a9071e1309256832b071c766417d8392044c0ca817c86770cec34842b185623b0a6b4c14d1ad104a60978129059937a6297861308e20e142174dd99bb2075c0ee89549bb3443c4804d498a360db42678f189a33135468c8d489baf076481f45638a36158a6ead2a90029373e31e8bee9b9318f41984dc78bd63e826e1c4ed109536ee30d889e9b2f3d9c17f49058c1224126bec1dd09a2400a6bdc237042d35be3328621116e438a6b5c65f1dd90d363508531069a3aba6b3cf210cd534962988d249a9b188465d4ce58a3e458a66bc3ad08fe130a665c60b1f1d)) (q (ReplayFast.packedGroup 6 0x416a550c0171f612a7e00b8fbe8d9f005c3674a9d802e3d1254dc0171d992a6600b8f34952f005c7a44a95802e3aa253fc0171d9d234e00b8e06919b005c67d48c9802e3942461c01719b5037600b80dc90e7005c65f4033802e00ca437c017196520ee164882786120754198482399da026a40fc2192029207622084688f57147c1b68ad70c9e19443d590509027339477146dd89a61b72404c0a519ce068c1f191bc8f9b185c052828a8c471ac430386230c81175e1f285d68dbb339477740af815e3eb402784aa8cef02bc322c04f00a20b8a2f8c52722e10df63d682ea86b71f344824337857229fa197c2550a6e0294197835b06ca3a22197c017224600cc17e913485d7005c78d8edd04aa123a0fec61303f90b4e1be8d50858f005c0968f78857b08dc2ef420186a20dc20a4c6131c6104fe29c903a81ab321461a85c51925034e3508d8881a314e460b40c38f4a46a2036c11d209101ae19b8690802f005c17a8fee80cf0b7471d916080bb134c0908f4c80471be40c640179076008c7f7805d0cee01b403382c90bd2230c30380170e7a1ac4320861f11a5005e41d805d059221cc187801700d60cba036c05d10e60c3c266883b0cde1f843a0806d05920cba036c05d1076005c035c1dd09c60baa034c2c92521019e7f7802300ba19dc266883b00ce23341648bd71191019e41d806b00d21dec179405d802e3fbc41d80d300d2019c02e806d05ba2a846df82c900d2019c572920116f901b602e806700da2b2c4378ff315c901b6036823f1fe617c2036c05d002e034c0358b6d181636fc4378c2480bb005c069814905a636fc02e85f1047e0904561405d81a605241698dbf00d601a4033805d1556412c554405d81a6052406882d30c8a36fc06181f3032e063c0bb80d5002e20ec036806b00ce017409f8acf15a62acc54a8ac3058e0af403d81b11c421b043ad843f153215b456a413f81a6052406882d30c8a36fc06181f3031e05dc033880904762ad408781b100ce01b4570813f04021b7456486eb02c213c487f480981a605241698dbf1076019c1648ac48c8b005c069806900ce2a744048dbf0c8a08ec54d480982aa053c11e8b6a85a7052400b8fef01a601a416e8dbf05a619140aa814f16dd19160348067153d052600b8fef00d2019c32282dd152e0522322cff3002e01ac034806714fe2eac0ab814d154e08ec55440d5802e20ec06880c300d6019c17581fb03ba19140a480d51fe629fa322c83b002e0bac0ee80d1018607ec0348067157a2a845b680d5047a2f622f8c01700d617c40a78c15047a30922f8c06b00d22e7c11e8ba285a70b2441d40d585ba3fba012cbdb157e08f45f140239fde01ac03380d301860b6456682dd10760b2403380d301860b640358b7b002e01a40338ae7028e2eb200bc83b01aa034c061806b00ce009400b80231026207416982d90c8a2b3410c822d04f2185c41183f7059236ac63885f118911dee18788008c8b20ec41382c90bd6034c06182d91026207403580672052208c30f8dab185208f457442d3904e204c40e883b01a6030c035806900ce005c011864510120b4c11683070582086c56685eb103e3d043d28b2a8c8b204c41384e70c8a42847fe869d0aca33243bd4827904e0c3c4394ad98c02474a413c8271976187c411481395b23ff4413806b00d20bcc18788130a723fe426686b490272b647fe806b00d20bcc187882705d63c2c80d84cd1e4a1ad429d881295b32f3456c806d104e3c4440488030c3618847d0881e95b32f347f784e301a6030c16c806b00ce209c33082dd0cd62b343ea85e9196e207c7c090e2954b10fc1cd4a9980da01ac0338ad908962b4a0a4c06900ce2da4552814915311c36098870c96a317bc1ee486f80d6019c437461d8cc617fc30e8d66964f029430b828c964b35946f74ad78c1a3522543c1af03c12196296909690b71804716483b80da01a441d82eb10ca14e429d885b090e132a432c83b1ff6133427388649077138c41d487380d601a4179486f847621ae1208ad690cb21cc33086690faa32dc8ec886e907701b40348f0b202214e45438873238e1a7441d85ed10d635bc4324a87950e43e44354a8780da01ac6dd85e483d707ac4de47ef80ae489a3afc5ed071213b433c868b0d1a2a1a386c5350959102e205863e8bbb475c86a45d9826e132a2ebcee51e5e26aa15bc6a10b010aae531853b14dd0a6603c807f164d08c60418cc516ca2bd205bc559016d02e605c82dd009633c406082990e1a04dc105806704620f0409c4231809633c40808299046217641eb42998096082c11880b91aae33c40638f5507aa0b741df8e0d0e1a0a64709825b0b86037c0648d9307a20aac5c082b70c3617742cd83f70bae18f43af86c918a63a0c5a2475f8eb231ac9178c708baf018462b829717d6322c6408b4f0356112474a42b78e1a04dc05c820b04620f540258cf1018e3d5416e82ab077e383417782991c26364c5c0825b0192366c2e185dd0b360fdc6468c89245e1d443618c8318ba3a645a842ab8096082c11880b91aae33c40638f5507aa0b741df8e0d0e1a04dc17782991c26170c06480c11b260f4403382b70512175c3af82fd1b3617742cd82cd02120aac58083f685572f2409f82010dca0aac64c475f9b3632222ebc0b91c1a012c10582311aae) (q (ReplayFast.packedGroup 6 0x1c27a2c25522a92d8e5b18e791e6b087c1714f2f9542174a786c61716f523ee5da866a91ef23dc26788fa8713089c1c48bcc9e17184c1bf8c109def0b7c17f82191f313bbe11380e49dd714b443e4ee385be087c7034dc3a00e2ab41494d538d4634ba642c9d907ca279a1c7cf750c2a0e3a582cb05152931a610c836b136d2ad6184830712750e3e9168ab481cb03941c78c85205d25864b0895a979b3ee41d18af692a3254488990b113f92c766e18d5290470384634416f804e05ba153c2a717990b5e09882d685d72c74175437d963a0df23d5c4cf0f55139629b8822849f139412741c781c2071a2bac5250ae939360788e4c962303a45884edd8bd2484a387c5e90e1d34963508d24890b3e2c24242bd8b3a0af276ac52b1dd52b7e0178ade853301ec14c4b878cb62e1a562c89115892bee3068afa9aa714cc6a94ed38bfe4032634c04118d11a0632b8680823f180c08f4ecf81de4bb203ac1af00e915d6345857495ab47b456a4e4d887e3932732d1ed1cc92bde7ba8af695af47b456b49b78f9a3b4c673495192a223740ee897c93230c2c4db494b93260c2c4a549499d9e252418589909d9f0c1c18489389d9b3b344ce830b12a93b36183830912893b1e1bb86e09d53007c051805722213a8e6578e9b80ae0e5a74ccdaf16f61f7274bce791f193a56524851d12dd2a9e82c8aa69d1345ac7444e91a2962912744d1b714913a0e74189790a2a258a741c5170a46288a6ded1b31b7a148c5154e7987160de45ed886f20dd395e5e9850f10f2394625284ad09062f6a71fce3f07ad390e271913c90130dac404459b93660c2c4b543a7a26219621b4c59b074e0ddc246836892ff138c4bf4e3595422bda16dc27d05b536261668c5699af137c66b4d679b12148c6b34d7184aa085a4bfc4870a8644f2217c5290c2e10e421780a3013a0fbc4488ad692db25b428c852112fd25b6523851d12d92586288895c913735c444d89609b4336844b7851f12c53686290852314310ad6909870f056a3682716d28b01b912a626f84a89c4f05a40194e0186020bfc0b28e3501b902561128095051905be17f830104a605bc06e4c67898a0ec42654a3da2da285428a8a3c98cb38046334bc588fa3e12513cbc518ca289a1eed11b17420f72633cc6712d535c644d896c990332046b8895092a7389c4a1830712a5389e184830b133538660b9919a922b4b0448a4e17858e0b8a703c2c705c13806290851f12bd37ee02a80329b7f0b7c6df82e09b9f134c4b44dbf947e394a6ded1b3130136ce4ef852312a12ef694d8bbd14893696274884a9b3f1e5c8e944a78a46463a242c5350262425476584a7090a230a2eec6171cad0e062ca847f09ba389c78683810bb936264ba851512bd35c618589989acf145c50f4d6583de00524ddcdfb22e6144c4dd4cb39ece32ca6a8ccfd026935260198ad3249d34f643784a499f718547584c7f9d0a446c5f14a2998fe28a428f8a4699b70c3c7c84cc58c2a3a4265fce550256322a642c597190932ce11c82a7050d329627191f6993b044c1804c99a122137c29384c5039e390a493c8df03aa07644934c8b9186165c5594c858b322f6a640c307061225024b0c51f12c131fe28c851b142d31f669090d2924b0c2c0c34915924a133c48a4c7186f22aaa635c30f1e0522ce30688b298cf148c50a4c658a3e291262ec4df08fe42441d784c282cf121c0b34c5789021962624c31d1891314e0b8831f0601312618f80dc97b704cc5ed4c299fca0fda5fdc2c703492fe693484a697ef195c25f85e083e321cc0f880dc87c321cc1f04beb862643c489b4be585ea330209cc14102712f8e2a19146969318445a44bdb825600ca5ecc5250b0e16042a38872979b0aa41764bc98c12477a5e3c2370bc12f1628d85191429048e3048122977f028c21c4637891e233a1d5c5e1075618da5ded29b0a4225f25ddc309193d2ee624488ce976b1f5465b87d71ac21b5c739887e9767044c09a4bad83ae158a5d5c61f12092e8e31f829501e63a6a5cfc89105fd2e6626e8f0c972f14947584b93814a14dc0d04b8d8d4633625c4c6a11b492dfe30d91d496fb187c4d54b7b8c3e188a1a6c1ef1f120d3460b40d181a222d2404c53710112dbe87782f296db19747bd4b6b8a3a36da3c2c78509f92da63d1879722712d9623f88ce96332c645f544ab89560b8c2428483044a087c0194b4f819203640f94b4b969e2d94201840116952d9663f840d16992d3e5a78c8b080e320216bc535014a068c0b48e790f5a0b8c10f82d6802304c417f8ecb209a08340084b59850e39a41454ae3960e0b8a0bac17515ea368a0f8c1f10b0d005e00b8ae28273005c09c4231802e08c25abc01716c9123e00b848e9657005c5c945dd802e1772585c0171a7904a600b8128832b005c0ca434d802e0d3257bc01715ed097600b825c8e3b005c38e4af9802e2be2166c01705992c0e00b8b0295d3005c58548cf802e233a008c01700212b9e00b8d7095cb005c7634ae1802e3d5a059c01701650b5e00b82d695af005c94c4ad5802e4a52569c0171da92b3e00b917c9593005c86a4ac5802e4872561c01721c12afe00b8f94957b005c8914ab5802e3e1a556c01715591a0600b86809567005c7c94891802e2242555c0171d450e5600b83949553005c8754aa7802e) (ReplayFast.packedGroup 6 0x174c1718657170237a4027809d15ee044464e8c4908b2116c265449980b6085c2e98599179a18542ca8cb30b823fc42c486571b5e1f743ea87af196e160426684990dc63fcc80e85390732130a2c0c05b042e3fc46d787d70de62f342e985950b320b8c08e86150b8232cc32b8581102605745d9804f198a0a2c15c82fd05e604dc5eb8dd90e3624a448090ad11c1204e15e83008b03016c10b8ff10ba616542cc86151966170432b849989320af618782e7057a22d224cc30105e631fc87742bd8a72309210bc36b00b60b8c08e8057071204d45d98d5102220c0418783850b2a226c10b84cd116a14e467b42178cde1f5c3ba849d202632ea02dc05b20b221ac10b85bd0bd20af21d5cac517110af602d8ecb20b221ac10b85bd0b7e1a2c347861307560b8c15e84d3093215745d78802893323bc2e388f087570b8c33787d70eea0af41d3851f10263b7c18790f3218228d215ec0152026227c65d8539061e0c040c78583079e160210bc05b042e416443582e3024e17a455082bd046e366c1d5421786d6016c82c886b05c6049c08e82df1d96126486290ff002a2a8410b8257173e36bc3eb8cb92292204a65cc7751972126a5cfc4cd20b2404c44f8cbb0a720c3c1808165031e428246cc257173d12661b5805b05c6049c08e82df20b221ac87f866f0fae1dd4550821704ae236424c8cb988f6196246cc05b002a14c433787d5196e416443582e31d96404c3308695197214e4187830102ca063c43985830afe1a2c1e485ba90d7165c2cc8e16902740bc2e388e880b7016c2ca90e924062b8c79280d680b743a4365866705c62c1c409905523362ecc027805b10d6184c878486b8cce31fc47588d9061643e202dc2e321d20b7c583881323362ecc02490ff0d960b54566866720aa013c87b886b079e3f74309805a9fbb19bc3ea8cb70fae35847ee90f8a1ff3d9c91150f9913646bc7c750f78bfa46bc878c5290dc238ca875c9530b8e3b32874c2e3026604ac82c8f929fbb254c8e98ecc90272b8c7ee405d80ba134c32788129137226c2e38da0a1cb32bc73e50e195a62d5a2e6c5cd2021436e6c983d3086143566ab83de9ddb021404080c1019a3bb2862c613218542fe2ff89868e13364c7068288840b1c2410250b592460f944884c1195ae0ddc6084f0186123c02842c2c9210942c65198a6307ca29ea852c307216909ae161826a96d32da480a40d7a336035c65a50a190e615fa84bc305223205d273eccff1cf9425657e920ca1173e2c09884ab07160de479a80329d37146c28c89a085b7014416d448589be12126e7ce9b256e0b8a46cc8d909aa373a842c2c3133d41fe83f897b0a2a259283fc5230a2e289278ec5e924e12f6e7bf8bd317b63c727d8c8730b0d310616f821f1f61306e296909495df310460d8aef047636a463a456394de26240ec8a0886b70d6c2b1473b85921cea1fac47107e941f6525836d145941e60998b64a03f182c80f4cf9872a33e2608c61720b20bfc56b92b104a62aa46084d6d8bfe35b2835cfdb086d41a64c4851d14dd34d669a86aaa0cb0ae488e5061931a148c51b43e189c60f8282dc87307b141565839028a0a30484521504d94a213445374dd788ce375a825c03315f204442625041809e04d276cc5891db140fe79291211d0934f60958133006632bc69e50359b1a428c436502fa2f2144c28f8a209a03193c680493b9276148428b89ae927724ec289893ca04f27ac26988fc830f07540c3500d8c1a1a227fec61123bd260e7fe902703ba260a802d005201a267a814d19b01ae2bd2806d0052019409e4818ffd12ad4086471851d1255035e06b82592231407e1839234a037148c045909297b70de45ed5019820e1b3a7fcca0f0612263a5b9c61f126d2a8e7fc88e290bf2dcc42f8aa29a7b04cc69e4d9b81b6366c8a050138c3e436a0cec28b033a1a421fcc01f0062021c5ab83f8a01b0c244a34fa1a5260a1a55acfa11486145c4b8494b956a252a802c30b060e255a7fec1d703aa280a7fdc6090c0e28ca437c86f1d2d3fe649581d912053fde28e8a1c9a0319746804ff3a3b2438c53884cf14a53fbe4d591a50be50d1634683450341309626283bd099530561b084c6981712cc1784bb98a9215fa5d3c2cd0bc92e2e31888be96ef19745d34b7396ee05440a58b729707434c5dc8032955f2e2c95e8b8290bf217c5574017842e005c2f24ba784362d22565cbb30609053e61a814f174921ae4358ba7159608fc60a486b984a21ac6054d5180ae35427f5c2770609098e6038b3704c6307a7f3c02f003e04d27eec2e32336015c5d943a7823a0e9a7e7c0c701ae07d27dfd05916ad32ae13991dc994f32ac63a863d194d3ec65ed82e09f5b185c8294fa18a42144c4bd4f99820a11e27cac2df05c201546774e53875a131c16f82e10916394a63fc4e318fd3e4e5698fc48f071e0c3354f878a36145429189729f0b24ec29189a09097212c63f49a39346148c28a893c934724e428b89a29f031e946b08ee5247a26aa7bdc5170a2a25724eec9dd06da27a27bcc401081a2d7247bc8f709aa134c4f44e959d2a146429089809eef02140408f769ecb1e943ba85a50ca6126a404c655208e04744044f57810a02041454c698b1a3cf463490149d233a448a5851314b121e67bf88789e9b147c4d24f4981da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe546e14ed98f4a18ca2bac57515ad365e8e58d9697c313445f04ed7844e016a74fc62910fe474c18787b905da1ec49464e9b8f8a4882716c60f24a137b616482c3133115f69238cdf0af9317e0888bf1995e2c2a493c4c70992121c68648df91be249c0eb89fe938b27140ec899897d341644674afd944a28b46fb8a1a86532bf482f432397d20ca41918bf097d32fa41928c5e9a6b181c69a4dd98b1a330c3c487a7210d36ce7d292789b631ac46bd4da586da1c2a6cdc4e3182d35ee32f91508823197430887a50e461e7c7ce841104e10ade2a18525056d35c625e8cfe9acf356476b83e885073ca414185649ab310f420087e69aa3040407a843088971b6c3a7844b255a40e2699ce3b2129239616182c911c9346616482c31325340616090a499ef036c6f64cc78c26331a67acc2f089630da632c2e100aa088c6328ab297ff2ffc602863d17d12e3e8588b8e99cb2a8412a91e697af09545eb4c9988b6154264bc529082e388a642ca95051931c67b38c5905fd319632b8597158b2b140194c3d8c2a166411085be97c32f8478f4c25a18243cc35a853b14c92f8669986549773187c4994b5789ba18ba599c465120d2bbe29085170a4629445318da514652b0e2c88f7295571f14044872304e1277e305862113bd2a9e30589df9ed24942459c63117aa31e233fc6591e1212fc1ec467d8cba22ca27cc47d09f1033e803829306d60f8c86b40cb81961a7433e40cb9efe033c06584e11a9e154433f868d234e0ecc8e049919606087c5ab44b18e1612c47694915922a26c4290893e92fb1a144b5cd591e9525867ed83fa825f14d409787ef24bd257e097838b24bd12b667a849a87230b4c5558391025e12b24aec6211ef9255674d8f4d136125467ae8fa089073e1c24149158a322cca241c96109063fda38dd1f30e35080694282009217122c79048e1810a02041444115a5863e5408a924105e12376051838717011c7616f821f05c23f9c7ca871d1ab60bc243cd035145121a618982ec8e8731c456140a18a6e028485e471b93ce14444f446e781ba2aa487d46d58cce3a7c36a45d984363332265cc970b8a30f2253cdaf1e1a1f72202d0590c2e101482c846b08e622449588e2c885f094c06e44059eb210ba1d3c12b20f108f63a18d8482f33cb46fb81791e3d074e265895c82b726444b7405d8d96016c02e815913be257c1848daf0fc21d0464c890a82b3056c0e9815900b6017411e82e31f723e3c1849059130e36bc83c87d70faa48e44c2423d9ace212c8c2415980ba016c63281d30d96056c1718ae3023a3f9c7c78daf047a0c243eb87df122a25444be896b11ba1dd4373879d074e400c0ac86570b3e14e409b8db0847b017402d8c651f1e0c244b588dd04de31fc4ba41d382b6017402d86850bfa1a0c3019023130e36bc17187d70fc224bc08e86f30e82075441390650319056e02e86cb00b621a46d9815b08fe281c3018daf1f1e1f5c3ea8c811ac232dc7dc83a323a6233c502415b8d96016c02e8db313d61984813866f0fae0b8c3ba88fd15c604747f38655092e0e9c4fa847b0b3e0eb463f895113fa3bc438d85390bb1017602e84050d96056c18484a682b7198443c8dae80bb1014171811d05be1a14365805d0612255423f8fb90266416446790ff09be2a9c0ad823d06d6074a11ec4df15dd056e0fb8dd9130223844c58daf09aa45343ef8be10dce08f40ad4aa79f8a4164099886f109608548aa4955880a017418488fb12de1b74470405d85be0b8c3658aa700ba11fc26f8fb920b241e487f895503a60dac577cbd30b020b9c5dc4955823a25546ec89011402346426a8aef0a721c6c09b8c2480bb2a9c36588f70cde1f5c3ee805d19ca1ac45d589e8954f101417186850d96321423f8fb902662e641b58fc7154e074c5054c8585c604743658c7f22aa092c02e8cf7190a3cec6d74cf786da2bec3288f3c80bb27bc4aa805d120118ce5cc8ed91f89126e1b6849a880b101436586611b5e21e431987e10e822ed44878c9983aa308a43ccbb513c518ce5da8962894f23ec4b144059a02183467b8c9910f23e1c3308daf09021f5c6b08dbd0c663cf40958133080a233c7da84a699ef340464c860d1b5e1f5c3ee8d610d62212c7418cf70b1a102a680cc991b4223ee33088fa99ef074c7414cb98a462c5264cc60d1f1d24e67c2851f0a4224e24b0cf8712c1212e26e884a97af16746bd44838a223dea169c48305a52f362898ef8977311fc64c4baf86123bfa15ac5e905691e1628b8784975b06d478c46338a4e18ca493c321124d00467c58010865f02141974afb8a3e2bea5cfc2c316912e16271857e96df049c171440b8c3e102a1becbad125d04fe1be813f1dbd2c566808db688ef0b0c79c4409881203b458a43178c360c5a1d5c4e32266305c23b846f0a9622441d54ac582820aca4d2cfb10a933f542a48a7e846b08d4659492981ce2e1244dcb4f1771161e32b82b28b0717fc92444af8b0612bc2c348138c2a0a323d7d0c121e6262a265c30b13490e3e2918414842f072406e405b80b60e3c10b42359ece08d45ac438f85be3dd443585db071e17a424cc5d321fe35c455042bd861e0b9465e42178d96016c10b85d30b3218542ca8cb30b82195c7f884990996199c3518d2f057a16065b783008997016c10b84991eea) (ReplayFast.packedGroup 6 0x1c6e08081070e351fa60808107186237fc617871b87723c1a20bc3b7082d178617e8bca8bbf071c603825b0acf0ac460f4417985e1adc36d844f089230ec20b844519ea30c42b384b7174a37bc2e9d0091795105e35b874f0736392c636834f185a30c420b8f9a889f0404568810517be041c6108157186a0f3c75e444982022b4407d8b37006a041406f85d3186a113c61b844900e212c625b8b42889312c4617844d089e30dc0838c21052e0404568805f01f62cdc03c810517be037c35b84490eb606a45e544b18ba630d422784b5186d113e2e98c350962041c610861b02022b4402f80fb166e04145ef844f035e3f7c6bc86bb0b8b2b4472e8b430972171461745d3820e308414b810115a2017c07d8b37006a01e40828bdf01be1f2435b85d3186e113c0d7875a8ba7037c083810101f62cdc0828bdf15a200d43e48ac70d721b0c61080c708922f2c0bd81c7011a307c12d8ec288931ae436186b7096230b40838c21052e0404568805f01f62cdc01a8079020a2f7c06f84491d9e1d6c61581ab174a02442038c3118c205dc0e385d28123024413085d385fa307a224c0c5018e03042268449185e30c47ec8505072a3432258c10718420a5c0808ad100be03ec59b803500f204145ef80df075e30bc22683c3186a1f2435b875b035e06a40d58c3717962e945638117018235c457242a38cba181c3e841e38dfa03ac2ad82c903c509462c680a5086a1194258422984b6005208ac11504b6174a08ac1150bbe1c6c2e9837f0c2e08a415185e11d2108a608a816d0a1e3db408a85df0ba602941148b9303d6068c0f287e904ba036c1678e251f660944410c3f1058d097612e88d305251fa628781848e37177c114869f1baa045233dc2fb1b8d177e11489550a1e457433d869f1e66177c513467ba066457408a850f0d063db476b86cb0fb641245138219043e049c8a68637145108a608a82290ba619ec819813f22b919ee11485d30c2e2e3408a45e19d323a22114c2290ba7005408a42298cf6143c08a82291eda02940b5923305ee087c5728ee307e2339a114c5df144e143c08a8f6d02da0c1456f917104aa438411487ef0ba5177e2878f6d022a48cc17b85df043221e22efd2331a5a01544c844618bbe17842308de48cf704548ae89bb0e360dfc7488de71d110cfe6d98e2c854f0ae47174115822a0cfc33d82a7022a0cfc34187e9177a1b2c10c866119a6163474a47e9910e3f0a33dc96d0b8e3a52153cee9022a0cfc34182c924923a5208ac1151f463ba416487e9177a256428782f70cf6316c34582a71cde39a421a8e94822b0bdc3f48bbd10420454696482192da212c4108914909724244b6482192b2185c332858b0d063a545bd87fd1d3d1fa62878fc312b2184c41087e9110e0bdc42548878b2a3c92425cee9059225b43108c9523de316a3f4c50f12b2184c34888211dd2179c338867312da20041878d9705d91c2e17b8bb68bb322fc8f78acc89cb09346c2437f86fe021c1c28ce686ff18541138f110bb61f3443585bf025a0dfc0cec2550065048e0ce898d02462954290865f1e32283418482c914fa17fc55441238bb2048c77784e48bb329e438586070bb2212c0ce91551b4d1c2e27281230bba3c64351412389ca1fa451b870b14e6119c3048f19141a06744c681d920c20c240918d31099a14e429d8fc514ce149c7e4470b89ca1c2c3f4c65d0fd229e2385ca7d146e13940ce90611e3228344c683091e860e2430f8797146e18247f783e518fe299a272c9d51e322834272873d0d622f5474644e59e322834160819d126a263216cc60b110d067616c8015033a29e416c8f1911a21a8c272870b06d6419c255c535026212aa385c2d914e6067453c8f190d46139451b84670e1629f20cec2d911a200540ce82550bb648b471a419d85b2005478c86151e22089c351819c872305a47208feb16dd0b6646882d9245a0e442ed82271fe22bdc87f8ce487233c6450682d9245a23444ea860b072228dc60d824b1dc208641118d01061e2af42cb924e9dc3184c43590c298373c6450682ff061e3e4439e86b117aa3be21c8c60b1e3228341c8824b05fe0c14187816d14ce1454795865f1a6e29521c8c60b1e3228341c88d0104323b2c79d8a550cbe3caa1c8c2d911a20c3c770830114ce05740b483910cbe29540988ecb1836230a1c8c5150c163c6450683070592477c66786890fa21ddc10c87291a4e0b8c7658ec9023a2954794914e85b329e416c8a370c1a0e442ecc24b14f23c645068a7d17aa0b2484786d6872329e416c8a37060a05740b68a671a6e3c8452a847d1bb229f216cca790bde0e4404d853111a21eb40528e4105b21f347d99119043e0aa477842d99e32283416482fd055e347c16c88b2872329e478c8a0d11a23b7c17f830114ce092c7a6816902ca0e4452a85130bb227543d682531de1176630382c90cba0c1c2ec43918a62234426e83909e9b095404d4f3b8a2a45245334aa98d121d0449a40a18c2e2aa40508dc29e5b2aa41494be183ae2f82794c4071d591fa632f838914a9008e3f4812103ae008a790c36b1732419a78cc8a306260bd47b382ec973f086c32e8b9e926b209c49a4c8386a6101c57f9159011d171672583a1190617146164f0d85ea2faa77fd03719f23432207c687081d3be630592509de3)) (q (ReplayFast.packedGroup 6 0x2ec616840d016e05dc0bf817b16f22f2c43c8af5186213c421e823d07d102de07a8b37011a30cc05d8c2d081a02dc6178093186a03f45ef855b00c2037c5b886c70d921c0c3b88469017a38f40a684c1174902ee05b83b5185d02de07a8b37012630d4030808d186602dc61680bb07fe100c78a8c3081770234619843f01fa2f7c0498c3500c239343b6876b1af21d4c36180bb000e0e6a05dc0f5166e03f45ef803d16f2037c062808f073a05dc0bd84f115ea2f2a05bc0fd17be03d459b808d186610349818e4c8127024c1ea8c3881270ac459b80b7185e018406480c701822b442248bdf153a308405d8ebd01262f7c0468c330bc2171436245e1818203240638a9d18420b0c3e045c59af231da05dc0c10192018406380b7185e0ac42248bdf153a30845688b37011a02ec619444995a202341af8c32882f2f2c1fcd25318610e7606f80c5007a023c73681de86e70f24783435f896e0aee5888ba48563018405b80f501ee12c40388103985a0f2461c407181ea2b4461780df007601c435b808d18661d3c63b40b7896a01860468c33186e01842ac855517be30d407e810315a2308405b8c2f077a3af205bc0c5018e03240468c33186e15645ef8a95166e03f456881031842155461a80b70177103461683c91d7902de06280c701920234619855917be2a5459b8103184202dc12d826704c2301c60f82b106bd02de06280c701920234619855917be2a5459b80fd15a2040c6108555186a1f043628d791d7a31dc049c3c9185901d612d826704c2301c7618c1e80c302346198c3700c230bc05b8b3700ea2f7c07e810315a2308401a80931862112415d8928812703f45688103184202ec0468c330882037c04984690ed62b1c36187c104b609842b34093811a30cc06483ff081a0e7203ac07900ca0234619844101be032404980750ed211a41ff8403081a0e74618409381760234619844106e62b4407f8c21052a0a446158c1f07f21db43b58d790d86024c6368c308127023461980df018e105c01f8c071d86096c17e871b0125105e1ff840d1f360d6461643f9811a30cc06f80c908d20ffc20183f918610dce0d7808d1866110406f80c906e61db43c9846907fe100c2068c31185a36747f04373806a01bc0e8808d186603046bc86bb1cba1f245a18151186a2de408884b3154a0d3c58582de817730ec05d8c2101fe040c032862715a200d45ef81af00f20234619844101be01d46bf86b71af230e43e48c350792171205dc08d0c7a30ca05bc061185e30dc0468c3301f2308405d80b706bf18f461d40b798620d5407b8bdf01f2308407a8ad100ca02346198c370c3602dc1af8c2c816f00ec6ac84010eda1dac05b82410e921d4c148837316d239aa1afcc3101ee2f7c0d780f9184203d4568808d1866105c60f829106be1faa20bc05301f203d4563827720be16d478340bb81f230840468c330882037c06480bb08d218f41ff8c3b07f33f441fc8f9a873b476c616435f8b8618ea05dc0f717be01940468c3308821db43b48d790176422403a40bb81f2308407a8ad1011a30cc0648297187602ec1fb834f073a170c36840bb81f230841488c1f052e30ec07a841680c330dc03085e118620d7c05d8b3701ea03e46108297052230ec60f8f9b082f02741588ac6817702ec36286bb020a308408180ff0fe502ee61b80610bc230c41af80c101762b4407f80fd18422f7c14b82911876307c7cd83ff1a1e00fc01e8529180e2de4930820d1bf502ee2f08c31082e308408180ba882f0d7c14b8c3b1f360ffc15d87c08177178461880bb011a30cc22080df082e1adc35f87910ee237aa38dc17b1795105e5ef803500de105a2f0c08d1866110438d876d0ed61aec3a985e1184203e408180ff166e1fce5ef8ad1006a105e72e87c9082d17860468c33052a0a446158c1f0bc230b41d98ebd0fd30ed456845e187d213d42f0471b811a30cc06f84690802177e2278c2c80c3018459b80f9020a308220bcb4302bf12e461a4105811a30cc31e8c3b0123041461c4061811a30cc61b844101be01e40488ba500c206e40af409180f202346198c370882037c06480c70182105c5ef80fd1c2a2b44610805f089230c41af85df0fe609345e580911855113e1d98c3881232b4401a8c21011a30cc06f80c11d7a2b1c38d8e5d0d721b0c22780908e37045c25c84bf186a2c2c374c15516f1177e0468c3301be1da42348ebd089f10341d98c2c88932b4401a805f184201e40468c330882037c201892908d209843b48c1f0fe609345e582fd1855105e61b81af00f20234619844101be105c0afc75b1e6e1da4278846907fe100c0af4417811a030402f8ad101fe0f041df83b500e6496c4e583a5097e33fc56241df96f2058e43c8c3082bf15cc61840fb8d2630aa046c0df01f6040459b8ad1006a113c0468070820b03240638162811b112461d810517be02340d781ad186e49946154107898230ba046c6bd0e061ae436186b70dd2113c0808ad1020a2f7c07d8b37020e308406f808d16f205fc0ef81c7064e307c61582fd02be2f2a046c4170d721b0c35b874f089e112461d810115a203ec59b8035020a2f7c0838c2101be03143f4871b185e212c1ff83dd078a30b46af8c3710f2023471085de90f305dc0bd8bcb0226410a425cdcb007e096c1308567180d) (ReplayFast.packedGroup 6 0x5545bc8471156d01466c98ad100be011c6198e1d185a00ac5ef81a7037a070c0e081bf179630dc6158ba500f6051c5bc856b156e30841ff841d01d60a546188353088e1b3457f404780c2011c6c98ad0808f011c028806100562f7c01b805303ea15c42978c3501521ba2029c04700a201840158bdf038206fc0298ba503ee051c1a38e7b16f1011e01b805100562f7c07c8053008e07ca029c0611b2600ac5ef81bf174a0184568814f028e15e45bc8ab719923572023c0f90aa6014407b8c2f087e01840158bdf006e07a40238ad101da0414056915707fe014c23492df1859041601b802b17be018402880f903d2011c3508e3b20a60a045634047808e3eb46c140f980c2364c07b8c2f00562f7c01b805103ea06fc5d281bd179601ec0e08c2b034e342c0fb8fcf087e01940308ad101da051c5bc8e7b184218f414a8c3b1afe18e46bc873480a303dc617843f00ca01840158bdf006e05dc0cb819103362de45e5810d01f22b44076814702aa2e9461a81bf020a07ec0a88107185a0d4425b8c3700a230ac1cd807b0ea235e43758d7f0d5a05841478c3b09ea2a5422e8c3080a3066c5f38e81067a12cc7838ac700a216cc71d8dc082a306d425b8c36820f2b44076810717ce39d461581b3183e3c1c56385b51a75041e0298037020d0416030802b17be065c5bc80f915a2055461a819b006e15e43488105185a014c083c7f7085a232c563410580c200ac5ef81911796065c5bc80f915a2055461a8569186e15e42a98105186213d46b3410580562f7c030819b0d2203e456880ed032e2de40c88bcb021a05dc07b8c2f087e0194211909d1a66307c56381b31cb630aa07ccd9300c103de0308d9300c200ac5ef80f716f235740cb8ab7006e03e40df8d771c5607d207cc06100562f7c07b8b79032e2b440a783bd1e0e362c60c40f795a2051c0aa815f174903d61e68c388177100c674406180562f7c05d8061185a2cdc01b804d15a200d407a817701f203dc78340f99fb60d5c6188ea1185d03de07a803700c230b40268ad101ee30d40aa8b79029e04440bb8b37006a30841d98c2f1d4230c407c84870c7a43d461d40f9810e058a07bc03700c230b4026837281eb2cdc01b8061185a0134568803500562f7c61c83c9076630d40a78155037e2de40fa81f300ae33bc2a986a117c63bac23f87d3070615f43658dc11862096c494406180c2037e0158bdf0177396c176406181762b4459b8c2101be1d2405d8ad118422cdc06f8ebd1af210340208061010a021c60f8c3104c20d4c63b892906e230bc26883bd1869037e20686c50f8200fc31e825b04c2301c2b38c3a80c330845688d791d7a2b1c06f8b7900aa31dc61780f500c212fc25c8cff06c2412a07ac3bd029d037e0aa8147186a2e9463b84b9185d02ee59b8c3907aa0f0461a9057185d024e221844118762afc61b402b806e00ac5688093174a05143f88b78816f00dc678409380562b4401b8c3907aa30d40a987b516f100ae0e8806f02ae2d0c61a84b9012601bc0e88157186a12c467a8c37035e05445bc8b43022203a402f84b31e1200ac59b8081009e2b4c0408c2f05be33fc69d8dc104fa2b9460f8c21185a4b2c7a8402b82223c242598bcb186e03a40e8803502f602dc0448bcb05be04b466080bb034200ac0438537186230e464185af072e30b205dccff16162b941b38c2d190630c205bc4df1f29024e03781d102ae30d42588cf5186e06bc0a88b79168603a402f80370106071417680b7166e01e4049817703ae43bc17e84f11892307c79b8541053a1e5461d876f1c6e11746198c31080611a205bc083032604ec6248e8b0151024e2598111006a020c61782df19fe01546458ae51b8230b412d8b471c950246206915f16e102360878ba480e305fc05d4061896a13040a7403d896a0d7c61740398ab6055c6fa87c8806f023461980df00c2024c61a80b715a200f459b80f901ee30845ef855b02ae01c46168091006e00e43e48c2b0d7a0c9c0d6923a8123110c21f843d187630bc61884bb08423f4a01cc03d166e01c46168053012630d405b8ad101ee2f7c0468c330ab603e4610806101be00dc3e486bf0c7a1dc461d8c3908d2391c1ff8f530b9500de0388c2d007a2cdc07b8bdf016e2b44030808d1866030401b803916f2301c07a8c3b012230bc5888ba5097a317a07ac03d166e023461980f90c7a308203ac15700be06b476781e280e3024c61a80b715a200f459b80f717be055c07c8c21020a01c201ec0b715a2024c61a8061011a30cc0ef8c2d007a053c82b8106807b03d406080c900c2031c01e8bdf153a308405b8ad100ea372a0efc0f50182032403080c7007a2f7c54e8c21016e2b440ef8dcb04b6099c1308c07183e016482f85b51d7908f621e8c3083bf03040648061018e00f45ef8a9d016e2b440498c35029e05545bc8111097a32bc0b1cb0b158d03d6030808d18660ffc201840d18623c54616403d816e2b4401a8093186a01840468c330ab61f240ab86b90d7a1afc36187030ee237cc5e580f5185a00f41ff840307f100f60468c3301be031401e808f08d22de421e816281eb02dc5688093186a00d43e486bf0ee21ae4361808d1866156c03080c5081a2dc46ac803d03bd02ee43c8b78816f024c61a8061011a30cc06f80c501ea03f459b8bdf0ab6))) (q (q (ReplayFast.packedGroup 6 0x1d640548d050d7e0ffc6f787c90eba2f2c5ef84f1037a04ea024cba5186201d461a80f90092043e02a8c1880eb001c01583d1076e2b44617804718da2cdc3aa8f071832341403a8d8a81f32e946188039185a001c01580f9077630bc63687510eaa1b0c6828def1796043c0bb818f03262f7c59b804101c640c2087c02b000e0eec6178c6d0eaa34146f78bcb01be2eca07ccba51862037c0158ad101ea03dc35b86db1bde2ecc5e540f795a200ac72e8f071832362c59b40f5807230b401d802b02ee208c59b819703262f7c5e58b250f9101d60c98050807b011c59b4039800e0f1461c400781be30cc01e8c35007230b402b813d186e001c2ad8bdf038601d40888cef031e066416f8d71195e2b846818e2480eb2e94619803d186a001c2ad8bdf027a30dc01c8c2d005603d46178075079a2b4407c8fe909e234146f78bcb0a0a30c43ae804707fe03da03ac03d186a03d461980070ab643545ef4007827a30dc01c8c2d186600ac003810f174a01d421f843d185e30c41d983b5010e024c783410f8222206c16f84bd17e101d6003813d186e00e46168c33006e03d46178075036e06c46158bcb0226063c55c81f902fa411427882df17ce30c43fb875d08062cda07ac0390bbd01d6619802b1a12004c35b80751e922b4203acd57000f00e461680f5000d004e3a786db0736004c6ca400798662f7c09e8c37007230b402b803d186a2b440a78007021e2cda003c0f1005600dc04080a701520ffc2108c3100fe10f4234876d0ed61aec3a987c92452001c60383eb1b1609dc7d48c21119a01d4615414f95a230cc5ef813d186e00e4616803d186a00ac0bb8151166e064c5e581a91c7a053c7878ba482a303c401580351cba1ae435e86c30e06023c77d8df307fe105a0a7c17715a204f461b803d186a30cc0158193179606a471e870309823fa4617413d807230b401e8c35186600dc0b08177027a2e943da8ad102a2053c5ef4151806e037c09e8ba50222058401e8c351866155429c8039185a015c015818f033206fc5e5818510360b7c6578c8b05da07ec48e839717ce13d420f8c30829f00ac63187031fd2053a09ecc33007230b40a8813d15a1054601e81370a7200e40a88c2c82c330cc01e8539007230b402b80df19de2e9409e8ad102a30ed4264413d805604f40a7c44f185d04f607681b91a12112c840410f81be00ac5d9871b11b500e601e8c35186600ac01b8039186e1554220814f17be043c5d287b515a24a0401086bf02ee1dc40b187e6821f06bc07884410aaa00ac09e8bcb021e37bc6b486e502ee1dc40b18468827b00ac0a8816308d21db436f813c82a305dc0c98091166d053e01b81511866053c5d2802b1bde057c6828c2f0d7a4a0456883c11871053e01b81bf0f6a053a01cc03917be355c01b803917be070c619814f95a2053c0fa403986d600f401b8039174a1ed426083d8807300e40aac10515a100e60d58c33007a30d42ad80f1005600dc01d928100721af435f83210e061dc4587817702c61f9c22182c91876380c610403d986600dc0aa803d0219057e6838c76807b057c6168bdf01e200ac94086bf0ee205840b1803d186e156440e4163806e0ffc20680a9166d0586015815f185a4a0435e870317be03c40bb8e67166e064c5e581a903c2156401e8c3682bf2f7c078802b07960ec45688c2f02be05dc0b08ba5096e30dc0d7855903c21c0c7f44161876230bc1e58b1115a1057e1d88c2f07962b4402b8bdf01be04d408882ba82ab30cc08181551aae2b420aac02b006e4a0435b86db029e07d40df81bd00a22e920a7c02b02ee065c0a741519796063c354414f9cce2cda0a3ccef174903e60158fe9162234145ef8def15722f2a06fcc3909be30d407c8c33092200ac72780df185e051c6ee83cd06f22b447f4878109ae156c5ef8ab7031e2cdc0238c3107f617c4792414781f2137c61c80df185e393c61a8c33092200ac01b80a9166e051c61683cd15a23fa43c084d70ab615545ef8c37038607d20a3cc770082103410040df9c9e30cc248802b006e0f041d98ad1185a2f4c6ee803b250215cc05486b918622d2c3a380de821b1fc45684105806e1fc207cc0f9020a30c46168353092200ac8488429166e010420383710e8a1d343a786bf18da3974617810787762b42082ce4f01f700dc07d40f99c9e00dc07c80fb88a211e207cc3c715a2393c01b83af185e128461a8491186203e461b845508f103e61aa802b0aae011c5ef80f7956e2cda06fc35306e101860238ad080a337bc5e540479bfe3972015c047186600dc07c846f05da00ac0418c488057037c610802b17be018456880f7029e06fc0238c3301f211bc01b82ed1536307c148856d186e154c0288b3701c2017c5e59107175a30c47ed83f481f30bb40158bdf00c22b4407b8c3502aa2de401b814f037e07d40c78bcb033205dc0fd8051166e00d4070804718660c645f38ae71c4630c46718c3718ba320c61684251d4616dc16f40f7808e03ae61980b3879e30e2056cd5717bd01460158bdf00a2065c5bc806115a2051c5d28155186a011c6198d91096e30dc0df8081015a02cc19c80fb187502b60238c3300562f7c028819716f201845688155186a0f3c7834061808e30cc029c3d3187101460238c3300562f7c01b8d9315a201440fa8577186a) (ReplayFast.packedGroup 6 0x30d401a8c2d0026001c015906315a2397435b874f1abe30dc2b681cd18c22f7c038803e808300dc00980a9166e00e46198035185a00ac72587590d7e39740298ad0807300d46168013000e154c21f816301ce4c0c2344035802600ac2278c2f006a30cc70e8b37008230c403080350071010601a8ba1186500d62278c2f002600ac01b80350eda1aec9528c3100822cdc72e810c808310840544035889e30bc0208045004230d421f846500ae004c00385530056041456880ed006a11a459b83ff1cba0e5c35e83df0f0216d402e84da808b004c7f34041985e008421f8013000e154c01b804106b20b4c6188ea5166e039c05d4041893e12446178021186a10fc00385530056135c3be877f0e9e1db46368c310986150c22d91691fc60ffc59b80e708d100f60158e5d0d7e1dc435e87030d721b0c0708013000e154c2348441088610f461b8c3b18624114043884b179630846f9809317bd00d60098e1d186600dc05480070aa603b401a402180420ef461c4021985e03ac01b87f115a210fc0818013000e154c0158163250237843f34013800e154c015817700422cdc027819703262f7c5e581a9002630b401e8c3301e2078438086bb250202dc568403d802630b40108b37032e2f7c0c98bcb0352001c0bb8553005600f4568803b01d222c40f0403d8776001c6178471002630b41a8806500422cdc0cb8bdf03262f2c0d4807b009e05dc0038037015600f4215827d04ea15946038c1f186e01141018d5f0ea21a943da808c807b154c0158c2101de07843808d791abe30dc14183d324b5004e0108b37032e2f7c0c98bcb035205dc0038013075e00f41e38ad0807b154c01580e903c21c0438186bb007a48a4603403d9ae6109c96282770506308460f8cf51ced004e0108b37032e2f7c0c98bcb035201ec0bb80070aa600ac61980f103c21c0438286bb0ee200f46178065087e124c0098ad1245200d415f8c0705b63082009cc33007a30bc21f8021166e065c5ef80070aa600ac0bb80f1006e004a01ec7e900422cdc0cb8bdf03262f2c0d480070aa600ac0bb8c3301e2078438287710e021aec0379229180e00d416d83b31e0d00d61ff8421047a11a2010c00702ee154c0108c2d007a2b4401a8bdf008230cc070802b1cba054435e8c370e062a1a020c041179600d45ef803d15a20084616800700920f0c61a4049810603840bb8553005600dc72e86b90d7a1b0c38181e118c606b461b8c2b08aa06544648c1f038e3082020c0350112001c2989108806b00f45688035004230b40bb80070056063c5e59107008230cc657807507fe100c1fd8c308083038402f8553005615b466f8c371862011c5d684f5185e0a3c40b845314fd00f605680411866001c0108c2d007a00dc0bb855300560ed4617843f0027004c3da8ba4802706ac58780130df9010601083c7185900f60738039878e30ca010c02101c2038c0568ad0804305dc0038553004230d401e8ba500720f441df8c33185e10fc048403982ee154c0158ad11cce30cc2bb8bdf00722c3a01ec021186a001c0bb8553005600dc25b8c370f6a2b447338c330aee2f7c0d781e100731c0435d8e5c804305dc01b8039174a008401e803f9796133402080070aa600ac03a8e67104639741ff8c3318621af422887031be62f7c2b68c0d220e15cc261402180722e940bb8037031e2f7c01f83ff081a101c6198c310f6a2b440108c370a0a493201fc041005600dc03a803d8f6a2b4201cc007099a0d340208177005600f43aa86c700722dc40478c2f18660ffc2038c310ae613c401f8bcb036213fa01fc1771fb2063c61b8bdf0042041a01ec177000e154c0158d050e0637bc5878bcb031e2f7a01cc3510082154c0158c771abe0e7c1cd8c6d186630dc2e180bd089a30c42b68c3b17be1bfc12d8e5f1842098483d8c1e800f00ac01b8007007230b401e803f02ee01241ff841d166e010403a8ad107761ed46178ba500a2023c36286c10dbe112c6f785d3186d0146003802b007e05dc02483ff007a107459b8039185a010403a8ad1077630bc01b87b5174a02d40718e4b17be1d540c78d0500a101d672e80e11cc5012600380fb007900fe01e8007006e00fc20e80a8807f00dc0868b37000e00f42288039185a00dc01f83b9185e0d44024847900aa08640158e5d0d721b0c0708039185a010406f811515160ffc6e5808f2002096c18585a10c1e417c60f826104861c54355404981c200ac01b8c0708f20ffc6e5821b200100fe59b8007007a1144024803f02262f2c00d802d0056397435c86c301c200e46168041000e00f4228803708f201d41ff841b1842372c047826104b605ec60f822d17be3f3c863407582262f2c0158e5d0d721b0c0708039185a0104003803d08a200dc23c83ff1b96023c12d817b1bc607d45ef404980de037c024403f966e00ac72e86b90d8600dc603847907fe372c01f825b04c630846f186ce8093043c09a403d807a30d40598006807b30e401b80490f6a2b44618800700560ee4617803d1862001c1dc8c2f088a00e4616803700921ed4568803b00be01fc040807502ee065c0c98bdf179603a43e4802103521adc61b875b08aa073414780dc80eb013c06f8cef009330c401c8c2d000e00ac01b8ba500920f3c1dc83d3186a30bc568803b01ea011c6368b370eaa)) (q (ReplayFast.packedGroup 6 0x11fc67f8d3c82ab0bfc18082e105be08347b3817300aa18da0a8c515178902f60de80bc8073006c01c414f82422f820a3c51f093504f61e690da827714d48454109860e042209cc59d178d04de289914e826b17fc20540178b3a005a092c6a103e1033606688d88237122460a41178c1211da087c6091e71043618481868213182c7644107a5824132082ce570229040e82c8e0081ff14748d540b38b2a185480b80b31705038e17682ef0416038c73240fba0760bca07cc60118d103de82c8e27233503d63d9923681e303cc22084e481df384c6058dc081db1dd43c3807081d70dec7cf40e99f9a3df42008b6c81cf074449240a7814e02741f78c4881c7473463840e18bce49c206fc621238502f60c88b0481770ffc0ac40b78bda1fb205ad0b5126d02ce2dc85ba815b19947fa40ab84ae4622054c02d1c31029e7539273091d024e14691eb01460672047c2530141023630f85370c2e0942043cc430d26132a042c253062a0c0a040cd4b1dbd01d623a8d4680cb46b42ff86090c0e28c42ff8607149e019403a86830cde1f5c3ba878700e217fc3038a610fae1dd429b86830102047424b849d08f60dac8b3900719ce11441f88ee302ce0b7459390190f9902060528ed480e311f4404406580ca01c474786070bfe19844c390cb14c101d62698e8e80e3181c2ff8a4e80cb181c2ff8e8f149e1a0c26980710cde1f5c3ba84970ca20192038c60700e1019626986690fae1dd4303868300ca0dac038849c80cb134c0324071824242fa032c5290cce17fc30385fd0d0a261c0328eb1140e075439d40659a5e101435140618cc61e0c2e4405795ba1d5a029c3610985013e029804f06dd014e2f5836e809f1c2c3388ff10e161a3416f82250cce087c17080490c62404c63e8c9325863ffc5958af91c0e44842c38ae9069e0d8464681cd0a723224222839b0eaa1e0426c804f03ba2fbc0c780519fca3892027c9ed1ade27aa024c04309ee27a4023c0491362010c17b8ff1148a0b7c10f8219111a0454190804704fe33dc139827d009a0c244b482ff2312381c6248e6f1fb632bc6a38b4b14250136164860723c21c4c39c8243214636b2023c2c90086011c17b8043009717ac62d4047808e291c02186210d3e27a41648801061e0bfc7b3863105da19cc63c40478e16010e02489b11492011c4f48a4b111a045476b8a451d3a16347c790b3061208644b4804305c61cb45b78a47119e2f5c57c40479496011c5248685064222244458daf0b06187c3ee889f19761ac45d14047809226c452580470c0e3b5c52240498092292c08a804b1995012602489e900960be452481150c3e097c5228bdd0c622a44553404b84b60c2c00a89688093012408a804585ee0112024c60b14960c1c023c1151f1d011616283070642096c16f82d504322a3416c40438b423a7452489e90cca18a416488b70c82440c5248e9d23a5010610c86ca807b346426988e4807717fc30589c8805700ac2ca8659090e00ac2ca870f1dba196401d8d1d006a0ad46ed8ca5060a005465a402b807a1fb4015403d806a0104318803c808300ec36582d4807b31e45798241183900ee3f680350c2a405c8d185951966016c5ea8b8a806b1fb401a805b00760214040803d0c2a0a2a01ec081010a3dac0858852807700d46c9803b009a03fc409805b0fda161476e88b30d96421201dc0350b821a3c43e8fed0b7a00ec2cc80c700e609644358acb05c500ee70d8cf0806b00d40258cf10182322a01ac04b006a0ed41e58039804e00b409c4035806a012c67880c7005a3fc412c919d05c100d601c803509c6137c1df80b90e1e1fb40258cf1018e0f442668e0f005a02e411382dd04b20bfc245811b02ba031c0648635022a364c017830f1ede05a41fe8d51235e00ec8c6803d184a074a01ecaaf157606043d7403b82462f5461f86970ff21e1c57e8aaf006e0f944bd9051124500de49b8a570242263a01ac48b004e00b405c870f00961fb401a83bb02822ba4179853905ba0c3c7078109116a00da01cc111022e3c4468a403797aa18c46c98e0d194e2e445e18c9b180a32a45b381ab02fe010a01ac04b1c7d00ae02d8bd480431d2c36c8124802713c41fe400785c2001c0098035185a00845d28111005630cc0b18b9920c62b4401e9041166d00ae01c8c2f077230e2010c039185e004c015802102262f2c082803718660ee459280f6806f0414568802102262f2c01a8c2d00562c94940402180822f2c022815517be00d46168021186a004c0038553005600dc01d86bd0e0637cc59b8081009e029c054813505a63102022c041179600ac01b8def1a0a1af40868035185a004c003802b006e4a0472e8c33166e15ec0538cc90151010601a80210026010455c8bd3007d01060208c370372008461a8039185e00d4616800700562f7c2bf83bb15a24bec01d4041806a008400980070a060cd401fc13500aa0b7a01dc03b0f9100e60038039006a2e6201cc01300722cdc0278147004204dc01f8037002600e459b80a70c2e0e6401a8c2d000e00ac26485430a9604ec2b28bcb02be30ca01cc03f000e00e42388c32807f00fc6188037002602a459b802b008e043201fc037002602a459b803918660e640038553005600fc5d2804119ea15b45ef804524f62f2a022cf0f1be500fe01c8c330042) (ReplayFast.packedGroup 6 0x1f5c052851301da49f43038b8106d6059a0dbc2d71dae096c33381b7125a293428984d301d9057e76b80a902be02a46d787d7027e009481781cd1442243450b84d308fa216c51a41cd82c6071e0be8a52802300446aa8daf00221f843a080a90392071c10d815e839323bc41d8942838f36bc3f08741038e24b489d8984838f19843078cd30b123c92008c1c9015236bc0e386671e3200444778e4f136a48fc26989c709c617bc16a82c918e900460548daf0fb21f843a081c7039200443eb87a5060e06b48b7860f0a26145c31987dd0d621c5c3eb87230f4a245c38c82c11f3a086c7d78cb10b1e102412440118cb6273449682c11b8a3e44183882703a20c3c4c28011149a144c60741c9815236bc0e387d90cb607244e68a2f060e3ff20e4c0a91b5e1f5c3d28f19039207343198845035a02ec4d441cda05e10cc4d4816313690726306860f1351071e3f087410fae1c8c4df8a5f038b0b041838f12838705f453241b993160b24413893282bf05f453b40a99e3202a401289ed02be0b8c919811d11fe048c3308ed70cda28144fb81b9027e27fc583903e82bf3c6405490590432089c10f8225140a2cac2c4815f05ee048c330860719a5057e054822520b2087c595865718e23c641138a05043200944f682e122ca2b141788f95023a2b947ed8a0b19ce3e9c4f090c913ee11f425640a9a13602a44ff815f2132048a0afc99b0aba282a054c99b20b2154c0e181231b5e06b43ef8a050f3a016c0af8c8b11fe0b74054890b02d2135446f8f1f13ed070e82c82f72466057c9198d2d00aa370424392331a5a015482f82f71c260bc46e0909713ee34e429d89ed11fe12cc25e84d1192106e62d08553035a06e40d9899a837336bc3eb878720b2071429d81b913ee0c4c0e141c5a0b222d418781b91b5e1f5c3c381c385fe3d9c180815d05da0bd44fb80251bee27b20dcc1b905ea0c4c0dfc15505d906e63338553004a27b43d58d5313c106de09189cd027e297a0d6c2290cc206b43078fc50b12334c10c8e4f00b906b612d85a1035a06ce36582f523f221a20d6c25b035a0c1c47b81b31ba63b320d9c1ad060e23dc307821b122616247928667035a0c1c47b866f0fae1e943518f9d1baa27740d98e0913b106ce3d5923f13b506b608a860f1f1d02ee05d8219035a18340d981b7061632e20dbc1b3017608640d681b7129e0c1c1608daf08221f5a0dbc0bb0432183428d87ab162a252c18386611b5e413c5f98653222a25320d9c0bb043206b430681b7127e198428d87ab209e06cc6db41b78c1a02ec10c8523162a265c33087ab209e06ce4a585891f8906b61ff8c81230a06b44a08999138a37b41ff865b06621ce4811879e835b18441ff918519023e3a0b7c55f0c3e193c76941299d0a150c88d84c2804f49cc0194025804a0e24013847f19fe137c8728e1102824164572402789be11fc5cc84a917a6015467f80271cfa0e94029811b1a1a33846fe83d8804f137c23f8e1119ae3b140a081431a061542012c8450049005e11b8016804b009c36584df1c9e11fc02e8129094a2fe41bc816f1dda00920b7c1ad1c9e0e247e2859f0c622f542f78f4518fe07dc0de8c048253009c26f838908fe1a3c296852709463d5c7e28f45074e167c00f83630236014c6708d0d21b1009e26f8e4f071211fc3cd816f09523f14104868f0716009c7ab8b65036d009623f8fc5119e04a401241ad8ebe06b44d384e105ee48cc0658158835b06b4270847f0d1e1a3429985350a4e353c33c8fc5195e06cc0dbc59f1cfa00744a841b38b9e17341738580835b13848e0868d1a8105be1bc84a8804f00942458141005e009c63381b9036606dc0df84cd09be0f241d883c309c6139c0b78463038a0b8c17086590b12070c17285e30359070e10c8b87022a07dc17f8273038619bc42f87d71d1e1e7c489832311f9070e0fb81bd17fd05be00d816f0366009424581c282df050401380251216122c63381c9038e05bc06e41c7837e138c0d984df1c3e0f0c0a080251216122c6338027038a185c04e80c70392402477f41c5836600946d141c39b820b8a0b7c31d02dd06fe0a0848b1c2206cc63e41b7876a0f2c82e41b3836e006c016802703662caa0dbc01b004e00b40db41b9a09200960a08025091638440dc82dd056506e60a0802520ba0ecc2458e110056348a012c48b0282319c29c8113099a0f241e584e309ce06e436581f705be0c0418782e5004a1ad40dec983154506e627183cb07860ec41e4814105ba06f40fb81b8837b0b740a0831305dd06e66478aed17622fb45888c86836f16c459541b5a52e005209cc38d075a17a42ca8139170506ce2d6802a802f0eb400e80170b0a2e9a0d8cd6d23320dfc8dc41478fc6194c0a341af80c648c20d6c02d0036348456441ab9e8a2d8a078c8a101e106a610c8eca834f0b0c164899c833b2a3466e419b8612377c41341999582300c5cd41979f1612aa0c8c61f14e102f605e8191169d065632e8d98831f137c3a141878a5a39e472841858c3e3be20b1c60d0f4a147c1b68162821f0b240874181843e0a320bfc227246503c62ff8daf0cc2187c2c18f8f0fba2dac65d889f052a148c35880f10c7d05f61648582809f0bdc027417b8e1a04c421d41678f4a058e7b28c730b5505869168ad282bf31942ca8ab282b3)))) (q (q (q (ReplayFast.packedGroup 6 0x1f4294861719da00bc4388ef50c3e1ee46b087a70f8a121c00d809309ce02dc7ac836900a6219c23281830a72346a049c5ff0c2e026401f8077016e219c80a864104320ae4049402f890e006c05180968037026403b807b00f200b400d802f02e62b5405380b0812f025c29c80990a52185c791807700fe01f40db81150392027c0138ad70a0a0bf49328c51034a03620e4c4e105a506de002807f00fa06dc3db8ef4836f20f445c830903b23adc37886fb0df232dc3d0873f0d2a37242b040978a52447c04b80a38cca028c0c141a5813e3622051c09900ee34b49198055119d025e294850902e2141c04c80050c2e3c8c04b883d11720c2428e8eb70df60094449865f0d12181c05b88c0812f0fc4294861700ee01fc03e85ff1dea42ec30f8d61061e1f1456b80a3070e025c21c86e708ca094c8948642813f028c30b8b1c8133001441f80990a42148c44a8e4f1109026601f8875000a20fc184807b00f201f404f885102121c9c37c8098813f235401f8875000a20fc184807f00fa17fc04f90a90fa1027e01f887500fe01f4002883f061241dc46285ff00f601e432585f90f7e3c4437d9190813306240ea8828800b02643908797000a072204cc0050132214401f887500f201f40844099800a01ec03c807d036e05b446a809916420a6472c861f165902660db81a500ee027c04c82eb0a8a151c06e8253231106de00288ad036e1e2c3d981c9839223520e5c4e90e85072603f807d1de9071e052807702da347c5c982991c72079c1f7842e836f001403d807f1d5a009444a41a5800a06944288077036e22b40e1c52b02da3c6c3d6839104aa123c0138fdb1f4d06de00288bd007e21d441481a510a201ec03f8ef30a761e1c3cc80251afa22520d1c30700f201f40d141a5807e001443a8307117a01e403e88290582481c39c87230211001601f90990009068e3059152800b001400a418580f201f4084887082a73bd443841458bf2192c34440d98c42060a058c2f71645011e16381a2800b06140238005028a036464c80b081b301ec03c807d018a03640b28b2117262a7c18040b1808e061400281450a6e0ab403d807900fa02c45908b9303463aa419786591fca43f2058c0051baa011c0bb80b1001601e403e815305fa3ecc5a08b3b172a0b9c33a8b2f162e35a459f4153a52e054c06380db0205054e002807702d202820a2c07700fe01e403e8b3d0532094c0b28f2c800b06144b0804700f206dc002818500f601fc03e8b3d05320bf45a981531fca0694598850f0a6a070c5af8145101a20544078811104a0c94301829a838701ec03f807900fa1a4c5b0845716b61564430887b113222e419286031009054e023807900fe0a6403e8b3d05fa2d4c0b28185038d051603f8079028a054c58d84b716b906de0db81c2838f01e403f807d167a37942a88b610d262d7a0e1c047053201fc03c807d167a05a4129825500ee0b1c03c807f00ee007c92782cd06c6060c3188b5504722ce20dbc961030b011c03b816d053201ec03e8079164209540c2852b02da45c4792418590423b52023c185014a01ec03f807d036e218444c88b91dea1ef43c68d391d5a011a0dbc07f036e21dc7de8880830b061404f80a50a5601dc56f9171004e123432c418582da01ec03f807d030a22e444c8ef50f7a1e347568d39009106160528185036f06dc08888a4836f01ec03f8ef30f161d9475c418580fe22047de816d10ed00fe01f8b3500fe01f446a8185038622540db87bd1de9070e01f8349030b1a3c2fe88d5030a20fc01f807f00f201f40e188c519f621441858ef505861bd20e1c8d51d7e1ee43d38041808240520dbc03f0d4201ec03f878d1d5a4aac4564185830a00fc298807f00f22f947158895110a23540db851f0c061d8420a836d19f623120c2c85111aa06dc3e18184836f01fc03e90a8807f13dc41481b7007e13dc456851100f601fc03c8ef30f1e1bec0e18895004a2114428883f0616075c0c441c3807e06dc27b88ad00f601fc77987890eee144423e84d1037301b424b41b789ee22f201fc4f7007d02a628e851b106100fe45e803f0151044603f807900fa104c77e8ef4807f00fc41f8845022a235408888c506fe0052088cd29011a214201fc8bd007e214405488d50222231403f8f3102bf0dac202411185ea3fc2054c07f00f201f444284130ec21e5c77a88d4807f182c185851d00f601e401f88950cbe1a2437d818b024220a201fc51d00f601e4293882903ae062437d86890cba21f446240118022048c9198d2d00aa0bdc78c90590152087c63882f105da072c08880331fb60d84385868b0d1a00fc34e84891f4e06dc1828193051233dc0af41b79f4e09dc17e81a11fca057e2a890de807f004409180a9004a48cc10f8d2d05ee31c41788111007d02a60548011024648cc6968055045a417c6e08d172232427c7b08af48153004405b8122802341640af81b70022016c054830f037102a6054815f1b0e32ea054c0a91b5e1f843a08cdb02be004402d81b720b206e61808169191506de6d7815f002202a416487e10e823c640af895301520cac18782ff0496016c3eb8723039208643dd80a882bf057c76b80a91b5e1f843a081b7125a20ec4c241b782be36bc3f08741015223ec0dc415f82be0b5c09f80a91b5e1f5c0db81c3038e) (ReplayFast.packedGroup 6 0x11627b89e7213204540278045135d023622a821680f705a44854079a0b2395409581331f2500fe32f8e48800b01ec498893716e60cfc4798079000a244403d893712620db46d28f31251e0f8c74280b4800b01ec498893716e60cfc47986070cba20ac046861711c6188c01f872b0612240c727891b000a1f149048465012614a42028e8b086a02741c388911821024e49b807b12622dcc19f88f3011a238c303865d007e185c311872b0612240c3fe8e311256393c48d878b124645146fb917b0d35001604686070f4a35840b390150dae0dac10c824b080a001201fc93700f624c45b9833f11e6023447186170c0e1a1c287803f19da3ac448185210a2e0b24377891b12460c3c1d18574807f408401f811480f7024c49b8b73012e240c16491c50246165403d89111e3a23cc1838fc51236197c28f8aa6812f0bd47f891b480f701ec6c78f1880f7240c03d8097060e23ca03dc903012e23cc1648099007e01ec040891b1246197c28982d881332dcc481809711e6238c04c891b09be18ba04cc65f0a42407a04bc0930592089c1bf8b7301ca238c48d8bbb2119024e2ff893680ff0db40b387c5021d01f607680cf0f323b4201fc937090a24c401f891100a7023404d403f87fe20ac498807d1236014c01f407d96e624dc1b685d71bf2248c1258f1a80f70864479821b12623b2c48d882b10d62dcc00a90c51222147c10c8ecb1236197c41583ab203e240a01fc93111e6244401f8b9f11c500fe479807b1222183432e8be5120600fc3448ec11ebd01ee185830711c62f944814079804a246a029c3a31d96087c0c7403f8436183c18382c10e821ca43e3832a805f06640a681571561002e031805f048d00168aa82e28007025c002803f1102002c3eb87630006014c4494003812e001401f88810c1a01fc03c87a50ec6000c1b585a5082a162428a8c571149000e3c3802f1f1a000a017c005007e220403d807f08f61204452851509f9000e04b8005007e22043068003005e01fc03c81ad117221343d5851b0126224c33787d70de61d8c75b8415107a0dac0cb4005812e000c002807c8127000c267809280fb000c01783210cce01e403e8daf0fae1bcc3918109109a185c04c88b90d463adc66c883c8133000c017807b00fa36bc3eb80790e46042442687870f4a025c303807f013220f40e388a51d5a18cc4494099812e181c001802f1b5e1f5c5dd8ed91125025e001802f064200fc4608daf0fae1c8c0c28ed7109901de2ff879e805f000c017866b0cc2000a029c07f00f2183478b402f8fae1c8c01780770d9608640294077805e1f5c3d280970c0e358475f884d00ee01ec03f80790fb60bd43659049043e086444785a70306162404c8bd1169a064c118409999fa2c2401940978fae1c8c00180971dae1b2c10c8053007e2132029c60b00a5025e01f88c080a701e403e826a807f000c03f807d215e36ba017c07f00fa002c3eb8d6102a5002e6d78002800b36bc75d8ebe8007001401f807f00fa000c390879702a5000e01f80050016000c421830b00f201f430582c304d90016001800501320bdc0178f97109100be001800501320bdc405800b03aa0c2403b807b00fe3adc37886f91a4e1cfc779832d108e0c3c0df400580160c240018099000a00fc03b807b00f201f4162810905aa1c9439e832b061e0bdc5e782ef05da0554877400b805e00fc002882f000620b4160800b1066197c04c807f00f201f417b82d503462d1462a8c47022a4274791402f807e0014417800b1066197c001882d0a1e068a010c2f71b7d002e002800b106e00fc4178003105a0b04183807900fa0424392873d240e201a005c0990d3a13ac6a040038042002c0298003005e0094024402f913200fc430830900f601fc03c847d0f0a075440c400381321a74029800b00f601fc03e802f0f7a1e3404b8003013e145c75680a3061217fc40240a3807e009442c409f801600fc03f807d10ba228418490770a1e148c67688768007002c02980990d3a00bc3de878d012e1d9c3df86fb0f6600fc04f885d0006331c43b409f8016014c01787bd0f1a025c3cb803f00f601fc28b8ead09fa19340128859061217fc3e8402f801601fc03e802f1dea025e03d807f114a3ab4049c025112500be03f807d1a4e00bc77a800b007e21c445288c10612145c151402f9a4e026434e800b007e18540178871114a0c2428b8691198e14b444088930cbe3d0a017c09900fe01f42fd802e80a7001403f807d00a61e2c3d98ef51079014e0058005106a01ec03f8ead004a20ca010c00b000a01ec03f8021106a3bcc3c587b3013200140bf88391d7e20f2010c00b007e01ec03f802106122174779878b0f6621c404c803f00fe01f475f85fb10ce00be070818280431474005803f00f601fc03c802110ba3bcc3c786fb0312075c40640218a3a002c04c807b00fe01f475b86f11a4e3bcc0bf88a120ee229200dc65d2019003e32e90b680170264002801b005e014c00590991171002e03f807d0bfe3bd430f8d611d35000e2ff800f0016000c03d807f00f201f41848523071e35ec83b818b03120754010837480a702a404985ff0222014c4184093907a220475b8eab1d71014e03f807d06123adc37b86fb0f660512017c01b007e21c442a803f000a0264088824f10c1006e04c803f00fe)) (q (ReplayFast.packedGroup 6 0x3c0bb80150aa6198405680932386191c2c1862513f229844e089211f5e3cfc18381db012102b6015805b001e34540b480b4813b257c0e54099811200ac47c804b0dba276a044c7db01321b2a029cf89075500ae007802b108a290a015c05314c602744e1821b00562894306865d0a3e02244fd862d115502260298a63005628941b6809d1386086c044809d0056003c51289c3115e1e943e283ab022e297204ec00f013a29a40298a63005628940128a4306da247c3d6860d115e02b4091807b239a2f5c56440ada01e059c0c187a2813b014c531802b144a0094521836d001e1eb430688af0432087c59585890b5201ec3d18123196e1e5c56c8a6880f70b34581807a81330bd418980e2811300ac512805314c618342d54053915e003c0298077844e21ac2ed82df1e3a126203ac5e90165014e4e1802b115e003c53480150c3e014c84d89fb0c5a0b140568ff5024619249538381123d014e007830f00a600546b2800f17120bfc15286a10a6239fc8934053861e29a430f89c300562a4c51289fb0c5a0b1417f824b00f2290c48f865f0bee424c2018906805700ac5318385001e00ac53191fd06fe014c2cb859901ed014e029802b14c6184c2df821914d2187c007837f1386182c00a884f08da18b44fd81fd058a2aac74640538056298c30985bf043229a430f800f06fe270c3058537002a213c03a862d13f60b1474687c50e4609c41348089049610dc8c491191a8900ae007805314d100860f29100801f003c03b802b05ee008427680cb2466350434681590f35003e007861700ee13dc17b8f770132009438e4099963e01da026ca5f10020c3c63882ec801f01dc015809d001e25d450f84f713ea0b2402685c31d6a02642668dd6809b182427b89f50592297c0128621008a36c4320400f80ee027400780e5090613dc17b9233043219740268d3513ed039684c8076801f01dc27784830cf60274072895b13b628740ec800e81cb01dc32e84ef013a18343cf87c501ca03a44b980cf123903a603b810f01cb13bc33d89f3175627e203bc0f101ca01dc83f8e4f15690396078802b0c0e298a03bc0f100ee039416189c281cb0274078802b14c6197439580e5144a29a430f80e881cb185c5bd8a6880ef03c40158a63013a06543e286410c3e29a2015c02b071200ac11380f1013a039478e8b0d0bda2ad4521812317aa29a432f80770bfe2b0c3e2824b054e1902072c17f005603c404e8f1d033602dc4bd88a9148628940918c9f0cbe1994310895d0f8a37c43fa89050c82110407981bb057e03920cdc5ff0c12288a015c0f1013a02dc4e1897b00f20b0c55a8a430cbe277c0918d8f0bd228945a48219005505fe8388a110a46259a084c109134503c60788daf0cc22ed46d787e10e823c344bc89f90592209c49040f1813a05fc44e897501e229820bfc05b04463b5c81480d723a23b5c82492030126037c008409d813a05fc0d1409d833602740d283091e1a27ea0cdc1a5061206dc16f8beb033627e20dbcdaf034a0c2417a8661176a27e20d2c1a51e1a25320d2c09d12f605f44bc409d85ee05fc04e897509ee253416f8219207a25e204ec1a509ee0bdc84c85eb03ee02745f641a5834a13dc4bb830913ed06960bf81b7034a25d20dbc4f702fe0c240d7c9f5034b0bdc9198219206905fe0bf8979034a05fc18589c0834b05fc76b8ff112f229a418482fb13f105fe0d28f1d034a06bc0db830902fe3c644fd41b7834a06bc0bf897a834b06bc34281b7034a18a40df921f127906fe1858309138613dc4ca41b7836e0c2c18489c30cf626520dbc93d12f60c1c33d894c835f4164342866100b63b5c11582230cd61f5c3ea8d61196e474c04f81a5937e0c2c4bb419b9b5e1f5c3d28219202a066c0d1c97506123c344fa419b8d0a36bc3ea8cb70fae358476b822323a6035c9018010832f02ec4a4418f8c421b8a0c5ce051b99062630f8a5680fb134403e41858a56185c05283f106ee10da03ec53b00f9003e6118741001d060e3fc8d9e82af188490d40e98b1a03a20aac61f0f721fec89f86d682a732bc835404f840a3f5a025c04b009e27c476b814d93d605344ec804f13e236bc3ee86b10fae358433089ef1e7a163409a414d809e27c46d787dd0096185c76b89eb16f627ba027c04b029a27b4277804e8097054c4c9814d13da0b5416182f70095054e4c989ef0aba27c20a6c621029a264c161815713dd05360aa8f4b0ff21fec6b087b113de17fc8e282b902a627ac30a814d13e2170c2ea863104960a1c5ce823f0c2a17b43848af282ab27bc0ab829502a9055e2ff91c482ab0c3c4f785ff0b220bfc12585f50f661ff487181bb06221ccc6b087c510ae18fc06cc0f3088203620a6cdaf0fba1ac40a68ef9132505360a6815382a6199431088b71e95054e187806113e2054c6dc886c82a708bc92c40618c42162c303806101be08ec8a6414d9dae27aa0a2c22117ad046689b8eb10d42046493681e9069504e632d879e822304e47cf41098aba3a0a001c003035d03b6001824c81cb000c79b40e18006497205fc003017d036600186d2819f181c32e82c9033502d682c8c8a81633a4c84b40a98d660b8a053c21f17ad028e0188b2a813f2e0c2ca822c813b02740eb81d513e5027647c81d91239026652f84ef14b1024e16182c91329) (ReplayFast.packedGroup 6 0x1a22040c00500fe29bc01f898903ae28cc53d861f004a041c1ad407f80722824463807f09021a842928e9709d239c40408bd903d20492040c0c7019901fe002803f131229440908521170e35b401c8a0900fe274418586890df6441c271815d01ce0ada03fc03914122e5c45182790d9500e601f8989016200e46b6803f13120c2403f87390de62eec5288481004a2744577906f1c9e04748ad8a3280ff00fc4c48309184500e603f830f14de121c01f89891ada0bfc1808f5d02ba001401c8baf170e137c5ed4039807e2624463811d02420b8c5289183007101fe01f90690642158c537898906120cb439c86f31ada3c0405c8b870a72149c5d4800502ba46ac08e879a807f231c0e18081146601fc504852b13a23d1c18382c102da3c6c76f8329061e3b2c1958a510e8200fa040c8c7010202940b586171e360ea4629808e80ff01fc42280e514de008c49840e583de138c15b407f815a29bc03f852b118e0294954861701ca0614074834103022fea074d2a9118e0d0c072c1851dc502b60f78531015a2e5c0b68f1b04f60682056c0ad0a72366a056cbe51c5629440078a7b146642c4594815080f701ec0728015004a02b45c381150362344205cc32d1a221a6439b40ad815a29ba03dc931060e27440128a510f5a29bc05c868701ca231c0ee8d7d020e1e641f387750ca2445c24b807b023a3cd459540e5861e0c040ae8edf001e29bc49881dd108a294408384f881c7030430b80a5141205a4064ca7b0362187c46387ad075200cc16491c5239a048a060d14914663fec060802514a229ec85880c88183186406040cb818228cc504868b2292003c28a80bb0a62231c1828301055e0c3c18f92a713a209ec2a481a08183452400780cb1dce0302065c15d0a623ac45048a332292003c28a8ffb017629ec858861f09f614e40648a511b4e009426e8ab913a22ccc2bf40c98c3e0574007920b21a21e2c3c6864f0f661ffc89f8ef4818314c47588a09146614547fd80bb254e274427888c714f642c48bb812307221eb48e68026817734dc5c3402393a2008c05d89890c0a294409081d70616154c0838519170e053c0608689001e14e437d91431e9d008e7a38a3314a214645c389d101922624045830b0045032605c89d1170e294428c8553020e3d1c06080bb1311030618591b08177154c00a40b98aa614e476d82aa816b154c5c7807f9466119c7fd852b02da29ec76d8e230a720f8c0b7407d8aa6375403e800f02da2e4c19e8ede80d7154c2948617118e26240eb86910d4610141c3837700de30440198be7067601ac03f407d8aa60454528814f00fa2622059c15d0f9d02c60ea8930815b07744984099a3122d62049c615044209548f388a30469024632e8c08810f14dc05280211c560bfc0da808e80ff14a488f817324ca325c58c406f843e2b8a02bc2970542090a026cd610f4a163409a8ee4807b195c5954039997e00946684017802e13346d787dd0d6200d401c847f090e364c01e83ad076a0eec25d8d0f0862013407e857f20ea0bd40c7922111ed00f600b803908fe00f426684c905ce0ba45fb863100de015c656406f8c62021c80984d31771015e00b8039007a133426482e917ee121c007853d0c62198423d8daf0faa196c6518cbb188a0a7c103806f00ae0e82037c017007211fc01a85c705ea019403091c30592281a01ec03908fe195c00b8539097a0bd46c9806f1b5e1f5465b87dd0e2e402c45a861b061e4854179822f0172062c7b38285007a091a01cc017006a01fc1d283ad076a0eec63e8091012619646c984cd0b3e00e410a821319e6344c085828511d615fc29c84c101f5024e7278ddd00b901fe00b8035099a130c26386590a720ba403f8dbb0bc501fe2c4803919e204041eb836b06ba167c10a90e51a26364c08582851b5e1f5c3d282f5235a16946f689cd0c3a273a01cc01d003e167a00bc4cd0cce0f0401c801700fe17bc7308657239a024470d82cc812337f40608e0a80ff16bc02d4017899a0f0432c803907a6364c03f813d009a030403980fd1656024406284c9124e024c333805b002e17ba049c48705ba1a0410f820d0161024623f84cd05ce12f42bf86d505ea0244340821f002a02ea048c1b500b901fe32c848721da0324026c7f11bfa0b8a022c529001d00ae8c08dc0801f003c01584e71a7e011475a89f6808b00ac00784e71a7e06bc05b802a801f00ac17b8fab00560bdc919800f008a17ac52f804d1002082c18782ec808b1fb4015400f8056003c69c8045012648cc19082f701220264511851f0c0e086481a8a6500fe13bc52d40999bce00aa049c00f005616841908d39246634b417b812d0c0e0b540498e1301de3e5c1768eb5022a0c3c0ce8307100226fa048c5370c2e029404881531ffe3b8a048c0a50c2e391423883ec805700ac0488ed7011200ac04c89f502fa298204cc0ad016600ac6d787d70f4a405410c800f1d9605f404c40b3815a0224048802b1b5e1f7435887d7001e27e44538a2302c62904087813116c6296a056c02b0cc202240488daf0fba1ac43eb8d610f4a003c29b80f9014a27e430380610f5a299416480690c8e186c2328293200e390468787cb1559024601580910432016c048802b0112024c2c18a6104362702048c02b23a202246d787e10e821f7435887d70e46))) (q (q (ReplayFast.packedGroup 6 0x281c49784430c4e0c1c6e28f91240a03840ed830f0ee23b7c00c8468803b013430b80a50a6e3ddc3d6801f0039013609f800f009e36bc026800714da05f44fe404f801e41d412d8daf0faa32dc3ee86b10fb2001c0bb865b0a620e4409d8a3d0d56013c5038863061a47642c192090a7e0afc06c404f800e28f40078daf20ea1f5c3ba817d149e28c4497847d04de0b2427184d3092a047484189611ef20b8c20082db18dd01363ec80070a7645fc5e68025149e0f9450a4043899e19bc3ef879d0fae1e1c3ba8178808309dc70b40178456016a003c017004a001a00bc007002e168483a8daf0fae1e940208057009e169c10c805d00861dd41718eed023a0184269865500990186487817d11e9013e02180170b4241d46d787dd0d621f5c00385890c9e16342c5888313c628d45dd896300c2059c2d1804e80c3070c4744057808236bc3eb87750f4a018400386cb00ae09e44514057802e36bc3eb87a50082168483a8775000e086480a85a70b12194c45180570cb209dc65581191456133c0dc406180da051a02bc50f1d620452021cdaf02c61f5a020c017008219846d787d902aa2862020c041000e4164021804d8386003a021c0410086086400390591b5e1f7435887d700c201345298bd7239a385a021c5150082001c3038daf0fba1ac43eb87a50cce40542d3888f14a6162432786531d6614ec02180390096013e03483170fc9010600b86071b5e1f5c3d2805d0432169c2c490150fb2001c32d8225043e3efc0078f0d23be25bc18489ee805736a46c9828c805325fc00740178052199c2d0800706ee185c015852f08e23d647148d0f06ca005c76285ee8057001c6d787d70f4a3584727802906ee00ac82c8041003f0ddc6738367003e028a015c6010b1a405410c82e3136e3f9a014c029094e001a014d0591c9e001c6d787d5196e1f64014806f0112010446e802b0066003c027896f179a018429c8011075a433a027c5170cc2013c86580cf13dd013e0488900808302246d787d91c9e045400386670d4634bc00780410122280491f804a8083260491f896e805714a446e803315ae31ac88f40298c2e14dc05287ad003b0ea41c88032802f11c41ed8d931701001e00b8daf0fae1e940208607003a005c6d787d70f4a168433386cb0fb60bd410c91f9045a417c7a085ab000e07fc107804f189a17bc01487110eb22dfc6268daf0fba1ac456d8c4f0d5e174462540299b5e1f5c3d28f410fba1ac438b8233057e015c948401d835a005c6d787d5196e168436587db003a28fc116830f06360c6401488731e060bd43508fc110ca4b0a00ec6cb05ea47e417640199792003a00bc5a1002e00648d68f8e8033006400a81151c9e36bc3eb87a500ba207c6de4019802e168432d801d2292003c04d8daf20461f5c3ec87a50c6600648ef8a1924f2268200ecdaf0fae1e942d0801d235a18ca00ec02b001e005c3038f8f0032007449d402b9b5e1f5c6b087a50b423a1479283e30b1200ac8d685a700ce086c5be894480cf005c6d787d70b4246b409c87a50a42019c47392791231019e00b8daf0fae16848d681390a42012c3f0874103aa3464198402b9c9e120429685a10056017200ecdaf0fc21d043eb8723038a012a00cc5131f1d005e6d780170cc22ed4766401780320b841718685043245340088daf0fae1e942d5836b0b4e162482c83ad09e6005400b8d15244a05942f282bd2282138c82d4019824e41640968019003a019c01985a10cce47341d28caf09e6005c2668b5080cf41642d080310156019c18082ff002a05947a68d1d10e613cc00b8dcf042a19fc1794067815600c482c85a10cce0c7c27980150136005c26688731b9e0f841ec83ad0bdd007609686850b420b7c10c822d041e082c8a682ed00220c3c8d082f1097e32f200cc5a11c9e006442281968033198472786850b4213a400c801d0cd62f4c87387d706d6030c02e401989d2393c0c380191f1608b402e401d9c9e1a142d0801d0cd61f5c3d2817b00ba417c84b405983822a5c64240398d9600e406986a10a62019a01fc2dd22c100e616782d11f1207bc2988eb1050206842718d25011a305a011c03900f6008a01cc023007e01fc5378005010200940354023800a00e450488c700b20eac4228a6f004601f405a4059800a003c01c8a0913120164047808a80f700fc02c403980f602b44c4853100720e4419080e30196185c05280c880f702b403d8988807302b44c4807b01622744056898905c6086401c80bb015d00e601c800f0a2a144c5198e4f14a102c64e882c1060e02b44c48039001e0474098800514a22e1c011851308fa29bc3028d6b0fa21aac66e84cd1a4e1ddc187813706020dac0608471205502be1838605115502b66b68005007205dc056808b00b102b60bb8039118e02b402c83a3035621ba056c00503aa0c245288bbb0e72308a047c4f1015a3c32045c00f14de053c0128a5080b30014047805900fe29bc01185270f35016604782e304322744161860b13120c2c00790970a2e092c82f808b199a01648168b86811f047404791550496022c727905481172744161860b13120c2c51986770116406c5408a8305aa0ccc6f181750601023e4e8860b13120c2c002807f14de41a40eb80230902149c72780af1466022c23386a7031a342c7cc86fb150a) (ReplayFast.packedGroup 6 0x187c91084711f021f12026c01d0a42053201fc5a1011e00dc30f90151b561e943e28ef9007e148400e8e2b00b900fe01d8e2b0299001e01b803f013e184c1c28471000d00fe5ab803780fa393c08a401f80c60184780805e803701240a68f010031002e00580250036016c01f8065006e007a00dc01b009e008a00dc0710112015c00f82c5060e0cac39c8741007e0194005867d0036013428a800f09d2439a038c03f00ca007c0448057058a0c1c005830f1dbe0bfc007824b009e008c32e81a9199d013e03c800a807f393c00540378016022402b807900460b045bb400b806e01fc01b800b001e02240278037002e002c00785250bfa00fc03d8071061e0c0417f817104a60e547858ad707262efa038c08900ae200478e80be809f354c00b40378112015c027803700b62eec39c80ad0142308a01bc037001646ec00740378016003c01f81c28017013c0448057007e13c4289800b009a0204002814f016a35f402d87990eea1e1c00a8077208e01c4011836d00c9002e005807f0112015c005801f060e013c289865f0f3e1a2439c87c50e523e44160830f1dee22ac912821b00461c3c0ab80be8017022402b800b002e01ec0618f1d1e22237405f8bb30ef60c02005c04f0a26197c04480570016016c05686890df600dc1878d1101430754002403780b6022402b830102ba001401b810c8017144c0448057007e14c43d680770722008c063830f06020bfc0b2825304aa028401980650016059c3e29221239a022a063c03f0a620e443d6808900ae200405f88cf014e00f2000c001031102be00080ae80470004011400580020012061c0010361030600081bc806f000401b40bf8002048a05ec00120f902ee000907e8173000480240b580024aea058c001239d02b60008ff8814700047fd409f80022ad204bc0010c0902460009084811f0004650408d80023d1a045c00117a9020600090cc80ff00048dc407d8002461a03dc0011ad901b60008a0280d7000450d4067800226b2032c0011471018e00089e480c30004516405f8002259202ec001128d016e000898e80af0004507404f8002295a026c00114e900fe00088d6807700044dc40358002267a00fc00113ad00760008956803300044b8401780024662005c00106d60db40118227187a21ac79740098002026c6ba80228007000430f89d68003000c04b80008007000c000805b001217f430985b7002e016c1118f8f022a137c082400980120004001800b0a1e3b5c8d78f8f002f00040018ed7002a000402d8223002e3b5c8759059013d002e2878ed71b5e1f5c32d8d8f1c9e14dc294800f001643ac3cf400b807648fc83940098006199c719400380021984005801900060074004805b235e04246db90eb002e088c82c80d70b2a3b14564401d8002016c0008017090e33fc292854309c63db42438ae880070064005800100b6005c00f801d000614945cb85b30a86138c742803507ba3c1200eceeb0001000e33080010016006400e8017003e46bc6db80030616200c2ae88971316186c76e4003801e1984000800b0032007400b801f235e36dc02d82230006160c02640038cc236dc10c8daf0faa32dc3ee86b10e2e1f5c6b0855305960afc026861f10fe4764904862b0376000c122805f01da03643b4871f08d20f9466a85f30b26429a001cdaf0faa32dc3308db7009a476443f81bb0c561f7435892090fae35843c380030ed211a401f815d233501364a2815b219623c201fc61f07ca330c32985f2803f1a8430983850dc2455c6b1401d8292143c43e89390aba368200cced70001002e0008ed70002002402d82191b5e1f7435891af0016200c161861b0c8e119400c8edd1b5e1f7435882c30c8e225c2ae88030fae1c8c3308a3521ba103c6da40199f8214e445a830f17123abc16d803e8017002400091af00b608646d787d5196e002c00e80190572034c5c4830f05ca03446a18cbb1a9a14e430d89d321563f0200ccdaf0fba1c5c00c8242803b19844ce81a70fca006606f822f0e1e274a005c009000246bc6d787d5196e1f74358866102fa160c2e3887f24120ae418784651712266c2f480351949002600080090c2637a41c286e108e2343c6c984e307b1002623880010c260e14003c6e10a4a150c88384e30afe3c1405e4001800e002c0008009003e006400e80011f1e393c811401f803a11fc00580070a2e003c00f918500871374094401f9c9e007200cc0010016001c00c401d8002002c0038009000e002c000801d1b5e1f5465b87d71ac2198400f80430b360c2c4e791d3139a25fc00790cb11d9007600f8001003a3e3c0058001000e1484004401d800e0072021c115000e196c6d787d700321e7a00fc001235900764d9855d149d00660d98c808013261c2ae89408003002c00386670cc236bc3eb87750002261c0128a4f001229b42678043001e006469786a3125e057c8df4019800e261c2678daf0fbe1e741be8a308013001c4c38a4f001241d45dd8089140d00260038a4f0c2e24bc03290cb1776003c5cb8a06800336bc3ea8cb70fba1ac4330825b23b2160c2ff920910fe05f416582bf088206ec6d787dd0e2e001c188872f0e621c1c05f806300be0004004821d0489002e0448007003a37b46d787dd0e2e002c8d687e10e821ac43ec80070cb6160c3238641139e)) (q (ReplayFast.packedGroup 6 0x5602b80710989004e1738f94801f00242718301001e0504921805700e200a432c8b750b3d003e27182f318e20eb4014905d24850026613911902860c7c37688ba800700240018f190006001c05c809105aa02fc005807f011618c454780128007000c2ca90d32406015c0078d1d0e1d000e003800d00462e1c04b800b036602e439587a90d6249e400180690069004e39580f50fa1003e88c92430609003603c802508fe0034099800f1b821b2c0118025108a11fc0068133001e02e432e847f004a003442281330256003c0038e4f011a1f4465b879717d202fc8e9800a801f3704919400d804a11fc05484a88013004c006800120b248b4004801500621a3c345800f0602106418e8ad310e619642a484ae801f004c916905900020034004801500621a3c34581691a92138c05589a4801b00e4180830f226e000482c8013001a1a140488111017e18844b5400d8042003c32f800d0a2600e4180830f005a004c82c860b0fa232dc85c8111017d00e601d924f007100ee0b4905902c2004a01cc169001a008400790590026002c06188c314763c9c3bc877301ea02fa010c079002700840094031818a079c0b28fba804300c4000802080670db40314031800200c430c800c8063008c000802d0c1e19747e5803100c60c1c10d88ab0a2634dc035403180160f940118001005a1864018821b1f6d00c61b5836d1732003a004c68b00020022016c00b000200c40168067012217fc30f809b238a008c6c780be805b00c400082d50c1200d4164802d017e0ffc00580030066057403284fb07ca14e466b91cd007602b48688c550b1a489405a40338016000468a919b060a3d6c76582e3042a084423d803b023a11842f48afb004500b6000803107fe02c4048802c8063014c009400f800200ec30582c3001e02fc016c621238a002a007c013109e012c29880010076003482c802d00d6145400780eb1e4e1404461402d8002363c010c09b0045003e0118b87043602ba006c06520b2000400686571eb50036009800d00e20282006c0130042016c3488001001a003c7b8856f03420c146098d1f15360c02006c0130042016c000805d060a34548cd83f704ae3d3468f8a7f0046068400685be8043000404080a107c6116422e83010016030c8cd830f0f9645dc05f4013802a0006005802d0002008417e806502ca416418e80310a6200e430b80a51f66054c67c8cf7002500c602180230b1a1804000830f005a05a4032815d0c3e00c41f2811f22ee11ec05f87ad17d100c6010803900c6010c011860100020c3c82c87ad0166138c58988010a7202fc053804e800300b40b4813b005a01940ae802100724164021802305fe002c03d824b0b1a000401992670f7a35843c687c5198602cc4204001801611f402580010dae35843e28068805b0c04010802d007e4164018830504aa00f2018c021005a00fc2988391006100fe82c8531033e36043f781ed0ad215b4624845f07b100c6021802d0a720c3c011800b17d20c14125808b04c900b60109059008200fc097802d004e00c404e402d805a027201fc02120b200cc020830f0092008402180a3008e0744028803f00c2002a01fc0210086028c02480390a62008c32e836d0a26018c68887ad072202cc5f4803f017d018603583e522ee390c05f40518086028c01183050496002c2c692670f721e9c772404780420c7c82c831d10e62e12020c489004241641828255008214c402340498042416429883010f5a0e44182802704a6017404f800f011e073c53f89bd15310086024806500a2185c0528dd50d460d14470802080a3012402d806500a202140f5807680a3012402d80650d461a44180804900b60194030827b0342070403e8051014101f67ed8c2880c301941824049817601f402180230016187c041806107ca26ac3dc80250f4e1ddc05e8049204a31cc09b40838016187c02180230a760c141258ee704c901f60ae816900fa010c01180bb00c204ec05e804908fa3764005407d8a76057403e84fb001501f6012816902ba020c021802300fa37543518313010d01f629d806b241e1e2c3c687b30ffe002c30f86d71ce61a6a03bc05700ee003a010c537014a00840328b93010a07ac12e80dd0126028203bc07700fa2b3a059c2c900c50286032805b014101163518ced008a177405d8617001617fc30f80b30046089c78880c103ee00ac78e80bf046a0cdc8e240b38c3e16345bd877901660864171811d018e092c7438d610f8a01a4036804b1f060012063d119060a044c92140b38c3e40545b48dab0f46092c03680b3060902ee82c86170a6e02943d68e410752370c2358473020602ec06e8a9b05523eca05dc16522322a7c5c94033814a14dc30b83910f5a0ea47638032816b1c3c011402f805e06645e0814b15e102b627883fa801f142400740a18a16003a04fc50d001d024e1f7800e811f0fcc00740818a8a003a03ec54d001d01de2a7800e80e3150c007406582da003a02ec48d001d016e295800e80af121c007404f807a2ba2026c1450125010e82c8076807f18844be401f80c6018402f801f02ba2eba01bc1210009007e180830f003d001e0038037007e02ec2408042807f393c003c03f0046001c047403f801600fc10d804d00ba148401d404d8b42023c01b8e2b009a185c005850f0d06) (q (ReplayFast.packedGroup 4 0x2bac8f78c928013022402588010021001e00084f700022c7c18782ef05da00047b38007000600345db84e70282050c919868b0d1a4b0c7b1820b1eaa3ffc69680db00aa34ac163804f05123f6c0c98e24800f3eac0004005800217ac1ea83c119e218ec06a40039f2e00060448003001a003c03d800b0012004c00780230cba000400386890df61cac35887b30b1a187c743824b060a0bfc0ae830f003601a400e806d006e03fc0024013801e01ec0058023000201140098ee50f4a1f1430f864100d202cc5d5806c8027004c18480330095004e00c836d00bd003e82c82270016185404c8f1d049602fc318808b001e0c3c8ba85d4801f089c30a809904a63c447f8802b00f200047f3804d023a0c040898bb3154219146628e6f1ba233ac67b800924862c04060801707ee2a245fa8c011582007c5fe84671acd002600280030002003482c84e30012003c7888615044e01d40158099011618c41298873113603740098301193a2ecc921809500e241b2009c01300b200ba007c00d0006138c000806f001e004c00a82e51ca6316200ac4e3001a000c000806f001e004c00a905900120c74439889b189200841d690110b0a4752010c00d00060004009811b004641642f78021060a092c005808b18fa2da4013821900e61762010cc7d2485) (ReplayFast.packedGroup 2 0x417b80010112001c05b836f0bd648cc10c8003000a00444008d8d11f9000e000923304320dbc2f580b70112000c004819114d627fc6d58a70801300049198219016e000c0448007100236344fe40058002139c9198d2d00aa0dbc2f5800d0112001c00484d118f6356c00880050c42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31050 : (runProg 6 (evenMask 217) (s31050,get4 s31050 0) p31050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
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
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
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
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31050 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z814 1),(R Z5634 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1925,Z7482,Z1925,Z1925⟩,(R u62 Z2777 62)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4539 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1118,Z6057,Z1118,Z1118⟩,⟨(R u121 Z2115 121),(R Z7743 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z3123 u122 122)⟩,⟨⟨(R u71 Z367 71),(R (R Z4834 u76 76) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z6890,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,Z2332,Z3471⟩,⟨⟨Z664,(R Z5038 u117 117),Z664,Z664⟩,⟨Z1746,(R Z7143 u52 52),Z1746,Z1746⟩,Z2503,Z3729⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4031 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,Z5727,Z897,Z897⟩,⟨Z1957,(R Z7578 u28 28),Z1957,Z1957⟩,(R u63 (R u56 Z2830 56) 63)⟩,⟨⟨Z291,Z4627,Z291,Z291⟩,⟨(R u7 Z1148 7),Z6744,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2177,(R Z7830 u52 52),Z2177,Z2177⟩,(R u126 Z3306 126)⟩,⟨⟨Z453,(R (R Z4879 u76 76) u117 117),Z453,Z453⟩,⟨Z1606,Z6920,Z1606,Z1606⟩,(R u62 Z2367 62),Z3527⟩,⟨⟨(R Z702 u94 94),Z5258,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1790 u36 36) u43 43),Z7211,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,Z2560,Z3764⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4201,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z982 20),(R Z5764 u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1986 7),(R Z7628 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z318 71),(R Z4679 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u20 Z1193 20),Z6792,(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u107 Z2233 107),Z3372⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z4931,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨Z1650,Z6979,Z1650,Z1650⟩,(R Z2423 u43 43),Z3619⟩,⟨⟨(R u71 Z739 71),(R Z5288 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1854 100),Z7289,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R Z2612 u122 122),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4443,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R Z5824 u117 117),Z1079,Z1079⟩,⟨(R u71 Z2022 71),Z7705,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u7 Z335 7),(R (R Z4747 u76 76) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z6832,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,(R u107 Z2271 107),Z3427⟩,⟨⟨Z621,Z5007,Z621,Z621⟩,⟨(R u65 Z1700 65),Z7026,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2478 u64 64),Z3671⟩,⟨⟨Z780,Z5603,Z780,Z780⟩,⟨(R u100 Z1870 100),Z7419,(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R Z2663 u123 123),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3982 u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z827 1),Z5641,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1935,Z7496,Z1935,Z1935⟩,(R u62 (R u56 Z2786 56) 62)⟩,⟨⟨Z247,Z4561,Z247,Z247⟩,⟨(R Z1126 u94 94),Z6345,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7753 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z387,(R Z4852 u76 76),Z387,Z387⟩,⟨(R u62 Z1516 62),Z6894,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R Z2344 u125 125),Z3500⟩,⟨⟨Z676,Z5045,Z676,Z676⟩,⟨(R u100 Z1752 100),(R Z7156 u52 52),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2507,Z3737⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4043 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z909,Z5733,Z909,Z909⟩,⟨Z1965,Z7587,Z1965,Z1965⟩,(R u63 Z2836 63)⟩,⟨⟨Z295,Z4641,Z295,Z295⟩,⟨(R u71 Z1163 71),Z6751,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2186 u122 122),(R Z7848 u52 52),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3322⟩,⟨⟨Z473,(R (R Z4885 u76 76) u117 117),Z473,Z473⟩,⟨Z1620,Z6928,Z1620,Z1620⟩,(R u126 Z2382 126),Z3534⟩,⟨⟨(R u7 Z707 7),Z5263,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u107 (R u100 Z1796 100) 107),Z7241,(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,Z2585,Z3780⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4227,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5770 u117 117),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u7 Z1993 7),(R Z7641 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2933 57)⟩,⟨⟨(R u71 Z322 71),(R Z4694 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z6800,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,(R (R u107 Z2240 107) u123 123),Z3380⟩,⟨⟨Z550,Z4980,Z550,Z550⟩,⟨(R Z1655 u94 94),(R Z6990 u52 52),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u107 Z2432 107),Z3635⟩,⟨⟨(R u71 Z746 71),(R Z5294 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1858 100),Z7306,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R Z2635 u52 52),Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4448,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1098,(R Z5833 u117 117),Z1098,Z1098⟩,⟨(R Z2052 u36 36),Z7714,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u7 Z339 7),(R Z4776 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1375 91),Z6838,(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u100 Z2279 100),Z3441⟩,⟨⟨(R u93 Z631 93),Z5014,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1706,Z7038,Z1706,Z1706⟩,Z2487,Z3689⟩,⟨⟨Z794,Z5610,Z794,Z794⟩,⟨Z1893,(R Z7442 u52 52),Z1893,Z1893⟩,(R u100 Z2695 100),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4011 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z5709,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1942,(R Z7512 u28 28),Z1942,Z1942⟩,(R u62 Z2792 62)⟩,⟨⟨Z270,(R Z4573 u117 117),Z270,Z270⟩,⟨(R u7 Z1132 7),(R Z6565 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,(R Z7763 u28 28),Z2136,Z2136⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u65 Z415 65),(R Z4857 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1574 u27 27) u29 29),Z6898,(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,(R u62 Z2351 62),Z3506⟩,⟨⟨Z680,Z5236,Z680,Z680⟩,⟨Z1756,(R Z7172 u52 52),Z1756,Z1756⟩,(R u57 Z2518 57),Z3750⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4079,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z924 20),(R Z5739 u117 117),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1972,(R Z7591 u28 28),Z1972,Z1972⟩,(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨⟨(R u7 Z302 7),Z4650,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1171 71),Z6763,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u107 Z2217 107),Z3335⟩,⟨⟨(R u90 Z485 90),(R Z4892 u76 76),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1632 u28 28) u64 64),Z6940,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R u126 Z2390 126),Z3610⟩,⟨⟨(R u7 Z716 7),Z5270,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1846 100),(R (R Z7255 u28 28) u52 52),(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2596,Z3787⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4247,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1050,Z5777,Z1050,Z1050⟩,⟨(R u71 Z2007 71),Z7677,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z327 71),Z4704,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1222,(R Z6808 u28 28),Z1222,Z1222⟩,Z2255,Z3386⟩,⟨⟨Z557,Z4985,Z557,Z557⟩,⟨(R u1 Z1663 1),(R Z7000 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2451 u127 127),Z3644⟩,⟨⟨Z758,Z5301,Z758,Z758⟩,⟨(R u100 Z1862 100),(R Z7356 u28 28),(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z2645,Z3833⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4455 u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1102,(R Z5843 u117 117),Z1102,Z1102⟩,⟨(R u100 Z2067 100),(R Z7721 u52 52),(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3114⟩,⟨⟨(R u7 Z343 7),(R (R Z4780 u76 76) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),Z6880,(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩,Z2295,Z3451⟩,⟨⟨(R u93 Z641 93),Z5019,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1734 u36 36),Z7049,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2493,Z3696⟩,⟨⟨Z804,Z5615,Z804,Z804⟩,⟨Z1902,(R Z7459 u52 52),Z1902,Z1902⟩,Z2735,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4023 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R Z5713 u117 117),Z864,Z864⟩,⟨Z1952,(R (R Z7529 u28 28) u52 52),Z1952,Z1952⟩,(R (R Z2821 u117 117) u120 120)⟩,⟨⟨Z287,Z4623,Z287,Z287⟩,⟨(R u7 Z1141 7),Z6733,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2160,Z7807,Z2160,Z2160⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z431 65),(R (R Z4864 u76 76) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1584 91),Z6909,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u62 Z2360 62),Z3515⟩,⟨⟨Z691,Z5241,Z691,Z691⟩,⟨Z1765,(R Z7200 u52 52),Z1765,Z1765⟩,(R u121 Z2542 121),Z3759⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4099,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z966 u84 84),(R Z5748 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1976,(R (R Z7595 u28 28) u52 52),Z1976,Z1976⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u7 Z312 7),(R Z4659 u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1182,Z6780,Z1182,Z1182⟩,(R u107 Z2224 107),Z3352⟩,⟨⟨(R Z514 u27 27),Z4926,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1640,Z6965,Z1640,Z1640⟩,Z2401,Z3615⟩,⟨⟨(R u7 Z723 7),Z5275,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1850 100),(R Z7270 u52 52),(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R Z2607 u122 122),Z3805⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4431,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1072 u117 117),Z5817,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2016 71),(R Z7693 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R (R u121 (R Z2964 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z331 71),(R Z4741 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6815,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R (R Z2266 u36 36) u43 43),Z3417⟩,⟨⟨(R Z569 u28 28),Z5002,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u65 Z1692 65),(R Z7020 u52 52),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2463,Z3651⟩,⟨⟨Z774,Z5598,Z774,Z774⟩,⟨(R u100 Z1866 100),Z7407,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2655,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4524,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1109,Z5855,Z1109,Z1109⟩,⟨(R Z2080 u120 120),(R Z7732 u52 52),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R (R Z3118 u122 122) u123 123)⟩,⟨⟨(R u71 Z363 71),(R Z4830 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1427 91),Z6886,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2318 u61 61),Z3456⟩,⟨⟨Z653,(R Z5032 u117 117),Z653,Z653⟩,⟨(R u100 Z1740 100),(R Z7097 u28 28),(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2499,Z3712⟩,⟨⟨Z808,(R Z5628 u117 117),Z808,Z808⟩,⟨(R Z1921 u117 117),(R Z7472 u52 52),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R Z2744 u61 61),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3947,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),Z5636,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1928,Z7485,Z1928,Z1928⟩,(R u62 Z2780 62)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4540 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1121,(R Z6061 u28 28),Z1121,Z1121⟩,⟨(R u121 Z2117 121),(R Z7747 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z368 71),(R Z4836 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z6891 u28 28),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2334,Z3472⟩,⟨⟨Z673,Z5040,Z673,Z673⟩,⟨(R u100 Z1749 100),Z7146,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2504,Z3732⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4034 u76 76) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z899 90),(R Z5728 u117 117),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1960,Z7583,Z1960,Z1960⟩,(R u56 Z2831 56)⟩,⟨⟨Z292,Z4631,Z292,Z292⟩,⟨(R u7 Z1149 7),(R Z6746 u52 52),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2180,(R Z7832 u52 52),Z2180,Z2180⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z462,(R Z4881 u76 76),Z462,Z462⟩,⟨Z1608,(R Z6922 u28 28),Z1608,Z1608⟩,(R u62 Z2368 62),Z3528⟩,⟨⟨(R Z703 u94 94),Z5260,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1791 u43 43),Z7216,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2570,Z3775⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4203,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5766,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u7 Z1987 7),(R Z7630 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u56 Z2902 56) u64 64)⟩,⟨⟨(R u71 Z319 71),Z4686,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z6793,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,(R (R u107 Z2236 107) u123 123),Z3373⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z4932,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨Z1651,(R Z6980 u52 52),Z1651,Z1651⟩,(R u107 Z2428 107),Z3620⟩,⟨⟨(R u71 Z740 71),Z5290,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1855 100),(R Z7292 u52 52),(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2613,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4445,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,Z5826,Z1082,Z1082⟩,⟨(R u71 Z2023 71),Z7711,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z336 7),(R Z4749 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z6833,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,(R u107 (R u100 Z2273 100) 107),Z3428⟩,⟨⟨(R Z625 u29 29),(R Z5008 u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1701 65),(R Z7029 u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2480 u64 64),Z3672⟩,⟨⟨Z783,(R Z5604 u117 117),Z783,Z783⟩,⟨Z1871,(R Z7421 u52 52),Z1871,Z1871⟩,(R Z2664 u123 123),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3983 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R Z5643 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1936,Z7497,Z1936,Z1936⟩,(R u62 (R u56 Z2787 56) 62)⟩,⟨⟨Z267,Z4563,Z267,Z267⟩,⟨(R Z1127 u94 94),(R Z6409 u28 28),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7754 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u1 Z389 1),(R Z4853 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 Z1520 62),Z6895,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2345 u125 125),Z3501⟩,⟨⟨Z677,(R Z5047 u117 117),Z677,Z677⟩,⟨(R u100 Z1753 100),Z7158,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u57 Z2509 57),Z3738⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4044 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z910 90),(R Z5734 u117 117),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1966,(R Z7588 u28 28),Z1966,Z1966⟩,(R u63 Z2839 63)⟩,⟨⟨Z296,Z4642,Z296,Z296⟩,⟨(R u71 Z1165 71),Z6753,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2187 u122 122),(R Z7851 u52 52),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3325⟩,⟨⟨(R u90 Z476 90),(R Z4887 u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6930 u52 52),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u126 Z2384 126),Z3603⟩,⟨⟨(R u7 Z710 7),(R Z5264 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1797 100),Z7244,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R Z2586 u52 52),Z3782⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4235,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,Z5772,Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R Z7645 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2935 57)⟩,⟨⟨(R u71 Z324 71),(R Z4695 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z6802,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,(R (R u107 Z2241 107) u123 123),Z3382⟩,⟨⟨Z551,Z4981,Z551,Z551⟩,⟨(R Z1656 u94 94),(R Z6993 u28 28),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u107 Z2434 107),Z3637⟩,⟨⟨(R u71 Z748 71),Z5296,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1859 100),(R Z7322 u28 28),(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2640,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4450,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1099,Z5838,Z1099,Z1099⟩,⟨(R u100 Z2057 100),(R Z7716 u52 52),(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u7 Z340 7),(R Z4777 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z6844 u28 28),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,Z2280,Z3443⟩,⟨⟨Z632,Z5015,Z632,Z632⟩,⟨Z1712,Z7039,Z1712,Z1712⟩,Z2488,Z3690⟩,⟨⟨Z798,Z5611,Z798,Z798⟩,⟨Z1894,(R Z7448 u28 28),Z1894,Z1894⟩,(R u100 Z2700 100),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4018 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z853 65),Z5710,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1948,Z7516,Z1948,Z1948⟩,(R u126 Z2815 126)⟩,⟨⟨Z271,(R Z4575 u117 117),Z271,Z271⟩,⟨(R u7 Z1135 7),Z6713,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,(R Z7765 u28 28),Z2151,Z2151⟩,(R u63 Z3231 63)⟩,⟨⟨(R u65 Z418 65),(R Z4860 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z6899 u52 52),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,(R u62 Z2354 62),Z3509⟩,⟨⟨Z683,Z5237,Z683,Z683⟩,⟨Z1757,(R Z7186 u52 52),Z1757,Z1757⟩,(R u57 Z2525 57),Z3753⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4083,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z943 u27 27),Z5741,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1973,(R Z7592 u28 28),Z1973,Z1973⟩,(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨⟨(R u7 Z304 7),Z4654,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),Z6766,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u107 Z2219 107),Z3337⟩,⟨⟨(R u90 Z486 90),(R (R Z4894 u76 76) u117 117),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1637,(R Z6944 u52 52),Z1637,Z1637⟩,(R u126 Z2391 126),Z3611⟩,⟨⟨(R u7 Z719 7),Z5271,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1847 100),(R Z7263 u52 52),(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2599,Z3789⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4248,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1051 93),(R Z5779 u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2010 71),(R Z7689 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z328 71),(R Z4714 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1229 u84 84),Z6811,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2258,Z3388⟩,⟨⟨Z559,Z4986,Z559,Z559⟩,⟨(R u1 Z1666 1),Z7003,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2454,Z3645⟩,⟨⟨Z764,(R Z5303 u117 117),Z764,Z764⟩,⟨(R u100 Z1863 100),Z7387,(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2646,Z3854⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4462,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1103,Z5845,Z1103,Z1103⟩,⟨(R u100 Z2069 100),Z7727,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3115⟩,⟨⟨(R u7 Z344 7),(R Z4782 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z6883 u52 52),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2297,Z3452⟩,⟨⟨(R u93 Z644 93),Z5029,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1735 u36 36),(R Z7051 u52 52),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2495,Z3707⟩,⟨⟨(R Z805 u76 76),Z5625,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1908,(R Z7466 u52 52),Z1908,Z1908⟩,(R Z2740 u61 61),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4024 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z877 20),Z5715,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1953,(R Z7562 u52 52),Z1953,Z1953⟩,Z2825⟩,⟨⟨Z288,Z4624,Z288,Z288⟩,⟨(R u7 Z1143 7),Z6734,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2161,(R Z7817 u52 52),Z2161,Z2161⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z436 u89 89),(R Z4866 u76 76),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u91 Z1585 91),Z6911,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u62 Z2362 62),Z3517⟩,⟨⟨Z693,Z5242,Z693,Z693⟩,⟨(R (R Z1787 u36 36) u43 43),Z7201,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,(R u121 Z2547 121),Z3760⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4103,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z971 20),Z5761,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1977,(R Z7596 u28 28),Z1977,Z1977⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨(R u7 Z314 7),Z4666,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u20 Z1183 20),Z6782,(R u20 Z1183 20),(R u20 Z1183 20)⟩,(R u107 Z2226 107),Z3353⟩,⟨⟨(R Z515 u43 43),Z4927,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1641,(R Z6972 u28 28),Z1641,Z1641⟩,(R u63 Z2404 63),Z3616⟩,⟨⟨(R u7 Z725 7),Z5285,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1851 100),(R Z7276 u52 52),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R Z2608 u122 122),Z3806⟩⟩,⟨⟨⟨Z87,Z4438,Z87,Z87⟩,⟨Z1076,(R Z5819 u117 117),Z1076,Z1076⟩,⟨(R u71 Z2018 71),(R (R Z7695 u28 28) u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z332 71),(R Z4744 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6816 u52 52),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R (R Z2267 u36 36) u43 43),Z3422⟩,⟨⟨(R Z572 u28 28),Z5004,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u65 Z1694 65),Z7022,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2472,Z3661⟩,⟨⟨Z775,Z5600,Z775,Z775⟩,⟨(R u100 Z1867 100),(R Z7409 u52 52),(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2658,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4527,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1112,(R Z5858 u117 117),Z1112,Z1112⟩,⟨Z2083,(R Z7737 u28 28),Z2083,Z2083⟩,(R (R Z3119 u122 122) u123 123)⟩,⟨⟨(R u71 Z364 71),(R Z4831 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u90 Z1433 90),Z6887,(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R Z2319 u61 61),Z3458⟩,⟨⟨Z654,Z5034,Z654,Z654⟩,⟨(R u100 Z1741 100),(R Z7105 u52 52),(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2500,Z3713⟩,⟨⟨(R Z809 u76 76),Z5630,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1922 u117 117),(R Z7477 u52 52),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R Z2745 u61 61),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3955,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),Z5638,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1929,(R Z7488 u52 52),Z1929,Z1929⟩,(R u62 Z2781 62)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4547,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1123 u94 94),Z6081,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2119 121),(R Z7750 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u71 Z369 71),(R Z4849 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z6892,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,Z2336,Z3475⟩,⟨⟨Z674,Z5042,Z674,Z674⟩,⟨(R u100 Z1750 100),Z7147,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2505,Z3733⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4035 u76 76) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z907 90),Z5730,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1962,Z7584,Z1962,Z1962⟩,(R u63 (R u56 Z2833 56) 63)⟩,⟨⟨Z293,(R Z4635 u117 117),Z293,Z293⟩,⟨(R u71 Z1158 71),Z6749,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2183 u122 122),(R Z7842 u52 52),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3319⟩,⟨⟨(R Z464 u26 26),(R Z4883 u76 76),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1609,Z6925,Z1609,Z1609⟩,(R u126 Z2377 126),Z3531⟩,⟨⟨(R Z704 u94 94),Z5261,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u107 (R u100 Z1793 100) 107),(R Z7217 u28 28),(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,(R Z2581 u52 52),Z3776⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4222,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z5768,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u7 Z1990 7),(R Z7632 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z320 71),Z4687,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 Z1197 56),Z6795,(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R (R u107 Z2238 107) u123 123),Z3375⟩,⟨⟨Z547,(R Z4933 u117 117),Z547,Z547⟩,⟨Z1652,(R Z6982 u28 28),Z1652,Z1652⟩,Z2429,Z3632⟩,⟨⟨(R u71 Z742 71),Z5292,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1856 100),Z7304,(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2632,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4446,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1087,(R Z5828 u117 117),Z1087,Z1087⟩,⟨Z2030,Z7712,Z2030,Z2030⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u7 Z337 7),(R Z4771 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1372 91),Z6835,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u107 Z2274 107),Z3430⟩,⟨⟨(R u93 Z628 93),Z5010,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1703 65),(R Z7032 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2482,Z3675⟩,⟨⟨Z787,Z5606,Z787,Z787⟩,⟨Z1879,(R Z7434 u28 28),Z1879,Z1879⟩,(R Z2665 u123 123),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3999 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),Z5645,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,(R Z7499 u52 52),Z1937,Z1937⟩,(R u62 Z2789 62)⟩,⟨⟨Z268,Z4564,Z268,Z268⟩,⟨(R Z1128 u94 94),(R Z6493 u28 28),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2126 121),(R Z7758 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u1 Z392 1),(R Z4854 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1521 u26 26) u29 29),Z6896,(R (R Z1521 u26 26) u29 29),(R (R Z1521 u26 26) u29 29)⟩,(R Z2346 u125 125),Z3503⟩,⟨⟨Z678,Z5049,Z678,Z678⟩,⟨(R u100 Z1754 100),(R Z7165 u52 52),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u57 Z2512 57),Z3739⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4055,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z913 u84 84),Z5736,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1969,(R Z7589 u28 28),Z1969,Z1969⟩,(R u63 Z2840 63)⟩,⟨⟨Z297,Z4643,Z297,Z297⟩,⟨(R u71 Z1167 71),Z6760,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2188 u122 122),(R Z7852 u52 52),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3326⟩,⟨⟨(R u90 Z483 90),(R Z4889 u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1629 u28 28) u64 64),Z6931,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u126 Z2386 126),Z3606⟩,⟨⟨(R u7 Z713 7),Z5266,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u107 (R u100 Z1799 100) 107),(R Z7246 u52 52),(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,Z2589,Z3783⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4239 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1044 u29 29),Z5774,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1996 7),(R (R Z7650 u28 28) u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u71 Z325 71),Z4702,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u56 Z1202 56),(R Z6804 u52 52),(R u56 Z1202 56),(R u56 Z1202 56)⟩,Z2242,Z3384⟩,⟨⟨Z553,Z4983,Z553,Z553⟩,⟨(R Z1658 u94 94),(R Z6995 u28 28),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u107 Z2438 107),Z3641⟩,⟨⟨(R u71 Z749 71),Z5298,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1860 100),Z7337,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2642,Z3831⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4451,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1100,(R Z5839 u117 117),Z1100,Z1100⟩,⟨Z2058,Z7717,Z2058,Z2058⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u7 Z341 7),(R Z4778 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R Z6846 u28 28) u52 52),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,(R u100 Z2282 100),Z3445⟩,⟨⟨(R u93 Z635 93),Z5016,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1729,Z7040,Z1729,Z1729⟩,Z2489,Z3691⟩,⟨⟨Z799,Z5612,Z799,Z799⟩,⟨Z1898,(R (R Z7451 u28 28) u52 52),Z1898,Z1898⟩,(R u100 Z2706 100),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4019 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),Z5711,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1949,Z7518,Z1949,Z1949⟩,(R u126 Z2816 126)⟩,⟨⟨Z285,Z4583,Z285,Z285⟩,⟨(R u7 Z1137 7),Z6718,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2157,(R (R Z7768 u28 28) u52 52),Z2157,Z2157⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z422 65),(R Z4862 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1581 93),Z6900,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u62 Z2356 62),Z3510⟩,⟨⟨Z685,Z5239,Z685,Z685⟩,⟨Z1758,Z7198,Z1758,Z1758⟩,(R u121 Z2535 121),Z3754⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4091,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z954 91),(R Z5743 u117 117),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1974,(R Z7593 u28 28),Z1974,Z1974⟩,(R (R Z2874 u117 117) u120 120)⟩,⟨⟨(R u7 Z306 7),Z4655,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),Z6768,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u107 Z2220 107),Z3341⟩,⟨⟨(R Z488 u76 76),(R Z4896 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1638,(R Z6957 u52 52),Z1638,Z1638⟩,(R u126 Z2393 126),Z3613⟩,⟨⟨(R u7 Z720 7),Z5272,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1848 100),Z7266,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2602,Z3801⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4427,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1054 93),Z5781,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2012 71),(R Z7691 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z329 71),(R Z4715 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6813,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,Z2261,Z3390⟩,⟨⟨Z561,(R Z4987 u117 117),Z561,Z561⟩,⟨(R u1 Z1672 1),Z7016,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2459,Z3647⟩,⟨⟨Z770,Z5305,Z770,Z770⟩,⟨(R u100 Z1864 100),Z7398,(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z2649,Z3858⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4463,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1105,(R Z5848 u117 117),Z1105,Z1105⟩,⟨Z2071,(R Z7728 u52 52),Z2071,Z2071⟩,Z3116⟩,⟨⟨(R u71 Z361 71),(R Z4827 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 (R u90 Z1421 90) 91),Z6884,(R u91 (R u90 Z1421 90) 91),(R u91 (R u90 Z1421 90) 91)⟩,Z2310,Z3454⟩,⟨⟨Z647,Z5030,Z647,Z647⟩,⟨(R Z1736 u36 36),Z7078,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2497,Z3708⟩,⟨⟨(R Z806 u76 76),Z5626,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1919,Z7467,Z1919,Z1919⟩,(R Z2741 u61 61),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4026 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z889 u26 26),Z5725,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1954,(R Z7566 u52 52),Z1954,Z1954⟩,(R u56 Z2826 56)⟩,⟨⟨Z289,Z4625,Z289,Z289⟩,⟨(R u7 Z1145 7),Z6735,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2162,Z7818,Z2162,Z2162⟩,(R u126 Z3302 126)⟩,⟨⟨Z440,(R Z4876 u76 76),Z440,Z440⟩,⟨(R u93 (R u91 Z1590 91) 93),Z6912,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,(R u62 Z2364 62),Z3519⟩,⟨⟨Z696,(R Z5243 u117 117),Z696,Z696⟩,⟨(R Z1788 u36 36),Z7202,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2548 121),Z3762⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4107 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z973 20),Z5762,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1981 7),(R Z7603 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u56 Z2888 56)⟩,⟨⟨(R u7 Z315 7),Z4667,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u20 Z1187 20),Z6789,(R u20 Z1187 20),(R u20 Z1187 20)⟩,(R u107 Z2228 107),Z3355⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4929,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1642,Z6976,Z1642,Z1642⟩,(R u63 Z2415 63),Z3617⟩,⟨⟨(R u71 Z733 71),Z5286,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1852 100),Z7278,(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R Z2610 u122 122),Z3808⟩⟩,⟨⟨⟨Z88,Z4439,Z88,Z88⟩,⟨Z1077,Z5821,Z1077,Z1077⟩,⟨(R u71 Z2019 71),(R Z7696 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z333 71),(R Z4745 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u90 Z1328 90),Z6817,(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R u107 Z2269 107),Z3424⟩,⟨⟨Z599,Z5005,Z599,Z599⟩,⟨(R u65 Z1695 65),Z7023,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2475 u64 64),Z3663⟩,⟨⟨Z777,Z5601,Z777,Z777⟩,⟨(R u100 Z1868 100),Z7412,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R Z2660 u123 123),Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4528,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R Z5864 u117 117),Z1114,Z1114⟩,⟨(R u57 Z2089 57),(R Z7741 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3120 u122 122) u123 123)⟩,⟨⟨(R u71 Z365 71),(R Z4832 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u93 Z1487 93),Z6888,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2320 u61 61),Z3469⟩,⟨⟨Z655,Z5036,Z655,Z655⟩,⟨Z1743,Z7124,Z1743,Z1743⟩,Z2501,Z3725⟩,⟨⟨(R Z810 u76 76),Z5632,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1923 u117 117),Z7478,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z2772,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3975 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z825 1),(R Z5639 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1931,(R Z7491 u28 28),Z1931,Z1931⟩,(R u62 (R u56 Z2783 56) 62)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4558,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u94 94),Z6289,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z7752 u28 28) u52 52),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u71 Z370 71),(R Z4851 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u62 Z1515 62),Z6893,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2342 u125 125),Z3491⟩,⟨⟨Z675,(R Z5043 u117 117),Z675,Z675⟩,⟨(R u100 Z1751 100),Z7153,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2506,Z3735⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4042 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z908 90),Z5732,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1963,(R Z7586 u52 52),Z1963,Z1963⟩,(R u63 (R u56 Z2834 56) 63)⟩,⟨⟨Z294,(R Z4636 u117 117),Z294,Z294⟩,⟨(R u71 Z1161 71),Z6750,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2185 u122 122),(R Z7844 u52 52),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3321⟩,⟨⟨(R u90 Z472 90),(R Z4884 u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1614,Z6926,Z1614,Z1614⟩,(R u126 Z2380 126),Z3533⟩,⟨⟨Z705,Z5262,Z705,Z705⟩,⟨(R u100 Z1794 100),Z7223,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R Z2582 u52 52),Z3778⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4223,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z5769,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u7 Z1992 7),(R Z7633 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z321 71),Z4688,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u20 Z1199 20),(R Z6796 u28 28),(R u20 Z1199 20),(R u20 Z1199 20)⟩,(R (R u107 Z2239 107) u123 123),Z3376⟩,⟨⟨Z548,Z4935,Z548,Z548⟩,⟨(R Z1654 u94 94),Z6983,(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2431,Z3633⟩,⟨⟨(R u71 Z745 71),Z5293,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1857 100),(R Z7305 u52 52),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R Z2634 u52 52),Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4447,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,Z5830,Z1088,Z1088⟩,⟨(R u56 Z2044 56),Z7713,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3071⟩,⟨⟨(R u7 Z338 7),(R Z4774 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1373 91),(R Z6837 u52 52),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u107 (R u100 Z2276 100) 107),Z3437⟩,⟨⟨Z629,Z5013,Z629,Z629⟩,⟨(R u65 Z1704 65),(R Z7036 u52 52),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2485,Z3677⟩,⟨⟨Z788,Z5609,Z788,Z788⟩,⟨Z1888,Z7437,Z1888,Z1888⟩,Z2694,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4007 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R Z5648 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1939,(R Z7510 u52 52),Z1939,Z1939⟩,(R u62 Z2790 62)⟩,⟨⟨Z269,Z4571,Z269,Z269⟩,⟨Z1129,Z6529,Z1129,Z1129⟩,⟨(R u121 Z2128 121),(R (R Z7761 u28 28) u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u1 Z398 1),(R (R Z4855 u76 76) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,Z6897,Z1553,Z1553⟩,Z2348,Z3505⟩,⟨⟨Z679,(R Z5052 u117 117),Z679,Z679⟩,⟨Z1755,(R Z7168 u52 52),Z1755,Z1755⟩,(R u57 Z2515 57),Z3741⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4071,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,Z5738,Z917,Z917⟩,⟨Z1971,(R Z7590 u28 28),Z1971,Z1971⟩,(R u63 Z2842 63)⟩,⟨⟨Z298,Z4644,Z298,Z298⟩,⟨(R u71 Z1169 71),(R Z6762 u52 52),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u107 Z2216 107),Z3328⟩,⟨⟨Z484,(R (R Z4890 u76 76) u117 117),Z484,Z484⟩,⟨(R (R Z1631 u28 28) u64 64),Z6934,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u126 Z2388 126),Z3609⟩,⟨⟨(R u7 Z714 7),Z5269,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1845 100),Z7247,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2590,Z3784⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4246,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,(R Z5775 u117 117),Z1046,Z1046⟩,⟨(R u7 Z1997 7),(R Z7651 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z326 71),Z4703,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1210,Z6807,Z1210,Z1210⟩,Z2254,Z3385⟩,⟨⟨Z555,Z4984,Z555,Z555⟩,⟨Z1659,(R Z6996 u28 28),Z1659,Z1659⟩,(R u107 Z2440 107),Z3642⟩,⟨⟨(R u71 Z751 71),(R Z5299 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1861 100),(R Z7343 u28 28),(R u100 Z1861 100),(R u100 Z1861 100)⟩,Z2643,Z3832⟩⟩,⟨⟨⟨Z141,(R Z4454 u117 117),Z141,Z141⟩,⟨Z1101,Z5841,Z1101,Z1101⟩,⟨(R u100 Z2061 100),Z7719,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u7 Z342 7),(R Z4779 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R Z6879 u52 52),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,(R u100 Z2285 100),Z3449⟩,⟨⟨(R u93 Z637 93),(R Z5017 u117 117),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1732,Z7042,Z1732,Z1732⟩,Z2490,Z3692⟩,⟨⟨Z800,(R Z5613 u117 117),Z800,Z800⟩,⟨Z1899,(R Z7452 u28 28),Z1899,Z1899⟩,(R (R Z2714 u84 84) u120 120),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4020 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z859 u89 89),Z5712,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1951,(R Z7520 u52 52),Z1951,Z1951⟩,(R u126 Z2818 126)⟩,⟨⟨Z286,Z4622,Z286,Z286⟩,⟨(R u7 Z1139 7),Z6731,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2159,(R Z7780 u52 52),Z2159,Z2159⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4863 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1582 93),Z6905,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u62 Z2358 62),Z3512⟩,⟨⟨Z689,Z5240,Z689,Z689⟩,⟨Z1763,Z7199,Z1763,Z1763⟩,(R u121 Z2541 121),Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4095,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z958 91),Z5745,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1975,(R Z7594 u28 28),Z1975,Z1975⟩,(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨⟨(R u7 Z309 7),(R Z4658 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),Z6779,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u107 Z2222 107),Z3351⟩,⟨⟨Z493,(R (R Z4899 u76 76) u117 117),Z493,Z493⟩,⟨Z1639,(R Z6961 u28 28),Z1639,Z1639⟩,(R u126 Z2394 126),Z3614⟩,⟨⟨(R u7 Z722 7),(R Z5273 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1849 100),Z7267,(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2605,Z3803⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4429,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1060 93),(R Z5784 u117 117),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2013 71),(R Z7692 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z330 71),(R Z4716 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6814,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R (R Z2264 u36 36) u43 43),Z3413⟩,⟨⟨Z564,Z4989,Z564,Z564⟩,⟨(R u65 Z1689 65),Z7017,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2461,Z3649⟩,⟨⟨Z771,(R Z5308 u117 117),Z771,Z771⟩,⟨(R u100 Z1865 100),Z7400,(R u100 Z1865 100),(R u100 Z1865 100)⟩,Z2652,Z3859⟩⟩,⟨⟨⟨Z194,Z4523,Z194,Z194⟩,⟨Z1108,(R Z5853 u117 117),Z1108,Z1108⟩,⟨(R u100 Z2074 100),Z7729,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3117⟩,⟨⟨(R u71 Z362 71),(R Z4828 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 (R u90 Z1424 90) 91),Z6885,(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,(R Z2316 u61 61),Z3455⟩,⟨⟨Z652,Z5031,Z652,Z652⟩,⟨(R u100 Z1739 100),(R Z7080 u52 52),(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2498,Z3710⟩,⟨⟨(R Z807 u76 76),Z5627,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1920 u117 117),Z7469,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R Z2743 u61 61),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4030 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z895 90),Z5726,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1956,(R Z7568 u28 28),Z1956,Z1956⟩,(R u63 (R u56 Z2827 56) 63)⟩,⟨⟨Z290,Z4626,Z290,Z290⟩,⟨(R u7 Z1146 7),Z6737,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,(R Z7821 u52 52),Z2171,Z2171⟩,(R u126 Z3303 126)⟩,⟨⟨Z444,(R Z4877 u76 76),Z444,Z444⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z6915 u52 52),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,(R u62 Z2365 62),Z3524⟩,⟨⟨(R Z701 u94 94),Z5245,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1789 u36 36) u43 43),Z7204,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,(R Z2556 u117 117),Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4115,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z976 20),Z5763,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1984 7),(R Z7621 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z317 7),Z4675,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z6791 u52 52),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,(R u107 Z2230 107),Z3359⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4930,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1649,Z6978,Z1649,Z1649⟩,(R u63 Z2417 63),Z3618⟩,⟨⟨(R u71 Z736 71),Z5287,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1853 100),(R Z7285 u52 52),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R Z2611 u122 122),Z3809⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4442,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1078,Z5823,Z1078,Z1078⟩,⟨(R u71 Z2021 71),(R Z7703 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z334,(R Z4746 u76 76),Z334,Z334⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R Z6829 u28 28),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,(R u107 (R u100 Z2270 100) 107),Z3425⟩,⟨⟨(R Z620 u29 29),Z5006,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1698 65),Z7024,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2477 u64 64),Z3670⟩,⟨⟨Z779,Z5602,Z779,Z779⟩,⟨(R u100 Z1869 100),(R Z7413 u28 28),(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R Z2661 u123 123),Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4535,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1115,Z6041,Z1115,Z1115⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7742 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R (R Z3121 u122 122) u123 123)⟩,⟨⟨(R u71 Z366 71),(R Z4833 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z6889,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,Z2325,Z3470⟩,⟨⟨Z663,Z5037,Z663,Z663⟩,⟨Z1744,(R Z7126 u52 52),Z1744,Z1744⟩,Z2502,Z3727⟩,⟨⟨Z811,Z5633,Z811,Z811⟩,⟨Z1924,(R Z7481 u52 52),Z1924,Z1924⟩,(R u62 (R u56 Z2774 56) 62),Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31050 ok31050)
