import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s30814 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1105944) (lf 90117) (lf 90117)) (node (lf 6912663591) (lf 7231799293808627335180) (lf 6912663591) (lf 6912663591)) (node (lf 7449862223) (lf 7231979457584931782704) (lf 7449862223) (lf 7449862223)) (lf 16644907238)) (node (node (lf 95118293049477) (lf 125351037042712) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124826914795126800) (lf 7305658332095684329492) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14967054535) (lf 8560226106682844512324) (lf 14967054535) (lf 14967054535)) (lf 974903)) (node (node (lf 10182981044251920580612) (lf 126455380754476) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4228341815) (lf 7305793441184017317910) (lf 4228341815) (lf 4228341815)) (lf 14832853205) (lf 3326223)) (node (node (lf 990879889489084556) (lf 15033303136) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5973286983) (lf 7305793446681575456800) (lf 5973286983) (lf 5973286983)) (lf 107598678076773038304280644) (lf 3178833))) (node (node (node (lf 1138823) (lf 12483387450) (lf 1138823) (lf 1138823)) (node (lf 10994466657705893576714) (lf 8560009903114404757516) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 62128917192781) (lf 7969930285327948841008) (lf 62128917192781) (lf 62128917192781)) (lf 7584194661)) (node (node (lf 1302673) (lf 136347495825432) (lf 1302673) (lf 1302673)) (node (lf 1515699) (lf 7674728321559367811092) (lf 1515699) (lf 1515699)) (node (lf 1108007568620961942) (lf 8781650087062056714310) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 141303956185305)) (node (node (lf 12282224791) (lf 125356540198966) (lf 12282224791) (lf 12282224791)) (node (lf 6644359235) (lf 828750302701420570) (lf 6644359235) (lf 6644359235)) (lf 15101321423) (lf 3293467)) (node (node (lf 12819112095) (lf 1117009263874179144) (lf 12819112095) (lf 12819112095)) (node (lf 12175256455500754599946) (lf 7453250308979743342630) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 57731273252903) (lf 3277151))) (node (node (node (lf 4630618117) (lf 123154362925152) (lf 4630618117) (lf 4630618117)) (node (lf 15906218155) (lf 7969885229540465754124) (lf 15906218155) (lf 15906218155)) (node (lf 5704933395) (lf 1044942878038360132) (lf 5704933395) (lf 5704933395)) (lf 7449927727)) (node (node (lf 3288473613) (lf 116558702215196) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669479) (lf 8191048005539336503318) (lf 135802102669479) (lf 135802102669479)) (lf 15101272277) (lf 7449862207)) (node (node (lf 85232590831888008332066826) (lf 136351925076026) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926090784102505085681668) (lf 7305793443383040573466) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 123710025212065) (lf 3244331)) (node (node (lf 123705863938193) (lf 9150611993433217990732) (lf 123705863938193) (lf 123705863938193)) (node (lf 100344827939109294114897932) (lf 7674701309857208188966) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 135805726941351) (lf 3375473))) (node (node (node (lf 1138699) (lf 12214255640) (lf 1138699) (lf 1138699)) (node (lf 7449600047) (lf 828747003763834900) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237843) (lf 7674728344649111994430) (lf 121510599237843) (lf 121510599237843)) (lf 13651122103079349665842)) (node (node (lf 1812111379) (lf 8412670146501176623132) (lf 1812111379) (lf 1812111379)) (node (lf 34638576050203) (lf 7010555464011580047382) (lf 34638576050203) (lf 34638576050203)) (lf 999920078253867162) (lf 3178761)) (node (node (lf 18143888187405) (lf 119860458373196) (lf 18143888187405) (lf 18143888187405)) (node (lf 56629748359235) (lf 7231916398394055458848) (lf 56629748359235) (lf 56629748359235)) (lf 9445746397716005191840) (lf 3227973)) (node (node (lf 12013854883) (lf 5682263784414951669772) (lf 12013854883) (lf 12013854883)) (node (lf 8707854109071898132676) (lf 8191327237512327004198) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 66527500755017) (lf 3375485)))) (node (node (node (node (lf 155659) (lf 119855827861528) (lf 155659) (lf 155659)) (node (lf 127005875364007) (lf 6272586616372495335436) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040730831) (lf 8560145030894435418160) (lf 16040730831) (lf 16040730831)) (lf 16040960171)) (node (node (lf 7526974222789667537028) (lf 1026932871938015256) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879694480) (lf 7010555462912068419604) (lf 11879694480) (lf 11879694480)) (node (lf 14564253847) (lf 8781623064364780814404) (lf 14564253847) (lf 14564253847)) (lf 16712130743)) (node (node (lf 10537312389) (lf 954857684640268332) (lf 10537312389) (lf 10537312389)) (node (lf 105015911309471) (lf 8560172038198548529174) (lf 105015911309471) (lf 105015911309471)) (lf 15101305037) (lf 3277077)) (node (node (lf 2214846491) (lf 136354743648356) (lf 2214846491) (lf 2214846491)) (node (lf 57730333745221) (lf 8560172043696106668064) (lf 57730333745221) (lf 57730333745221)) (lf 128108474425541) (lf 3342673))) (node (node (node (lf 1204363) (lf 589835) (lf 1204363) (lf 1204363)) (node (lf 11611234467) (lf 7305658327697637818380) (lf 11611234467) (lf 11611234467)) (node (lf 101553901283135817486237712) (lf 8560289146082511536176) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 7315693613)) (node (node (lf 1433739) (lf 8264916049926136627228) (lf 1433739) (lf 1433739)) (node (lf 12349489300) (lf 7674737328758622568468) (lf 12349489300) (lf 12349489300)) (node (lf 66526963769429) (lf 8560262142076933308496) (lf 66526963769429) (lf 66526963769429)) (lf 1153058410315186392)) (node (node (lf 48929945346069) (lf 1008906378532159542) (lf 48929945346069) (lf 48929945346069)) (node (lf 15235326147) (lf 7969714100451206758426) (lf 15235326147) (lf 15235326147)) (lf 1008928926708908190) (lf 3211553)) (node (node (lf 14966579355) (lf 126451354222664) (lf 14966579355) (lf 14966579355)) (node (lf 14698520779) (lf 7305703377987562766374) (lf 14698520779) (lf 14698520779)) (lf 128108608643271) (lf 3440993))) (node (node (node (lf 13221601413) (lf 819740897712504856) (lf 13221601413) (lf 13221601413)) (node (lf 15906218125) (lf 5682272796012252938260) (lf 15906218125) (lf 15906218125)) (node (lf 14295916691) (lf 999907981276201030) (lf 14295916691) (lf 14295916691)) (lf 131407076245678)) (node (node (lf 663569) (lf 126454307012636) (lf 663569) (lf 663569)) (node (lf 100617327796375) (lf 7010483406417541988374) (lf 100617327796375) (lf 100617327796375)) (lf 136354476007636) (lf 17249018081)) (node (node (lf 120409073885339) (lf 981886980865081402) (lf 120409073885339) (lf 120409073885339)) (node (lf 125907840311491) (lf 8560226083593100328986) (lf 125907840311491) (lf 125907840311491)) (lf 141302345490641) (lf 3309873)) (node (node (lf 1008894837821505680) (lf 1035951067114553440) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 114912724082829) (lf 7674728331454972461094) (lf 114912724082829) (lf 114912724082829)) (lf 9076870068535266394278) (lf 3506545))) (node (node (node (lf 614411) (lf 589848) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 7969687075554907602964) (lf 16040468655) (lf 16040468655)) (node (lf 121510599237829) (lf 7674737351848366751806) (lf 121510599237829) (lf 121510599237829)) (lf 1859795)) (node (node (lf 12013707411) (lf 8412724189696705167388) (lf 12013707411) (lf 12013707411)) (node (lf 105015911276699) (lf 7969786155846221561878) (lf 105015911276699) (lf 105015911276699)) (lf 1810525) (lf 3326217)) (node (node (lf 51129237020685) (lf 119860995244116) (lf 51129237020685) (lf 51129237020685)) (node (lf 1468229558448218178) (lf 855785095008075808) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 1859683) (lf 3227975)) (node (node (lf 1417379) (lf 6493920523659648335884) (lf 1417379) (lf 1417379)) (node (lf 8707854107422429315212) (lf 936849888971980842) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7584161893) (lf 3473789)))) (node (node (node (node (lf 548883) (lf 126452897726488) (lf 548883) (lf 548883)) (node (lf 1035927981531652230) (lf 7305604284502109274124) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966972615) (lf 8191237171017337569328) (lf 14966972615) (lf 14966972615)) (lf 16040681643)) (node (node (lf 385041) (lf 1026937269984591896) (lf 385041) (lf 385041)) (node (lf 1532083) (lf 855785094202769428) (lf 1532083) (lf 1532083)) (node (lf 14161600663) (lf 7969903275824812474438) (lf 14161600663) (lf 14161600663)) (lf 2039929)) (node (node (lf 954848892909928580) (lf 918828889500385324) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015844126878) (lf 8560181045397803286550) (lf 105015844126878) (lf 105015844126878)) (lf 14832738461) (lf 3227927)) (node (node (lf 2080595991) (lf 954875276826345544) (lf 2080595991) (lf 2080595991)) (node (lf 5973352521) (lf 8560181050895361425440) (lf 5973352521) (lf 5973352521)) (lf 130307766132933) (lf 3178841))) (node (node (node (lf 1597587) (lf 15436177510) (lf 1597587) (lf 1597587)) (node (lf 6862972516324592599178) (lf 7305703363693911605260) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123159329751244) (lf 936853188446388286) (lf 123159329751244) (lf 123159329751244)) (lf 1941677)) (node (node (lf 1695879) (lf 819740901605031964) (lf 1695879) (lf 1695879)) (node (lf 65425170161703) (lf 7674755343157132083220) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426865689) (lf 8781695132953935151192) (lf 66526426865689) (lf 66526426865689)) (lf 1153058409375531192)) (node (node (lf 2214797333) (lf 12482838586) (lf 2214797333) (lf 2214797333)) (node (lf 14161633475) (lf 7305658335394219212826) (lf 14161633475) (lf 14161633475)) (lf 53332689952801) (lf 3211559)) (node (node (lf 8191210140627843104918) (lf 8412670172889455689804) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1679437) (lf 882806693175001126) (lf 1679437) (lf 1679437)) (lf 131407277777063) (lf 3424613))) (node (node (node (lf 1237127) (lf 981870486713761816) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 7231799298206673846292) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 1044946176573243466) (lf 14698569923) (lf 14698569923)) (lf 13577312605488510992464)) (node (node (lf 10805715085) (lf 981870486714122268) (lf 10805715085) (lf 10805715085)) (node (lf 135801968320663) (lf 7969714098252183502870) (lf 135801968320663) (lf 135801968320663)) (lf 12765570287955625001034) (lf 3227907)) (node (node (lf 8043492070650799079562) (lf 14227767368) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377182341) (lf 7231871362397781671968) (lf 125908377182341) (lf 125908377182341)) (lf 123709890961569) (lf 3391803)) (node (node (lf 2886000675) (lf 1117018059967430756) (lf 2886000675) (lf 2886000675)) (node (lf 130305886871693) (lf 7453376409769309945894) (lf 130305886871693) (lf 130305886871693)) (lf 9076870067985174806694) (lf 3408249))) (node (node (node (lf 1663115) (lf 15033171992) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 7010483405318030360596) (lf 12819226791) (lf 12819226791)) (node (lf 990910679573217476) (lf 7674737355146901635140) (lf 990910679573217476) (lf 990910679573217476)) (lf 991349)) (node (node (lf 14161207443) (lf 102266124582956) (lf 14161207443) (lf 14161207443)) (node (lf 104466155454618) (lf 936849887629803542) (lf 104466155454618) (lf 104466155454618)) (lf 6241869853) (lf 3260685)) (node (node (lf 121506840682651) (lf 14227996756) (lf 121506840682651) (lf 121506840682651)) (node (lf 15503843527) (lf 936849888300892192) (lf 15503843527) (lf 15503843527)) (lf 15369789635) (lf 3457353)) (node (node (lf 1876141) (lf 7305577262904345001996) (lf 1876141) (lf 1876141)) (node (lf 5436465223) (lf 855785096081817648) (lf 5436465223) (lf 5436465223)) (lf 8121098345) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 1035913685531148316) (lf 1138821) (lf 1138821)) (node (lf 860209) (lf 7010483400919983849484) (lf 860209) (lf 860209)) (node (lf 53331750412361) (lf 7969885249331675054128) (lf 53331750412361) (lf 53331750412361)) (lf 130857723052202)) (node (node (lf 647215) (lf 125351842578456) (lf 647215) (lf 647215)) (node (lf 12282388643) (lf 7674701299961603538964) (lf 12282388643) (lf 12282388643)) (node (lf 1108007568621060294) (lf 8191291226307494019142) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 1693419988130267224)) (node (node (lf 1252030384833749010) (lf 112162400469046) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 4765294659) (lf 8560262110191096102934) (lf 4765294659) (lf 4765294659)) (lf 6376087631) (lf 3162395)) (node (node (lf 6375596055) (lf 1117004865827602504) (lf 6375596055) (lf 6375596055)) (node (lf 1663051) (lf 8560262115688654241824) (lf 1663051) (lf 1663051)) (lf 1062977070778040516) (lf 3440987))) (node (node (node (lf 106501) (lf 123151745351691) (lf 106501) (lf 106501)) (node (lf 11068532865973856059404) (lf 1044936278015803404) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 123159329751184) (lf 891820490707484740) (lf 123159329751184) (lf 123159329751184)) (lf 1957999)) (node (node (lf 7600842271574581133446) (lf 8264979100320919928860) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015777091751) (lf 8560289130689348747284) (lf 105015777091751) (lf 105015777091751)) (lf 66526426767385) (lf 2105581)) (node (node (lf 1269787) (lf 123157785346106) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 936849887898239002) (lf 46734412161093) (lf 46734412161093)) (lf 12986944728738332016672) (lf 3424553)) (node (node (lf 87046200935750735069642768) (lf 8412724216084984234060) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 51132727140421) (lf 972878685722574886) (lf 51132727140421) (lf 51132727140421)) (lf 131407143526599) (lf 3457383))) (node (node (node (lf 204817) (lf 94562832187416) (lf 204817) (lf 204817)) (node (lf 4228243499) (lf 8191029990041315360788) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400632900) (lf 1071971072872398928) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 974931)) (node (node (lf 14027071633) (lf 8265060165114212745244) (lf 14027071633) (lf 14027071633)) (node (lf 9076653868811560468630) (lf 7674593214670058078230) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 122610245066907) (lf 3482023)) (node (node (lf 1286173) (lf 15435874376) (lf 1286173) (lf 1286173)) (node (lf 1026937276495052932) (lf 8560036935707285307424) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 141302345441441) (lf 3350935)) (node (node (lf 1400995) (lf 792724801734443046) (lf 1400995) (lf 1400995)) (node (lf 121510062301325) (lf 8560181054193896308774) (lf 121510062301325) (lf 121510062301325)) (lf 7047274597) (lf 3506553))) (node (node (node (lf 81000833945388945089052676) (lf 16643981336) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 7969714097152671875092) (lf 1450033) (lf 1450033)) (node (lf 990910679573102740) (lf 7674755369545411149892) (lf 990910679573102740) (lf 990910679573102740)) (lf 991351)) (node (node (lf 1220629) (lf 112161729380396) (lf 1220629) (lf 1220629)) (node (lf 4094124077) (lf 7674701301061115166742) (lf 4094124077) (lf 4094124077)) (lf 6241820749) (lf 3211535)) (node (node (lf 121506840682645) (lf 126458467762266) (lf 121506840682645) (lf 121506840682645)) (node (lf 4899528773) (lf 7305766425083811184672) (lf 4899528773) (lf 4899528773)) (lf 15504007331) (lf 3342667)) (node (node (lf 1368103) (lf 8191020978444014092300) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 972878686393663536) (lf 6375989323) (lf 6375989323)) (lf 136355080093924) (lf 9059893259))))) (node (node (node (node (node (lf 155653) (lf 196619) (lf 155653) (lf 155653)) (node (lf 10847144912193109418018) (lf 7453160222693544607756) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14027448523) (lf 7305766433879904206896) (lf 14027448523) (lf 14027448523)) (lf 16644907236)) (node (node (lf 112710479093893) (lf 7516782616) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318457409680) (lf 7674593213570546450452) (lf 97318457409680) (lf 97318457409680)) (node (lf 16577716441) (lf 8781587035567761784900) (lf 16577716441) (lf 16577716441)) (lf 7986798647)) (node (node (lf 10182981046451145187332) (lf 11543642156) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 4228309039) (lf 7453367393773962166294) (lf 4228309039) (lf 4228309039)) (lf 14832853197) (lf 3178773)) (node (node (lf 990878240020267148) (lf 136354475212896) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7047028807) (lf 7674728328156437577760) (lf 7047028807) (lf 7047028807)) (lf 13134604257418583777378) (lf 3211601))) (node (node (node (lf 1204359) (lf 102263910105146) (lf 1204359) (lf 1204359)) (node (lf 10994520702000933650442) (lf 6494001588452941152268) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 62128917192777) (lf 8560226095687728234544) (lf 62128917192777) (lf 62128917192777)) (lf 7584194637)) (node (node (lf 1433745) (lf 94568469331996) (lf 1433745) (lf 1433745)) (node (lf 12416606357) (lf 7969876226739257507860) (lf 12416606357) (lf 12416606357)) (node (lf 1108007568218308758) (lf 8191291228506517274698) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 141303956185273)) (node (node (lf 819742003734659206) (lf 126456051843126) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13356277955) (lf 7010483408616565243930) (lf 13356277955) (lf 13356277955)) (lf 15101321375) (lf 3326235)) (node (node (lf 14966595743) (lf 1117015860944044104) (lf 14966595743) (lf 14966595743)) (node (lf 120410416455883) (lf 8191120071929467584550) (lf 120410416455883) (lf 120410416455883)) (lf 61029808136231) (lf 3318163))) (node (node (node (lf 4630683653) (lf 125353654616164) (lf 4630683653) (lf 4630683653)) (node (lf 11879686285) (lf 8560181039900245147660) (lf 11879686285) (lf 11879686285)) (node (lf 1745107) (lf 1071964475802632260) (lf 1745107) (lf 1745107)) (lf 13503521126143398363182)) (node (node (lf 5435957261) (lf 119857237147676) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669463) (lf 6125039690877872898070) (lf 135802102669463) (lf 135802102669463)) (lf 16711885013) (lf 210014640652382)) (node (node (lf 85232590957989897410068490) (lf 8265060181606887161914) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926681079912863791333380) (lf 7674728324857902694426) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 123710025179345) (lf 3309867)) (node (node (lf 88521290514576) (lf 1117004865827897420) (lf 88521290514576) (lf 88521290514576)) (node (lf 114912724082885) (lf 8191210143922015158310) (lf 114912724082885) (lf 114912724082885)) (lf 131407143297191) (lf 3441009))) (node (node (node (lf 106507) (lf 100063074762776) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 7010456383720266088468) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530437) (lf 7969876249829001691198) (lf 119311307530437) (lf 119311307530437)) (lf 2023651)) (node (node (lf 1812127763) (lf 954848890426392604) (lf 1812127763) (lf 1812127763)) (node (lf 11584834534455804051498) (lf 7231916392896497319958) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 999920078253801626) (lf 3211529)) (node (node (lf 33537319477261) (lf 123158993305676) (lf 33537319477261) (lf 33537319477261)) (node (lf 56630151028807) (lf 7305703374689027883040) (lf 56630151028807) (lf 56630151028807)) (lf 9445746397716005126304) (lf 3342661)) (node (node (lf 15235080355) (lf 5903624713299868942348) (lf 15235080355) (lf 15235080355)) (node (lf 8117504253868195217548) (lf 8560262118987189125158) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8121032807) (lf 3391869)))) (node (node (node (node (lf 286731) (lf 119856096296984) (lf 286731) (lf 286731)) (node (lf 819750800901554310) (lf 828747003226963980) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893198023) (lf 7305793455477668479024) (lf 13893198023) (lf 13893198023)) (lf 15906463915)) (node (node (lf 7527046280383705464964) (lf 112157702848536) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879678096) (lf 7674638249566820237332) (lf 11879678096) (lf 11879678096)) (node (lf 16577667223) (lf 8560289157077627813956) (lf 16577667223) (lf 16577667223)) (lf 2023655)) (node (node (lf 117108525670533) (lf 981879282807144492) (lf 117108525670533) (lf 117108525670533)) (node (lf 860289795624386718) (lf 7674737329858134196246) (lf 860289795624386718) (lf 860289795624386718)) (lf 15101304989) (lf 3326229)) (node (node (lf 2214846487) (lf 15435956326) (lf 2214846487) (lf 2214846487)) (node (lf 5973286981) (lf 7674737335355692335136) (lf 5973286981) (lf 5973286981)) (lf 15638241507) (lf 3391829))) (node (node (node (lf 1335435) (lf 1138760) (lf 1335435) (lf 1335435)) (node (lf 12550774955) (lf 8560036924712169029644) (lf 12550774955) (lf 12550774955)) (node (lf 101553901350691461298454544) (lf 8781695110963702595632) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 7315497005)) (node (node (lf 1695883) (lf 100066027552796) (lf 1695883) (lf 1695883)) (node (lf 1499191) (lf 7969885233938512265236) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 8560289163674697580624) (lf 53332287332377) (lf 53332287332377)) (lf 1153058410315186360)) (node (node (lf 2214797335) (lf 8265123229802647207990) (lf 2214797335) (lf 2214797335)) (node (lf 13624729795) (lf 6272640667264605274138) (lf 13624729795) (lf 13624729795)) (lf 1843297) (lf 3244321)) (node (node (lf 12819095703) (lf 1117019159478976584) (lf 12819095703) (lf 12819095703)) (node (lf 14698537163) (lf 7969786164642314584102) (lf 14698537163) (lf 14698537163)) (lf 128108608643239) (lf 3490145))) (node (node (node (lf 1220741) (lf 10469212184) (lf 1220741) (lf 1220741)) (node (lf 1062946280693907596) (lf 5903633724897170210836) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1794259) (lf 1044943977549987910) (lf 1794259) (lf 1794259)) (lf 62129856913489)) (node (node (lf 3288604689) (lf 10469900316) (lf 3288604689) (lf 3288604689)) (node (lf 105015642742935) (lf 7231844335302459260950) (lf 105015642742935) (lf 105015642742935)) (lf 1794139) (lf 17249009888)) (node (node (lf 120409073901723) (lf 1008908578629353530) (lf 120409073901723) (lf 120409073901723)) (node (lf 125908377182403) (lf 8560262112390119358490) (lf 125908377182403) (lf 125908377182403)) (lf 123710025113761) (lf 3424567)) (node (node (lf 123156108132496) (lf 1117015860944175200) (lf 123156108132496) (lf 123156108132496)) (node (lf 121509793849541) (lf 7969876236634862157862) (lf 121509793849541) (lf 121509793849541)) (lf 8781695141208057757862) (lf 3359091))) (node (node (node (lf 1155211) (lf 13690830872) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 6272613642368306118676) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237781) (lf 7969930293024530235454) (lf 121510599237781) (lf 121510599237781)) (lf 1859763)) (node (node (lf 14161191059) (lf 100067101294636) (lf 14161191059) (lf 14161191059)) (node (lf 105015911211163) (lf 8560081966206000955414) (lf 105015911211163) (lf 105015911211163)) (lf 6510321755) (lf 3178765)) (node (node (lf 85837127663781805736230924) (lf 123159530176596) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1468229558850879559) (lf 882806692772347936) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 6913040483) (lf 3260743)) (node (node (lf 15369347235) (lf 828743704692031500) (lf 15369347235) (lf 15369347235)) (node (lf 8707854109071898083468) (lf 1044936280029069354) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 66527500738633) (lf 3506557)))) (node (node (node (node (lf 548899) (lf 9060614168) (lf 548899) (lf 548899)) (node (lf 8486322024707295297670) (lf 7969687071156861091852) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714439) (lf 8560172052492199690288) (lf 16040714439) (lf 16040714439)) (lf 15235375275)) (node (node (lf 647185) (lf 116555749425176) (lf 647185) (lf 647185)) (node (lf 1466531) (lf 891813891221798932) (lf 1466531) (lf 1466531)) (node (lf 16577716423) (lf 8191264204709729747014) (lf 16577716423) (lf 16577716423)) (lf 13872496543863466164312)) (node (node (lf 1237015) (lf 1026915280557473836) (lf 1237015) (lf 1237015)) (node (lf 105015575691422) (lf 7674755344256643710998) (lf 105015575691422) (lf 105015575691422)) (lf 1826911) (lf 3277079)) (node (node (lf 4228112411) (lf 981896874993221704) (lf 4228112411) (lf 4228112411)) (node (lf 7047094345) (lf 8560199065293870940192) (lf 7047094345) (lf 7047094345)) (lf 15906709733) (lf 3227993))) (node (node (node (lf 1597603) (lf 112159246352456) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 8560081960708442816524) (lf 1417261) (lf 1417261)) (node (lf 1008921229322190992) (lf 972881985465417790) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 15906676941)) (node (node (lf 1433759) (lf 102265050841116) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578662) (lf 7969930269934786052116) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 66526963769417) (lf 892989)) (node (node (lf 48930482233365) (lf 112162668904506) (lf 48930482233365) (lf 48930482233365)) (node (lf 15235375299) (lf 7453232287984164061210) (lf 15235375299) (lf 15235375299)) (lf 53332287299617) (lf 3227943)) (node (node (lf 1318945) (lf 8486457149184428113996) (lf 1318945) (lf 1318945)) (node (lf 44535388921925) (lf 891813892429758502) (lf 44535388921925) (lf 44535388921925)) (lf 135805324288199) (lf 3457381))) (node (node (node (lf 1368199) (lf 1035913683047514136) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 7305586274501646270484) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 972891881070067792) (lf 14698569875) (lf 14698569875)) (lf 13577312605488510992432)) (node (node (lf 11879456909) (lf 1008892084880998428) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 8560009908611962896406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 12765570287955625000986) (lf 3252619)) (node (node (lf 8043618172539944263818) (lf 14630469704) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1026937276964839618) (lf 7305658338692754096160) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 123709890896033) (lf 3522875)) (node (node (lf 3422871587) (lf 1117019159479058534) (lf 3422871587) (lf 3422871587)) (node (lf 121510062301381) (lf 7674737338654227218470) (lf 121510062301381) (lf 121510062301381)) (lf 1908841) (lf 3424633))) (node (node (node (lf 1155085) (lf 15301640216) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 7231844334202947633172) (lf 16040452263) (lf 16040452263)) (node (lf 990910679573217428) (lf 7969885260326791331908) (lf 990910679573217428) (lf 990910679573217428)) (lf 958565)) (node (node (lf 12013756563) (lf 8412553061706957799468) (lf 12013756563) (lf 12013756563)) (node (lf 104466155389082) (lf 972878684648833046) (lf 104466155389082) (lf 104466155389082)) (lf 6510321749) (lf 3293453)) (node (node (lf 86322065875085) (lf 136353669906516) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035941177349128326) (lf 972878685319921696) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 15369789603) (lf 3162443)) (node (node (lf 15369347205) (lf 7453151215494289850380) (lf 15369347205) (lf 15369347205)) (node (lf 6376005711) (lf 882806693846089776) (lf 6376005711) (lf 6376005711)) (lf 7584161865) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 837764098019508268) (lf 1204357) (lf 1204357)) (node (lf 162734700625958) (lf 7231844329804901122060) (lf 162734700625958) (lf 162734700625958)) (node (lf 62127843434569) (lf 8191246178216592326704) (lf 62127843434569) (lf 62127843434569)) (lf 129757540335786)) (node (node (lf 9961593105864873607178) (lf 1117018059967332376) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 12282388627) (lf 8560145015501272629268) (lf 12282388627) (lf 12282388627)) (node (lf 999917878626533526) (lf 8560226107782356140102) (lf 999917878626533526) (lf 999917878626533526)) (lf 136905775456473)) (node (node (lf 1252030385236410391) (lf 116560447045686) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 5033730115) (lf 8560289131788860375062) (lf 5033730115) (lf 5033730115)) (lf 12913153249393756454942) (lf 3195163)) (node (node (lf 6375858207) (lf 1008922871206674504) (lf 6375858207) (lf 6375858207)) (node (lf 99739700883462732043010058) (lf 8560289137286418513952) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1892455) (lf 3162463))) (node (node (node (lf 172037) (lf 125353386082376) (lf 172037) (lf 172037)) (node (lf 11879686315) (lf 8560145011103226118156) (lf 11879686315) (lf 11879686315)) (node (lf 123159329734800) (lf 936856486981271620) (lf 123159329734800) (lf 123159329734800)) (lf 7584211047)) (node (node (lf 1187857) (lf 837755300114546716) (lf 1187857) (lf 1187857)) (node (lf 105015777091735) (lf 5903651740395191353366) (lf 105015777091735) (lf 105015777091735)) (lf 12691792317210304249880) (lf 2105565)) (node (node (lf 50031738724379) (lf 125356808634426) (lf 50031738724379) (lf 50031738724379)) (node (lf 55530505183301) (lf 999900282681540634) (lf 55530505183301) (lf 55530505183301)) (lf 12986944727638820388896) (lf 3457321)) (node (node (lf 10625756950164884652048) (lf 9150593979034708475980) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535388872717) (lf 999900283486847014) (lf 44535388872717) (lf 44535388872717)) (lf 131407143526567) (lf 3244399))) (node (node (node (lf 598033) (lf 954857684640038936) (lf 598033) (lf 598033)) (node (lf 7449468971) (lf 8559964871516177481748) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400632852) (lf 999917876880851032) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 811091)) (node (node (lf 14027202705) (lf 8412634117704157593628) (lf 14027202705) (lf 14027202705)) (node (lf 16711622839) (lf 7969741119849947774998) (lf 16711622839) (lf 16711622839)) (lf 122610245001371) (lf 3514795)) (node (node (lf 18143888236565) (lf 917576) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670172895966150788) (lf 7305676353091263610912) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 141302345375905) (lf 3547567)) (node (node (lf 1466531) (lf 101166210785318) (lf 1466531) (lf 1466531)) (node (lf 130306155323533) (lf 8560199068592405823526) (lf 130306155323533) (lf 130306155323533)) (lf 66528037642343) (lf 3539321))) (node (node (node (lf 81000834017446539126980612) (lf 112155286896664) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719405) (lf 8560009907512451268628) (lf 3288719405) (lf 3288719405)) (node (lf 14967054547) (lf 8560199085085080240196) (lf 14967054547) (lf 14967054547)) (lf 8121147495)) (node (node (lf 46731190542357) (lf 116559775957036) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124061) (lf 7969849206241004863510) (lf 4094124061) (lf 4094124061)) (lf 6241820701) (lf 3244303)) (node (node (lf 121506840682637) (lf 14630649946) (lf 121506840682637) (lf 121506840682637)) (node (lf 48933703852103) (lf 7674701306558673305632) (lf 48933703852103) (lf 48933703852103)) (lf 1859779) (lf 3391821)) (node (node (lf 3691307043) (lf 8559955859918876213260) (lf 3691307043) (lf 3691307043)) (node (lf 7449731147) (lf 999900284157935664) (lf 7449731147) (lf 7449731147)) (lf 136355080093924) (lf 85770966892568))))) (node (node (node (node (node (lf 286725) (lf 9060286488) (lf 286725) (lf 286725)) (node (lf 127005338427555) (lf 7674521151578461880332) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027448519) (lf 7674701315354766327856) (lf 14027448519) (lf 14027448519)) (lf 16040960227)) (node (node (lf 112711552966797) (lf 954875276826345496) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879694508) (lf 7969741118750436147220) (lf 11879694508) (lf 11879694508)) (node (lf 14967054487) (lf 8191327254005001420868) (lf 14967054487) (lf 14967054487)) (lf 16712130791)) (node (node (lf 10537312403) (lf 136350985551916) (lf 10537312403) (lf 10537312403)) (node (lf 11732412989545260630046) (lf 7674728322658879438870) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 14832853149) (lf 3195157)) (node (node (lf 990879889489035404) (lf 126459138850916) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 48933703852101) (lf 7969876233336327274528) (lf 48933703852101) (lf 48933703852101)) (lf 13134604255219359170628) (lf 3244369))) (node (node (node (lf 1335431) (lf 918836587893719098) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 828753600296828940) (lf 11745468587) (lf 11745468587)) (node (lf 53331750363153) (lf 8191327243009885143088) (lf 53331750363153) (lf 53331750363153)) (lf 7584194605)) (node (node (lf 1695889) (lf 7527046286976412385308) (lf 1695889) (lf 1695889)) (node (lf 1466517) (lf 8191237155624174780436) (lf 1466517) (lf 1466517)) (node (lf 1777753) (lf 8560226109981379395658) (lf 1777753) (lf 1777753)) (lf 141303956054201)) (node (node (lf 18143619768341) (lf 12214730806) (lf 18143619768341) (lf 18143619768341)) (node (lf 13624713411) (lf 7231844337501482516506) (lf 13624713411) (lf 13624713411)) (lf 14967070927) (lf 3490077)) (node (node (lf 10671579287) (lf 125351842578504) (lf 10671579287) (lf 10671579287)) (node (lf 120410282221763) (lf 828759099599880230) (lf 120410282221763) (lf 120410282221763)) (lf 108203214782563847118798886) (lf 3342687))) (node (node (node (lf 10000375941) (lf 1117018061242564708) (lf 10000375941) (lf 10000375941)) (node (lf 15906250925) (lf 8560226075896518934540) (lf 15906250925) (lf 15906250925)) (node (lf 14698586323) (lf 936857586492899398) (lf 14698586323) (lf 14698586323)) (lf 16040911055)) (node (node (lf 270353) (lf 123155772080156) (lf 270353) (lf 270353)) (node (lf 105015642841255) (lf 6493974572352735019030) (lf 105015642841255) (lf 105015642841255)) (lf 16711950553) (lf 210014640652350)) (node (node (lf 102814874558611) (lf 954865383100809274) (lf 102814874558611) (lf 102814874558611)) (node (lf 97926681115941660810297348) (lf 8560172040397571784730) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 141302345490649) (lf 3391789)) (node (node (lf 1008894837821505680) (lf 8412697198885266473044) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 121510062301387) (lf 8560145025396877279270) (lf 121510062301387) (lf 121510062301387)) (lf 135805189808295) (lf 3457393))) (node (node (node (lf 221195) (lf 12482723864) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 7231817312605183361044) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530389) (lf 8191237178713918963774) (lf 119311307530389) (lf 119311307530389)) (lf 2023635)) (node (node (lf 10134659219) (lf 9150539909450900865052) (lf 10134659219) (lf 10134659219)) (node (lf 11584834534455804051482) (lf 7305703369191469744150) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 990912328639266970) (lf 3227913)) (node (node (lf 51129505521677) (lf 126457528238156) (lf 51129505521677) (lf 51129505521677)) (node (lf 1468216364308684866) (lf 7969786161343779700768) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 9445746397715736690848) (lf 3162439)) (node (node (lf 12013887651) (lf 6124985642184786214924) (lf 12013887651) (lf 12013887651)) (node (lf 8707800064226900869260) (lf 828759099868315690) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7047274569) (lf 3416479)))) (node (node (node (node (lf 548875) (lf 123154362794008) (lf 548875) (lf 548875)) (node (lf 1035923583015338118) (lf 7010456379322219577356) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972619) (lf 7674728336952530599984) (lf 14966972619) (lf 14966972619)) (lf 16040878283)) (node (node (lf 7527046286980976582794) (lf 981901273039798296) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3959873587) (lf 7969786154746709934100) (lf 3959873587) (lf 3959873587)) (node (lf 14967005383) (lf 8781695121958818873412) (lf 14967005383) (lf 14967005383)) (lf 16577781943)) (node (node (lf 14295474325) (lf 7822338316140471222316) (lf 14295474325) (lf 14295474325)) (node (lf 105015844192430) (lf 7969885235038023893014) (lf 105015844192430) (lf 105015844192430)) (lf 14832804045) (lf 3162391)) (node (node (lf 4228128799) (lf 136354877866086) (lf 4228128799) (lf 4228128799)) (node (lf 7047028805) (lf 7969885240535582031904) (lf 7047028805) (lf 7047028805)) (lf 15906676963) (lf 3424597))) (node (node (node (lf 1597579) (lf 13690830859) (lf 1597579) (lf 1597579)) (node (lf 12550791339) (lf 7010555458514021908492) (lf 12550791339) (lf 12550791339)) (node (lf 123709085573325) (lf 882809992917844030) (lf 123709085573325) (lf 123709085573325)) (lf 1941733)) (node (node (lf 1302663) (lf 8043600157037493141532) (lf 1302663) (lf 1302663)) (node (lf 34638307680295) (lf 8191246162823429537812) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426865737) (lf 8781695128555888640080) (lf 66526426865737) (lf 66526426865737)) (lf 1153058410315055288)) (node (node (lf 48930482233367) (lf 981884781841825846) (lf 48930482233367) (lf 48930482233367)) (node (lf 14161600707) (lf 828753601236353050) (lf 14161600707) (lf 14161600707)) (lf 53332690018385) (lf 3277089)) (node (node (lf 14966579351) (lf 136347495825480) (lf 14966579351) (lf 14966579351)) (node (lf 14698504387) (lf 8560081975002093977638) (lf 14698504387) (lf 14698504387)) (lf 135805726957799) (lf 3514795))) (node (node (node (lf 13221666949) (lf 85766739034136) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 6493929535256949604372) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 1071965575314260038) (lf 1728707) (lf 1728707)) (lf 62129856716849)) (node (node (lf 5436088337) (lf 136349911810076) (lf 5436088337) (lf 5436088337)) (node (lf 135802505322663) (lf 7305631311597431685142) (lf 135802505322663) (lf 135802505322663)) (lf 52232909905995) (lf 3162371)) (node (node (lf 120409073868947) (lf 1026922977138868282) (lf 120409073868947) (lf 120409073868947)) (node (lf 125908377247941) (lf 6494001599448057430048) (lf 125908377247941) (lf 125908377247941)) (lf 141302345490593) (lf 3522871)) (node (node (lf 123156108116112) (lf 1035953266137808996) (lf 123156108116112) (lf 123156108116112)) (node (lf 112713566560397) (lf 8191237165519779430438) (lf 112713566560397) (lf 112713566560397)) (lf 9076843046387410583718) (lf 3252619))) (node (node (node (lf 1269899) (lf 14227767320) (lf 1269899) (lf 1269899)) (node (lf 12819226795) (lf 6493974571253223391252) (lf 12819226795) (lf 12819226795)) (node (lf 119311307415701) (lf 8560226103384309628990) (lf 119311307415701) (lf 119311307415701)) (lf 1728691)) (node (node (lf 10403111059) (lf 819749695013699628) (lf 10403111059) (lf 10403111059)) (node (lf 102816351084699) (lf 855785094336987158) (lf 102816351084699) (lf 102816351084699)) (lf 6241869909) (lf 3195149)) (node (node (lf 88521223397525) (lf 125358553464916) (lf 88521223397525) (lf 88521223397525)) (node (lf 1468229558850871362) (lf 891813892027105312) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 15504023779) (lf 3293511)) (node (node (lf 1876131) (lf 7010429357724455305228) (lf 1876131) (lf 1876131)) (node (lf 1695823) (lf 8560226092389193351210) (lf 1695823) (lf 1695823)) (lf 8121032805) (lf 3539325)))) (node (node (node (node (lf 9518817198302440800260) (lf 136348502523928) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 401447) (lf 6272613637970259607564) (lf 401447) (lf 401447)) (node (lf 16040845519) (lf 7453376415266868084784) (lf 16040845519) (lf 16040845519)) (lf 130857723248842)) (node (node (lf 385055) (lf 123152819290136) (lf 385055) (lf 385055)) (node (lf 1466515) (lf 936849887495585812) (lf 1466515) (lf 1466515)) (node (lf 14966907031) (lf 8781560015069509140550) (lf 14966907031) (lf 14966907031)) (lf 1693419988264583272)) (node (node (lf 10256632915856673923090) (lf 102266795671606) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 860289795624386718) (lf 7969930271034297679894) (lf 860289795624386718) (lf 860289795624386718)) (lf 6510338139) (lf 3293463)) (node (node (lf 6375596059) (lf 1008918473160097864) (lf 6375596059) (lf 6375596059)) (node (lf 7047159881) (lf 7969930276531855818784) (lf 7047159881) (lf 7047159881)) (lf 15638241477) (lf 3277145))) (node (node (node (lf 7158066364012550996100) (lf 112159514787912) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 891813890684928012) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912791199888) (lf 999903583229689918) (lf 114912791199888) (lf 114912791199888)) (lf 15906676909)) (node (node (lf 1695903) (lf 7527109337371195686940) (lf 1695903) (lf 1695903)) (node (lf 101717107957927) (lf 8560226080294565445652) (lf 101717107957927) (lf 101717107957927)) (lf 53332287234073) (lf 761917)) (node (node (lf 5972893717) (lf 116560715481146) (lf 5972893717) (lf 5972893717)) (node (lf 1613893) (lf 8191102050933888303130) (lf 1613893) (lf 1613893)) (lf 12986944728738600517712) (lf 3260711)) (node (node (lf 53328528777241) (lf 954875278705459276) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535388921869) (lf 909828290939273254) (lf 44535388921869) (lf 44535388921869)) (lf 135805324288167) (lf 3506533))) (node (node (node (lf 1630343) (lf 1116978477548142616) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 7674521155976508391444) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 999913478834339920) (lf 1744981) (lf 1744981)) (lf 13577312604388730732592)) (node (node (lf 14026940557) (lf 1116978477548503068) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925142) (lf 828753600967917590) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 122610379350219) (lf 3318163)) (node (node (lf 8043618171440365453450) (lf 15033172040) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 954875284410613892) (lf 7674593220167616217120) (lf 954875284410613892) (lf 954875284410613892)) (lf 141302345441489) (lf 3162431)) (node (node (lf 6644097059) (lf 666609718516678668) (lf 6644097059) (lf 6644097059)) (node (lf 130306155323589) (lf 7969885243834116915238) (lf 130306155323589) (lf 130306155323589)) (lf 62129454243941) (lf 3449251))) (node (node (node (lf 42334217805837) (lf 15435874328) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583343) (lf 7305631310497920057364) (lf 16040583343) (lf 16040583343)) (node (lf 972894631594852500) (lf 8191246189211708604484) (lf 972894631594852500) (lf 972894631594852500)) (lf 958549)) (node (node (lf 14161240211) (lf 837764096207568940) (lf 14161240211) (lf 14161240211)) (node (lf 102816283967642) (lf 999900282413105174) (lf 102816283967642) (lf 102816283967642)) (lf 6510321741) (lf 3326221)) (node (node (lf 121506572230805) (lf 123159932829786) (lf 121506572230805) (lf 121506572230805)) (node (lf 44535120453701) (lf 999900283084193824) (lf 44535120453701) (lf 44535120453701)) (lf 1892579) (lf 3195211)) (node (node (lf 1876101) (lf 7674512144379207122956) (lf 1876101) (lf 1876101)) (node (lf 7449747535) (lf 891813893100847152) (lf 7449747535) (lf 7449747535)) (lf 8121032777) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 100064886849590) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 7305631306099873546252) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 8560181059691454447664) (lf 53331750395977) (lf 53331750395977)) (lf 130857051963562)) (node (node (lf 1187979) (lf 126451354222616) (lf 1187979) (lf 1187979)) (node (lf 12550824099) (lf 7305793440084505690132) (lf 12550824099) (lf 12550824099)) (node (lf 1108007568621060246) (lf 8191327255104513048646) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 136905775456441)) (node (node (lf 1252030385236402194) (lf 119858981978166) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 5033746499) (lf 6125039693076896153626) (lf 5033746499) (lf 5033746499)) (lf 15101321435) (lf 3244315)) (node (node (lf 10805829787) (lf 1035944469373550664) (lf 10805829787) (lf 10805829787)) (node (lf 12175202411205714526218) (lf 828755801064947750) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 61029942616135) (lf 3211615))) (node (node (node (lf 565253) (lf 126452897726536) (lf 565253) (lf 565253)) (node (lf 97318390292621) (lf 7305793435686459179020) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 972885284000301124) (lf 1728595) (lf 1728595)) (lf 62129856897071)) (node (node (lf 139277) (lf 10469572636) (lf 139277) (lf 139277)) (node (lf 135802505339063) (lf 828747003898052630) (lf 135802505339063) (lf 135802505339063)) (lf 12691900403601361141784) (lf 1941725)) (node (node (lf 50031738740763) (lf 126456320278586) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042054213) (lf 1044936278955327514) (lf 55531042054213) (lf 55531042054213)) (lf 123710025212121) (lf 3162411)) (node (node (lf 10625756950164884619280) (lf 8486529206778466173004) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 100344827939109294114947140) (lf 1044936279760633894) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 127008828350631) (lf 3285391))) (node (node (node (lf 598041) (lf 1026915279751708696) (lf 598041) (lf 598041)) (node (lf 4228243495) (lf 6125012668180596998164) (lf 4228243495) (lf 4228243495)) (node (lf 102762974708232082422267924) (lf 1044953873154637912) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 811059)) (node (node (lf 1204243) (lf 918820093407363100) (lf 1204243) (lf 1204243)) (node (lf 16644513974) (lf 8560036930209727168534) (lf 16644513974) (lf 16644513974)) (lf 120410684874907) (lf 3547567)) (node (node (lf 18143888236557) (lf 16643981384) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026937276964839556) (lf 828759099197227040) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 9445746397716005191888) (lf 3178821)) (node (node (lf 1859747) (lf 1071947978631921702) (lf 1859747) (lf 1859747)) (node (lf 121509793800333) (lf 7969930279830390702118) (lf 121509793800333) (lf 121509793800333)) (lf 62129454243913) (lf 3187075))) (node (node (node (lf 112710479126669) (lf 116553870278680) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703087) (lf 6494001592850987663380) (lf 7583703087) (lf 7583703087)) (node (lf 14564352199) (lf 7969930296323065118788) (lf 14564352199) (lf 14564352199)) (lf 8121147447)) (node (node (lf 10182728842672787832836) (lf 123156845821996) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4094009373) (lf 8191210135125922136086) (lf 4094009373) (lf 4094009373)) (lf 6241755165) (lf 3260687)) (node (node (lf 720662262378037388) (lf 125359358771296) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 57729796874311) (lf 7969849211738563002400) (lf 57729796874311) (lf 57729796874311)) (lf 1859747) (lf 3457357)) (node (node (lf 3691372583) (lf 8781316788803793485836) (lf 3691372583) (lf 3691372583)) (node (lf 6375989319) (lf 1044936280431722544) (lf 6375989319) (lf 6375989319)) (lf 15638249700) (lf 100064618266648))))) (node (node (node (node (node (lf 548869) (lf 116557292929048) (lf 548869) (lf 548869)) (node (lf 127005875298467) (lf 6125012663782550487052) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966989007) (lf 7969849220534656024624) (lf 14966989007) (lf 14966989007)) (lf 16040960203)) (node (node (lf 6346382602072256233604) (lf 1008918473160097816) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318457409680) (lf 8560036929110215540756) (lf 97318457409680) (lf 97318457409680)) (node (lf 16577667271) (lf 8560262135479863541828) (lf 16577667271) (lf 16577667271)) (lf 2040055)) (node (node (lf 14295408787) (lf 918828887084433452) (lf 14295408787) (lf 14295408787)) (node (lf 105015911309487) (lf 8191237156723686408214) (lf 105015911309487) (lf 105015911309487)) (lf 15101305045) (lf 3227925)) (node (node (lf 1302559) (lf 15301738596) (lf 1302559) (lf 1302559)) (node (lf 5436416069) (lf 8191237162221244547104) (lf 5436416069) (lf 5436416069)) (lf 13134604257418583777348) (lf 3260753))) (node (node (node (lf 1597575) (lf 1105992) (lf 1597575) (lf 1597575)) (node (lf 102815948431523) (lf 7010510422517748121612) (lf 102815948431523) (lf 102815948431523)) (node (lf 101553310987325458780586000) (lf 8560262124484747264048) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7315693645)) (node (node (lf 1302667) (lf 7822194192156302082076) (lf 1302667) (lf 1302667)) (node (lf 1515669) (lf 8560172037099036901396) (lf 1515669) (lf 1515669)) (node (lf 53332287332425) (lf 8191327260602071187536) (lf 53332287332425) (lf 53332287332425)) (lf 136904835801273)) (node (node (lf 1677910037) (lf 136351656640566) (lf 1677910037) (lf 1677910037)) (node (lf 14161584323) (lf 7305631313796454940698) (lf 14161584323) (lf 14161584323)) (lf 14967070879) (lf 3178785)) (node (node (lf 12819095707) (lf 1117018059967332424) (lf 12819095707) (lf 12819095707)) (node (lf 13758980291) (lf 7010555472807673069606) (lf 13758980291) (lf 13758980291)) (lf 131407277777123) (lf 3408225))) (node (node (node (lf 1155205) (lf 136348770959472) (lf 1155205) (lf 1155205)) (node (lf 130304007577741) (lf 8560262104693537964044) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916739) (lf 972886383511928902) (lf 14295916739) (lf 14295916739)) (lf 16040911023)) (node (node (lf 401425) (lf 125354795368476) (lf 401425) (lf 401425)) (node (lf 105015642841239) (lf 828750302432985110) (lf 105015642841239) (lf 105015642841239)) (lf 136904298930389) (lf 210014640521278)) (node (node (lf 120407060603027) (lf 8265123232001670463546) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111747289283) (lf 7969885237237047148570) (lf 117111747289283) (lf 117111747289283)) (lf 123710025179297) (lf 3457325)) (node (node (lf 123156108132508) (lf 9150611997831264501844) (lf 123156108132508) (lf 123156108132508)) (node (lf 130306155323595) (lf 7305793449980110340134) (lf 130306155323595) (lf 130306155323595)) (lf 9076870068535266394310) (lf 3482023))) (node (node (node (lf 352267) (lf 1035930175722176536) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 7305604288900155785236) (lf 12819243183) (lf 12819243183)) (node (lf 117112149942421) (lf 8560172060188781084734) (lf 117112149942421) (lf 117112149942421)) (lf 2023603)) (node (node (lf 10403094675) (lf 8412697168098940895260) (lf 10403094675) (lf 10403094675)) (node (lf 105015911276715) (lf 7674638250666331865110) (lf 105015911276715) (lf 105015911276715)) (lf 999919527894007962) (lf 3260681)) (node (node (lf 33537050976269) (lf 13691125836) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027736546106405347394) (lf 8560081971703559094304) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 9445746396616225063072) (lf 3211591)) (node (node (lf 15235113123) (lf 6272559594774731063308) (lf 15235113123) (lf 15235113123)) (node (lf 8707854109071898132620) (lf 7305703380186586021930) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 66528037642341) (lf 3441021)))) (node (node (node (node (lf 286739) (lf 125353386082328) (lf 286739) (lf 286739)) (node (lf 1035927981061849222) (lf 7231817308207136849932) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714443) (lf 7969876242132420296752) (lf 16040714443) (lf 16040714443)) (lf 16040878251)) (node (node (lf 253969) (lf 1008922871206674456) (lf 253969) (lf 253969)) (node (lf 1499315) (lf 8560081965106489327636) (lf 1499315) (lf 1499315)) (node (lf 14967005335) (lf 7674755370644922777670) (lf 14967005335) (lf 14967005335)) (lf 2023607)) (node (node (lf 14295408773) (lf 8412634126500250615852) (lf 14295408773) (lf 14295408773)) (node (lf 105015844192414) (lf 8191246163922941165590) (lf 105015844192414) (lf 105015844192414)) (lf 14832803997) (lf 3211543)) (node (node (lf 6375612447) (lf 16643981424) (lf 6375612447) (lf 6375612447)) (node (lf 57730333810761) (lf 8191246169420499304480) (lf 57730333810761) (lf 57730333810761)) (lf 15369789637) (lf 3490133))) (node (node (node (lf 1335443) (lf 14630871130) (lf 1335443) (lf 1335443)) (node (lf 12550758563) (lf 7231916387398939181068) (lf 12550758563) (lf 12550758563)) (node (lf 123709085556881) (lf 891817192172601406) (lf 123709085556881) (lf 123709085556881)) (lf 1941709)) (node (node (lf 1433735) (lf 8264961085922410414108) (lf 1433735) (lf 1433735)) (node (lf 34638307581975) (lf 8560181044298291658772) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972287513) (lf 8560289168072744091736) (lf 48933972287513) (lf 48933972287513)) (lf 1121531562716496056)) (node (node (lf 5972893719) (lf 1008906379606097974) (lf 5972893719) (lf 5972893719)) (node (lf 15235342531) (lf 7010510430214329516058) (lf 15235342531) (lf 15235342531)) (lf 53332690018337) (lf 3326241)) (node (node (lf 14966841503) (lf 8265096220299510841420) (lf 14966841503) (lf 14966841503)) (node (lf 8043708269824413548682) (lf 855785095410728998) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 131407277777095) (lf 3391845))) (node (node (node (lf 1613957) (lf 954848888546885656) (lf 1613957) (lf 1613957)) (node (lf 3288719403) (lf 828744804740546580) (lf 3288719403) (lf 3288719403)) (node (lf 1728659) (lf 936859785516154954) (lf 1728659) (lf 1728659)) (lf 62129454063665)) (node (node (lf 5436219409) (lf 954848888547246108) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322647) (lf 7674566193072293806102) (lf 135802505322647) (lf 135802505322647)) (lf 52232909840411) (lf 3195139)) (node (node (lf 6862900449933387776138) (lf 13690830920) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 117111747289221) (lf 828753601639006240) (lf 117111747289221) (lf 117111747289221)) (lf 123709890961617) (lf 3359035)) (node (node (lf 1335331) (lf 9150621013826612281444) (lf 1335331) (lf 1335331)) (node (lf 121509793849485) (lf 8560172046994641551398) (lf 121509793849485) (lf 121509793849485)) (lf 9076870068535266164902) (lf 3375481))) (node (node (node (lf 1400971) (lf 14630469656) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 828750302298767380) (lf 16040452267) (lf 16040452267)) (node (lf 121510330671253) (lf 8560262132181328658494) (lf 121510330671253) (lf 121510330671253)) (lf 135255098540210)) (node (node (lf 12013723795) (lf 819749697698054188) (lf 12013723795) (lf 12013723795)) (node (lf 104466155454634) (lf 882806692101259286) (lf 104466155454634) (lf 104466155454634)) (lf 6241869901) (lf 3244301)) (node (node (lf 88521223397517) (lf 126458065109076) (lf 88521223397517) (lf 88521223397517)) (node (lf 15503777987) (lf 909828290536620064) (lf 15503777987) (lf 15503777987)) (lf 1876195) (lf 3342663)) (node (node (lf 1417349) (lf 7231790286609372577804) (lf 1417349) (lf 1417349)) (node (lf 5436465227) (lf 8560262121186212380714) (lf 5436465227) (lf 5436465227)) (lf 7047258185) (lf 3359103)))) (node (node (node (node (lf 1106053) (lf 85771235688476) (lf 1106053) (lf 1106053)) (node (lf 860199) (lf 828750301761896460) (lf 860199) (lf 860199)) (node (lf 1712209) (lf 7674737344151785357360) (lf 1712209) (lf 1712209)) (lf 130857723248810)) (node (node (lf 647199) (lf 1035953265466703896) (lf 647199) (lf 647199)) (node (lf 12550856883) (lf 1044936278552674324) (lf 12550856883) (lf 12550856883)) (node (lf 16577716375) (lf 7969930297422576746566) (lf 16577716375) (lf 16577716375)) (lf 1693419988264583256)) (node (node (lf 1252017190694215698) (lf 12214403126) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 1597507) (lf 8560226081394077073430) (lf 1597507) (lf 1597507)) (lf 6510338079) (lf 3326231)) (node (node (lf 4228112407) (lf 1035940071326974024) (lf 4228112407) (lf 4228112407)) (node (lf 99135754527527676485877828) (lf 8560226086891635212320) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15906676933) (lf 3391835))) (node (node (node (lf 1089541) (lf 116557292929096) (lf 1089541) (lf 1089541)) (node (lf 11068532865974057410602) (lf 936849886958714892) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1008921229322190992) (lf 1044939579503476798) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 15906480301)) (node (node (lf 1695919) (lf 8043618171436002656284) (lf 1695919) (lf 1695919)) (node (lf 101717107957911) (lf 8560262109091584475156) (lf 101717107957911) (lf 101717107957911)) (lf 66526963769369) (lf 1711431637323710524)) (node (node (lf 5972959257) (lf 119859250413626) (lf 5972959257) (lf 5972959257)) (node (lf 42336097181763) (lf 7305703371390492999706) (lf 42336097181763) (lf 42336097181763)) (lf 12986944728738600517664) (lf 3309863)) (node (node (lf 10625473221738958618640) (lf 9150539935839179931724) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 42336231399437) (lf 936849888703545382) (lf 42336231399437) (lf 42336231399437)) (lf 128108608413863) (lf 3424615))) (node (node (node (lf 598021) (lf 11543085080) (lf 598021) (lf 598021)) (node (lf 3154468903) (lf 7969669061156398088212) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 1044949475108126800) (lf 48933972254741) (lf 48933972254741)) (lf 974947)) (node (node (lf 11879587985) (lf 7822338307344378200092) (lf 11879587985) (lf 11879587985)) (node (lf 9076626847213796245654) (lf 7305658333195195957270) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 122610379350171) (lf 3350935)) (node (node (lf 8043618172539877081226) (lf 15301640264) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1026932878448541828) (lf 8191102054232423186464) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 123709622460577) (lf 3309887)) (node (node (lf 1368227) (lf 792721503199559712) (lf 1368227) (lf 1368227)) (node (lf 114912724033677) (lf 8191246172719034187814) (lf 114912724033677) (lf 114912724033677)) (lf 66527500755045) (lf 3473785))) (node (node (node (lf 80999653353768227677749252) (lf 917528) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959783715651750) (lf 7674566191972782178324) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 990909030104334484) (lf 8560181070686570725444) (lf 990909030104334484) (lf 990909030104334484)) (lf 2023543)) (node (node (lf 7748434236364146507923) (lf 11543314476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855786745484361882) (lf 1044936278686892054) (lf 855786745484361882) (lf 855786745484361882)) (lf 6510321693) (lf 3162383)) (node (node (lf 88521223348365) (lf 125358956118106) (lf 88521223348365) (lf 88521223348365)) (node (lf 48933166964805) (lf 1044936279357980704) (lf 48933166964805) (lf 48933166964805)) (lf 15504007363) (lf 3244363)) (node (node (lf 125355869618308) (lf 7969660049559096819724) (lf 125355869618308) (lf 125355869618308)) (node (lf 5302214727) (lf 936849889374634032) (lf 5302214727) (lf 5302214727)) (lf 136904835916005) (lf 3506559)))) (node (node (node (node (lf 1597573) (lf 12482723851) (lf 1597573) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 7969714092754625363980) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62127843418185) (lf 8560199074089963962416) (lf 62127843418185) (lf 62127843418185)) (lf 1941613)) (node (node (lf 1187975) (lf 1117019159478976536) (lf 1187975) (lf 1187975)) (node (lf 12550824083) (lf 7453367392674450538516) (lf 12550824083) (lf 12550824083)) (node (lf 1108004269683425430) (lf 8560262136579375169606) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 136905775325369)) (node (node (lf 12282159251) (lf 123157516910646) (lf 12282159251) (lf 12282159251)) (node (lf 5570617411) (lf 6272613645666841002010) (lf 5570617411) (lf 5570617411)) (lf 123710025195727) (lf 3277083)) (node (node (lf 10805829783) (lf 116555749425224) (lf 10805829783) (lf 10805829783)) (node (lf 12175256455500821782538) (lf 7305676356389798494246) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 61029942616103) (lf 3244383))) (node (node (node (lf 1409392645) (lf 1026932874287022156) (lf 1409392645) (lf 1409392645)) (node (lf 11611234445) (lf 7674737324360576057356) (lf 11611234445) (lf 11611234445)) (node (lf 6107603027) (lf 999906881764573252) (lf 6107603027) (lf 6107603027)) (lf 7584210991)) (node (node (lf 2214731789) (lf 112160655638556) (lf 2214731789) (lf 2214731789)) (node (lf 101717107859607) (lf 7010456384819777716246) (lf 101717107859607) (lf 101717107859607)) (lf 12691900407449987383320) (lf 17181802716)) (node (node (lf 85231410240267290920763402) (lf 12483166266) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042086981) (lf 8191210137324945391642) (lf 55531042086981) (lf 55531042086981)) (lf 123710025212113) (lf 3195179)) (node (node (lf 123705863954589) (lf 1026932872743518284) (lf 123705863954589) (lf 123705863954589)) (node (lf 100344827939107644646129676) (lf 1071957877524906022) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 135805726941383) (lf 3309935))) (node (node (node (lf 1188989885655154692) (lf 94565516541976) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 7449468967) (lf 6272586620770541846548) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400518164) (lf 1071984267011932264) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 679987)) (node (node (lf 1543675923) (lf 8265096193911231774748) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 828759098526138390) (lf 1531963) (lf 1531963)) (lf 999920078253867210) (lf 3383707)) (node (node (lf 15944730714125) (lf 116561923440716) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 7010555469509138186272) (lf 1630279) (lf 1630279)) (lf 8302034753247350751392) (lf 3195205)) (node (node (lf 11476983971) (lf 5534689831825006821388) (lf 11476983971) (lf 11476983971)) (node (lf 130305886822541) (lf 8560226090190170095654) (lf 130305886822541) (lf 130305886822541)) (lf 7584161895) (lf 3219847))) (node (node (node (lf 112711552868493) (lf 123151745351704) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703085) (lf 828753600833699860) (lf 7583703085) (lf 7583703085)) (node (lf 14564352151) (lf 8191291225207982391364) (lf 14564352151) (lf 14564352151)) (lf 974951)) (node (node (lf 83418980732527781374738436) (lf 125355869110316) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564735) (lf 8560145016600784257046) (lf 1564735) (lf 1564735)) (lf 15101305051) (lf 3293455)) (node (node (lf 990879889489084564) (lf 126458870415456) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5436416071) (lf 8560145022098342395936) (lf 5436416071) (lf 5436416071)) (lf 1876069) (lf 3490125)) (node (node (lf 6912598055) (lf 5682272791614206427148) (lf 6912598055) (lf 6912598055)) (node (lf 7449731143) (lf 1071957878195994672) (lf 7449731143) (lf 7449731143)) (lf 136355080093924) (lf 102263641554968))))))
set_option maxRecDepth 524288 in
private def p30814 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32ee0368cba82a301b40a8414f80da053a0aac06d02a9391613a8d929c8718cc35f4e41826e06e271fc19f0e6b014439a4e3d80ca03840ad813e9c7715ec01a4e3987ae10d271bc3db19c938d606881c29c6701440cf81229c6318dc1f04dc183260abc6e04e2f8b2a0d5a716c557038d38ae2948e2988961392713c6310495389606c84348eaf1e8c3ab47798eb21de238cc7dd0e31388e06f81250229388603681a91c35387e0cf80b88e7f075c0fb46fd8e7e088a04dc6fd0135387606d84050171386e06d8e19880e02e270bcd8500f5385613482888e131ef43844e138c9a10a2708c0670da5383e3b286e09c1b01a436b8df09c171c6c3b34e09876210d237cc09b0ed21be26d9cdb30379381e18e83a09c0b19c41874e0381b61bea3bac7670ed31f7c3ba46fb80de098c05c46f781361bdc37d87dd0f9a1b843b48e0180be001c1b24dff80a6099405c4dfd870e109a6fdcd8f037937de0c980651bed37e605280b7050d37de07182af0da537d605282889be700e403d4df187de0c746f7c37f06cd37b63c084289bd7361403b4de98aae10e2380c7010135379e23684c89bcb04ac08b4de38142378605982869b9714c46e54ddf8dca1e126dac12b1b69377637b809a9bb7043423b4dd9807a0e3402f4d53816602b46a94dd78a6210aa6eac12b023535ae04d8d6b0379374e05080b305113746388871c8e871e8c3a14dcf816e10e23b0c7cd0ec11dbe3ac876e9b0b361404d4dcd8df2026a6b8c2e1013635c409f4ceb813633ac2134dcb813610ac675cceb0ded372601d80c502b6017c6e3c70501f935e60eb8d789b8b02f403b805f1b871b943774dc181c6045210fc2e1043d36860298da09b7f099c1884dbd80ce087a6ddc21b0e761f5a6dcc0d71b55367e3388d9e9b6f1fcc3a8c7e50ea136d6062818b036e04546d9c7110e5536c613883109b5f1e243ac86f49b5b1d0c3d186f29b5709941444da981a6090c1414d8980d6034c1218d889b4f09941054da58d2a368e35b87d10fca1f8a39dc7c70e751a5e338843f096213b434b46db8db61e3a6d0c2651aa514de21d85369b3f19e434a47978fca1e5a3e9c7d50fa51bfe37f809a8f171f943c54d9d898211ca6cdc1a7062936662eb8ccc9b2f0a3418082e49aaf03446ab4d95805e006c0fb47058e0a1f7c3714d93881202e26c8c4150a5135be110873f813635bc39f473d8fba1cf2399c7cd0e65363e39586e58f9a1b926c6c12b036d1d3e3f8874e9b1703642ab81ca8ddb1f7c3764cd18d8e1fbe35b8cd10fdd362602380869b0f1f7c39f4d858dee1f7437546d78ede026c36b87009b071bec04d4d8181360d9c37d8d7f8f9a1da26bec31d06d90a06140809a9af701c420180b88e931d2404d46d58daa026a388c7cd0e211d2638887cd0df51b5637e8d1702291b4e04d86fb0da61c4408e42818dfe0a0436a87489aaf01ac0bb8d568e1b1f743864d59813635643704d7984e2014c15c820a8e3f1ef438f4d778322045238dc7df0e351d963ee87649aeb026c37d8d738da61da41b24d718e3635be3ef86f89adb1c9c0dc4d6b9ab21c9a0a9c06d02a535a60718d6781361bec6b2c6d30e22045a39ac0e502451c4e38987bd0e69358e38687dd0dc135860db80fd1abf1ca46aec7df0e091cde36a87369ab7034c143415780da03b40ab4d598fba1bda6abc045010d355602982711aa7075c10547c580a609c40eb820c8db31b643e24cbf80da055a187c679197d0c3618780b30619354605a83108e9b143423846dd8dba1d326a7c4c30d5935360f081e30cdd1a5e22d878f0d2e1b6e36d87d89a9713dc0da85369a9319ec2f086928dbf1f3c36f87ef1a8f19e43634d45851e0aa26a1c68905b61ab26a0cd09006934fe0ec804703ed34f622184c31a6d34ee34086c69a73110c2878d37821a11ca69ac5350f161f943d34d338ce21a5a698c5030d7d1e363ea878c9a5f09b41184d2d898e1b24354443b8fa61f543d444318862029421d4d2b803600c41aa4d2983b6076417a4d27892a123407b4d258a12071a673c32b19cd348e2d4866e8d631b243584d218d92180a68fc0a1014a14a23aac7dd0ea9347605280b50389346e02a868b06e534663b58d178f7a1c4a68ac0550816344e1b985b38b5216cc3374d11834614a2687c0ab016200d2686c6730b0e342e35b87b10faa1f9a684c1db03ba19ba24dc68b0936015420583729a0f1a1c3544d058d4e1322681c19f0385340620a80b899ff14241f34cfd8cc619a424e4cfb8d0a1aba67cc2a50cdd1e6e3ee879a99ef039408841cd8a120faa0e3c1cd0142071a67ac6370d7d33ce2a58cf1880e10e2677c6030bfa1a143374ced81ae0a22675c7dd0f0133a6134864899cf01c420583ae89431284332849a99cb156c2a986be99c7152429f86be99c3127424d868b19bd3366038832519b1337e2028cdd80aa0c8c1b94cdb880a10e266cc3c308060eba66bc44d089e33560fa81ed0069334e28886be99a31fc43f04ccf83be08c2666c6710d2a160c665c7d10f5f1f943d74cc9846e1d1e35b87470f8e1fa2663c637198b142435f4cc38cda04241544cc189d6134a65fc6950d8a1f3c65ec7f10fdd32ee07a8150997319a433285cd0b8e09cc1054cb791960bec49f4cb585fa240a659c447089200d2349c6710d2526ee20f84231375) (ReplayFast.packedGroup 6 0x1fde3d587f68f1b1e343fa4f6f8a0e11c27b6c6790d2d3dae22584e09ed3039c0a74f678a163d327b2c1a11ec709b41894f61888a11c27afc4c71e953d7619583729eb71a1c3564f598c6a1afa7abc6310d7d0d760ce80d903950d4e1a9801f06b93d5606a808a9ea701241e68f51864a0d527a7c78f0fcd3d3636486be9e97140422284729e930ea477a4f47829239827a2c78b0f5e160432d84589b3b110c6ce4f43888a11da7a0c34d08ed3cfe34784a29e7b1a3c16a4f3b888611d279cc44308e53cde11582f49e6b15bc30a4f3385fe0bc2798c5030752137a797c14909c13cb63c6845a9e5719e46994f2984da0c42793c5730ae200d20e0c44509bd06fe0e081bf01713c9611586169e4708ac1774f2184563c7e14882ee9e3b1f4c6994d9b84da0bac6cd4f1b80d20fec3b94b3f80d6034405c4afd8a061392560c04901112afe55f819115f92afe5608abf03322cfa560c1970326066c5604ead81b23ab257ec19503262bf278cc6ed0ecd38660d180d91c313c5e3f28d1902393c5601f80bf1e221f54789c70d0dd53c460b08076860b094c1824f0f8aea1852786c2530dfe1d5c1824f0b81820edc020807a9e13142c0c24f07807a0de41b38f059c1e017a781cf0118320e2c6054f0186f20e0460745258a4a112c26f4eff834a03b40a74efd8c6e0fa226cc4d91975159605285751cc5157e2b286bb0abd3a4603b8e9103713bee0798291029d3be60d281229def065c15781149deb112c27f851d09bd3bce073819d02da053a778c1f705260aa2777c0c300820eec03d4e898c5a3a22776c14f02a603d426f4eeb8aaa1afa774c1a103953b9e06d82869c7718c41434ca38afa38ea647cca307e60ff46474ca399460fc46494ee58b7216fc3374ee3865e0cb433742479aae05dc1238edc8dfb019c12c86fd0e02004c3b783649ae3019c12c8d708dfb019c12c82e10df93b862ab84309dbf090c6ab4edd99ca071a76dc2671da13b666728289051602dc04284369daf10141b94e55848e3952769c1cb1da6339276ac26701ae0a0a769c63105153b4606d82889d9f0fcc3b94ecd80a206ac05c4ecb8a96072a764c5950c053b1e01c838707763b1602f8ec39b8601e2760c1ad02453afe35086029d7b18bc30d4d6d8e1a35b275dc56f0b313ae613482869c3f014470f4eb78e821c446e04eb58166070a759c26719d93ac612d8d829d5f02dc2194ead8a960722755c50d0d7d3aa617082590e321cf4753800f04453a9e1708193027d3a961888ea386263a8614b82f49d3f099c1444e9d84ce06bc70d4d01835e340274dc6491d3315d430d4e978a66109a74ac31906c939160d580511c893a4e0dc80791d231bb43944e8f9c0e0d62746c4151cc53a2e16782c70cdd340613a8d009d1315bc30d4e878aea1732742cd5d01fd3a0e6ef84269d031c640a04e699cd203f273fc0e101f939f61dd80789cf714342394e798a6606e273bc70d022d39d620284329ce71654738c6a70c0539be05180a106211f8612486be8e9f1d3c3f04e6d80660d5a735cd0903ed39a638687029ccf1dcc6b64ded8ee637b2732c45701fd398e13a86489cc30a4417a4e5f85be0c2a72ec4911a25396e16f813e9cb3104c66e4df3818e0e446f94e5786320d9a72ac3db0115394e20980b89ca306840e14e4f8c421eb2726c2750621392e31786be9c9318cc6694e358b2a0d62711c6ef0e0e03f270ec0d507ae022a70bc32306b138363a182209c0f0ca4193866e9bfb011c12483df011537de0ca87729be719341fa84289bdf09d41894de581b210ca6eec12b1aed375e071811c9b931a9c3004dc582ee38d26bec68f05a534960318e169a2701546894d1587ee383224dc49b093932d61958d14843f019c10f47f1819237f23f6c3f31bad1fae0348e068fd309746fb47e587f235f23f1c0e11b911f7e0318dc48fbb144469247d58316388a3e6c0551c391f1e0c58de48f7f0fc46f747bd80c637ca2c2c6730b0904fe032813e80f7018c03d422180ce08820a0c0650281050e032814280ef018c03b439d80d20e721cdc06907350e7e034839e80f3018c03c445d8cea117222fc67508bd116e33a845a8447019c11143a180d20e8234ac6710d291a66338869888b319d422c47b9996a232a2c3c6730b0d160633985808b0719cc2c147b78faa1eda3a5c7d50e951ce63ea87388f631f543d847ad8fca1f8a3bdc7e50ef51d163f28744802b1f3400a47938f9a1e4a383c7cd0e0d1dce3ee8ddc8d9b1f74366475b8fba1dca3a9c75b0ea51eae3d687aa8f1f1eb43c7477f8f5a1dfa392c7ad0e491ece3e387b88efb1f1c3be47718f8e1dc23d2c7c70f6519863f886608eb31d643d247898eb21e223b1c7590ec51e8e3d187be8f431ef43d047958f7a1e52396c7bd0e591b3e3ef86ce8ebf1f7c3af46b78fda1ada3f3c7eb0d6d1f8e3f186b68fc31f8435b47cb8fd21ada368c7e70d6d19863e58660802b1b4400a46cf8d9e0052366c6cd0029391e170819304b20c126bbc0e31aed38f60c48e3c9b4f014c6d34d3d8a1e34f26a7c6871a9d34be0378d2e99e7036467943af80e20eba045c06b0115082e029820a8427014c109420f80a6083a106c053041908460298210846301bc1184ccf80de333a1b9c05506e5048e0288122811301ac044408780d6021a046c06b0119)) (q (ReplayFast.packedGroup 6 0x3d0282cc6790d85415e1d48614a0ab0abc12e8748a0a7136c294504f8c6e02141f54d698dae0db2588c31d073520ce0c88d68900b02b40118cd302a120064198801100a1a9c41380af013e0154029837f17660a2481b48059066201441380ad013e072c02a805107260dfc588812b17212b0e3148586900b20cc5618804a09713ac668504986fe0e1c61c4f199e3201e258dc027002e16441ac4801904e20044198b1b00aa0dfc64e4b0d80aa01441bf8b0d02562e32561c80d1027108c4094801900208544198391158641240978804a09302b404f81cb015e01441448ac4958714cc09b880c900302b404f81cb1002014c028812f026e2b0a783c3191e0d40f63438c2580aa0144221849e98373b446124b579da2306a419c8331e5e2c6e05880ad00aa014429486870896127a419c80110662c6a527cb57025604c45274b5794de049c563483d84061c4c08e4833816202b429484c3090641445ab86a70d4a40d441988378a06392a419c05500a6009c00b8355207a2e5c5c58b8316aa412c2d08837107a40ec419503d80aa01440959049104d2c6e58d904e96af02c404f843920792c6e40086a720a22c6c0958b56963701540288b1b161e0e0c4135051815a027c0e5504fa06a3152826c2af16fd2956095813114a9412e5c1838d172d41265858383162d411e02a80530706085c5e95045a076203a821c0af013e0a225a6c21704322d325abc05316ae085c5cd50418a0a1afa81fca8f042e29f281ec05115e204ac5b8503b80aa014c81cc56d0b9940de02a821517e940d6058809f08713806373876b06fe3802182c18d060940ce2828184a0630c641bb83648ec31d843bb502f9a1e0dca816c41306e540ae2db8fcaa0532d9c10a8b58a04f02d405281caa04b0f34811c325075d4086070815f0281407e12a80c11b0536b66a6820a8e430b8411a8721027e000c0078dac8e431c8438f87430de2087c0028076a03b133c0a14dad849e36b26ebc1911bad406e0cc86fea0331134199866ea02f027c04e8325009a00d280ac4db19cd404e12b8202a02305cc7b44525832e04721d1c50307461492807c60d0cdd4036029820d005602e2805c44320131a3c33750038c4e400a803c44706ad401622584df1eba128a801c33b0bd61602800c1a104d9116e32d845a9fff0ea41f44ffd8d1e12627fdc4eb0a2a13427fcc637010a092a74cc07100de3a627fbcbb106f22eca3d8c7b10f853fd62b48ccc9fe72fac51c823517f93fc620f8650940b3fc450283b314013fc61da83b716093fbe055809d08713fb6015820a9fd719b41544f5b898a3d6a7f4ccbd0d893f9e3c784589fcb14441f34fe38c721b127f0c7ad14c31f4434c4a0d94de29840ae89ea94131adc3a98d9693ff282450682e113fd3f66035806f1c4d3cae035806d0a1e04340c14d9d8a0e36726d1c07100de3a22187c67106020c3a535c02b003207da4ffc06b00da27fc5064a158ce2368a504c06f141228540ae815f14d52856504806b00de279c0ad8a149b47368c58fc5f10d292c7636887d31e552aee21f845a949301c403685011491297601480190221292622284e4943301c400c806f005628624ffca5d055e292455d816113fd297e2d3866e94bb01ac0368b1d14ba058450347cb8f961b643284a0980d601bc0368a09163e058452f4b23849629c6054809d05111fbe3f786c494333a240fb4a0d80d601b43edc7db1fb229c40af8a188fb7283459146dd8dba1f6a366c1d10d993f7e21c83e69fbb14542694e2980e201b47144dc38072017c6e187bc9fb700a405381229e9f1b643e54f2d9e5a1b42531cf4f08b12836531816114193f660ad815d13d9287e0af8a1e9faf09ac0ef820c9fab358c08a4fd384ca3f2a7e8c04901153f3e2088d1283cf07940f3866e9f9b019c12786fe9f97075c1064fc9864e110c1aa4fc78b460daa7e2c06907f21dca7e1c21917793f0616381229f7f069c7dec2eb029d3eee33f86c49f73035c7dbc1a101713ed606b8fb3834602e27d8c40508693ebe131823b1f5b0764118439f83420e7a7d5c0311ef232cc0884fa98c423dc27c9c5e70b0e332c34a4f2f80a23e4a69bc44b1e5d20fe28584c1088634da41dc04f1d1d20ce41d8833067a20fa41dc33f067220ea7d3c3b5076627ba7b2cf6505b93e963298f9b8db21f5a7b2c30d05223d94343830d0342072c36481c30a161afc26282f5029205147198313016e09d47cd849f0cd211347cf4fa3863a0fdc1c08f059e0a0d927d0c9f7025e277a7cfc61d0c5e0eba7cdc6870396131436481c30a161aa47cd855d091a3e7633785a9065e0dca7cdc1cb0d92070c2858f998d7e3e5e31784349f2b08544f24f9380aa12827c8c0d901a227d27c7c039076a01e27c6c37f06d53c6e267839a9b5b08d403b8dad1b790e7e133830a827b0fec12d80c3076a01e4375873d0eb60e741cf80131e3604f41114f8b84ce0c4a7c4c0c907de359a732c0431cc909b6037826d01713e1e31786169f0b115c25d47058716115c382805e9f070ba41864f8181be038c4f047058e0a03fa7bfc3db1ea93df606f815f032204fc6e881169ef7013c01a4f798aee3dde346866e9ebb102c7ae4a5994ae29642408a528e93062c3a4811a9eeb13041aa428b81a6022a142c28b01460a127b9c511010a06127b8c56b0b05) (ReplayFast.packedGroup 6 0x30441cb838708ba1a9c6f3844108bf02c404f8ab88883015464c439788ba0754608845f00aa30e41cb8c71072631dc353877108822e042a885590d7e01540298bc71bce2a4e10a8c0a8883015463883f300a22c0409584408ee301546388051160241445c18531025620321cbc0b1013e10e402a81d508ba014c5e3821703aa117402a8051160230442ab8b810256105c61c84a518ee0e5c3538771102a1f5c34c445d80ba0e0c1bf837908be075460880b1013e0154556845d164e10e41fe844088bb117c60881d506f20dfc1c18aad07fa02c404f844108722a840ea837906fe0e0c058809f08be30441fe8aad088210e4640851315263722220c199094a14ac26284c1102a201c34c87d10f161174220843f022e2abe28d87590e2d2a4e77584a500aa014c028868b0946173423286a715261b6c40a4aad80a22bbc1538a509527129440382a31dd61a2c22e843d0cdd075660880b1013e009c00b8aad03aa0d542368f9906fe0e0c55a8f750865075654982a703a92a0e393879b0a3507565568c11155e2a0c28481d50706327c55a50378ed20e720eac1d515053e666088e7315253c064f28a8b842a27a2541caaf206a2a0c8218a8a9507014c10a8a82955f0dfc556ca93182201545568f01155201541c98e73155d3c061538a928db71b6c34c4eeb80aa0144334866309452ab660890350a9e327a549ca93155a3044058809f0872327e5c78eea9557155c81a4a9398220154555846d15260dfc54a4aab993e01545558c44955b304402a86bb08d23c045568a929e03009c00b8c1108d20d541e98c9f86fe0e0c52c8c56993b0e041c58c389933085460b4c75842a3c02632c21515c92fe610a8bf8984b40dc5d94c11901e117a5abc05515772aec1c0837f18a52aee623839118892a8e5518c73072a31da551c38b071a327a54ec37907060e0464345cf8702173a407c5131e5d173e1bf83831951117e057845f0b9e203c5ab8a9d06fe0de41c08abb15463044676856698230dfc1bc838115762d5c5ebc0b1015e027c63a843495773e64642853f18f92a8e54e85cf101e2d5c55d838106fe014c5ee821518412a7622f85cf101e2d5c02a8a9d17ae0e445514bd780aa201464b8387184a31ca54ec80f00aa2f5c54e845e971f02c404f8b8e97af0e2c2e7845f101e2f5c29f8b57016202bc04f8055086a30446328f0318eb33d41434c6580aa014c10a8bc69823027c05884350b9e117c4078bd70a7e2d5c1ea86be97af2d5c058809f00aa32741c5839118ea32646328c1096af02bc02a8bd7194e40f42a48b56a07b01548218c1707223062653c0af06fe0e0460d85492086308260dcc1b194d2f5e0298bd706fe0e0410a8be10a922f725ebc05500a608545eb854914cd1b7e36f8d9e984b3e6455686bf0b223092556c027002e2ab27ccc027002e11bc721c50906a93096612903d0bf13196013801707a611bc1aa4c118d7e2e3e1ea8434957702c404f8f98954b13b455d480f8b9e117c55284c106f20e1c19a80b1013e01540288c110a86155c2a78555161e2e3c09588070d7e0cf421a8633101d304602a82a7164d2aae02a837f072629646254aa58b9e117c55585450a8601540138017154a30448248c3a9893009c00b83590c660d5261fcb7106fe2db25c1cb8106fe2e0a608c46d155b0d645568354970f31fc2ab8b86955b18cc8304aab80aa2aac1538c4895570dfc1c18aab0a9e15542608aac97ab319476d8c10955b02c404f8aad191630fc35386bf157310d43198602955b009c00b83591c860d52555cc7f195611b452c4aa5854e117a551c2a718892a761538c4694cf01540298bd507222f4a402c80507220e4c64f4805992e0e5464d445f88be173e2e78aa488bf201402a8a6715520e4c1c8838700aa01445298aad1556151c53a812b155e2a4c35388151b3a201c28e88091b3e13b43e8878b08bd299e02a8805155a40d42a18aab07162a7402a805114a6150c555812f0a9629d401380171b3a14741aa8aa307ae299c0be906513e12016058809f06fe0e0c1c08805156e2ad455c8b1b8a8610e2402c5cf100a2a9602e880c900b0de41c0837f10092a8e05880ad013e008c0a88e391e1120166ce880514b22a92402cd9d0a3a201452c8aa0900b014401380170a92150c2a58aa314ae29e458d835502560f5c40289f702fa29a4832c15d0ff507566ce8a5883a707540e986608b9f14ac2e750458ed635fc68b8d830012045a6a4c8151a66352434c86771022174c2f59044a0c719a4331849ea0c3008c00b8e3599a604426f3c0af013e180c31a82868b9f173c1538de6984b1a2c61245cf902602c404f8e350b9e0e0c21c8ab48b9f204c058809f00aa41822e5c5cf0cc6172a71ac8130162027c02a8e3520c310e4554505f8a1a3ce271ac81310020de481a8ec91541379e40980b1013e379c21c8a949bcf204c71a88130162027c6f38055102602c404f83810872311282ed05d072a0e04625505d988e0e0c62e4e3590020154264846d206a2c9a6f3c43918a52c9e6228b0d86f230ea52cc027002e38d2508ca11164e057c50e4a1182c2056c5084813870e0e441bf880100aa01444098a5920a22c346f38b0102562e0252cc81307220dfc056809f00a229640e5905a94b304c40958a58a0b701540288acd024e29d27a0c4430a1a))) (q (q (ReplayFast.packedGroup 6 0x1ad427b84eb09461c3c3fd88090d1e1c6c69b87fd0282365c3ff46c78a92075406f812503161b1c2958ad70992115408b870f1aba00ec0804ad78a92009401380170d4a130c1aa8c490d7e0f4c20c46c783aa04942a4880d098a0754092880d03160cd42a484a501be07ec0138017102a29041ac8807022e1c5c3ac8acd0d8e34cc1fe851b147b1f44276843f14792b3633b867b20762042363c54903aa049440a87f90316129406f81fb1a661f3c65e86c70d860ffc1308a93818a359a520ca4103a9299e1bf81fa94b318b41ab4a4181f2367251fc4db02a128760c58a1c945f02bc7684a298316037c51487110e5606e40b08ed1145d1d06295818b018a027c00b874114521c4439581b902b21f840434a2988363bdc5ea441983f60e0c1bf854903aa037c514846908321f1c013801706aa0ec401d870f0dda2ae452c8a44947b1e2c22c4a2983f60de41bf8053179208548218c0c901f151435f4549945214fe0fd837f07020de429f8c7d1502014c5ee80af101e15242b38a3d19da308251ec053042a2f722a4c1fb042a329a29fca2903f6203c51e853f0a920de41c08053147e28a44078a3d171e338a509c16102b6284a51fcbcb17ae31d251ec1fb06fe0e04057805317c2085460d4a298162027c21c81d503f60dfc1bc838101f2173c63e8a5900a2015425080b1015a28a251ac4f71d0a1c3a514cf4b0a5128760658d66942308f4143484185560c4a3a0c0b1013e38e2012c05b00491066013801707ba1062012c1fb07060dfc02a8053002e00943a08b57164e2edc62b821517ee29642ca846903ee091475f86be8e8307ec1bc80af00a61d045d882151da22fca3a0c0b1013e009c00b8b8f0e8216541ab83d30d7e348421c474183f60e0c058809f0e8231443eac3c308691d060fd838303aa014c5de821517fa014457b80df00aa417401d806907ee0c743a0870f15562ddc3ea818b147a07f46c1474180a62ef4057809f15de2fac11d82828837066408b41fb83f6410c42041fb83f601543a08a11143a28a460c83910836305a514ca1d142228a40fd4a31842a2f62514c41b042a299a20dcb8f0835287650881fb155639cc3a0805500a628745ec8215183928761c99046942307ec02a8a1115462aac4094a1183f6075407c80ad013e015450886f3143a34140e2850f08d5287602a81fb14221bcc2a885590d7e005c01285930c6207da508caab206a152c797481390260e1c1c68c9a902731c41c98c768e8302bc67646f38de60e441c58c708de731cc1c38c96883702c404f839799ca10e20fdc1d500aa07ec1cb8b630836090c3a0441b80aa00ec50e80bd08361bcc377807704661d06057809f05051bce20d805500a22b3406f805316a603e482d803b0e0e1c4407f8ef7042e11545bc8b9114b23b6c5c083871715106e02a8a1d00a22b3406f803b015e02b404f802302b228440a782df050608cc11d8b5b00a601545a981d104ae02f40318027002e36f43a08743002a1bcc3de821707620cdc5c88e2f17010e5e0fd805500a608545a941fb80aa014c028839703f6410c20d818b18ca2b5a20dc05500a6106c0ea8131018a00ec02a805300a20e1c1c9881303721cac3838a31042a2b5c5e38a2917b128c602a8051181630745728a2994b2037c22a80fe908301540298c24902714ac40941fb872e075402a815902c207ec51f8d8900aa014c20dcc9917a507ee02a805300a207ec56b904318c907ee0ac81d5070e05840988055013e014c00b80df031607ec5148bc701120f34608805500a62f44034904317522e7c1278f8883f707540ac8a3502c201540fd9043042a28c220cc46906a907ee0ea8d8903f6027c00b8089070e01541e68a9283f7290404f80170112021c31b80ad00460544281814f05be0e4402a86bf161e07ec1f9841907de106c6498c910a8a2102587c069042a3052520c0550046094412e825718063efc5f341fb813e005c04382330316037c09880c500aa373436a8d87042a07ec6088dbd17cd28d60ad805500a62cc48218215166d11763768076872f28d40c5805100aa063c58781d5026203e481a8ce30a7e0e5c22e81850ff528d6058809f146a10e251ec71101be1f540fd8014946b075451a872b147a04c402a805300a2290456b8a4381be3592520cb41026203e4058809f042a117c3fd8435015e027c02a8f7307ae0a1c781445f8a9e117a51ec1d5026203e478483970ff528d629581d5026203140dc8397815a0564011805503aa2d04508815109fe058451a8b47171e28f41c5838d1482290c2a186a7072d2d1e67186bf0aaa3cba5a0c15b02b202b404f8023002e022428483d707922d0477a8150968301545a0845f07162d1a409c53110252ae60b08ab89823027c00b823f010d2bbe03381d10d9d2ae605f8078955300fc0af80fe9503009c00b85071c851dc60b08e928ac71324286846b888611da22fc5550d7e1176058809f07b610d21cbc6b90d7a117c2b141d598220154029845d072e0e1c1c681d517662a045e98bd90d4e40d4235855508be1afa0eacc1103aa1dc45548aad8aaa153c35f4aa9a06a1dc61cb838708ba015462282a7155111ae011801708d6044428584c888831a2c25141d588820e5c1c381d50162027c02a8f97164d11061cb838d08ba1104057809f00aa085471d8c1c8883) (ReplayFast.packedGroup 6 0xd279ac0691f113cce0e581809e5f05fc0c180d1039503fe07f8d5f03713c5e68780a70a5115ce14e85730cdd3c462b9856d205d3c0e7d28d9e9df3110c26184709dd700d414e87709933110c64c4ec7808a021a64cc4c319313afe34685790cdd3a4633486651d213ab620e85349d47230c27588c49d270a5c8054e91840e174229bc5371a653a1619a84769cfb0c94739c04d06ad2c763388b1c9cab1a2c3374e43852e0c1c17748e991d213d427b88da937326e44b184fd118926e627a84f7117d23a64dc84fd11d139062808445009e012c23b4e3b9a8e04e47994e398c521eb23dacfe70f69382602783589c030cfc7a24d9981a2021a6b8c6870cdd35260a88d4905e5298e2b5867b1b31237e34682d691b3112c7fe477f8cea298a3a3c67b1ae108e63a38238877f01d43f3877f077d235e46c8e0111ae13d446f4e0189ee13f44d748d989f213cc27d88d89bdb011c0444de792be13f44604dc581aa0222665cccb0d3129867a28a609ae3175c34a4d4982a23a8a685cd0b0b052b2e56584a09a6f1a142e84d218d1617425f3cbe7118d345605a8312904f005c4134d05834e0c42667c1390301329e2268034993f195c3494c998d0e1262612cc250fe9325e0d280ed02a11b0e06c84388cff19fc31d86c299231a142e34c75887e3fea639c035053e3196227866e98a3113c08f8f3e9893033c6f64c398166072a21dc43b0d3102be0578034984b1f4c6cf4c1b8c763eea60cc19d017130563d687d11b3d1ade31086b69823098c1444c038fa21a4a5f3c1b510e52f860ce81c88e43094c3904bdd809e38ba5ecc0bf1d212f5e0c98d7094cf010c53341fb87fa07ea5eac0c91c012d365a6902897a7018c80f4bd1818a39025e6c1991e2d2aa60648d14900f105c4034aa381c22aa254eca9d15452f1e0ca901c973f140c7ff4b9b87fe3f1a5c9c0c31cf92e3e06d8fb0970f099c7dc4b79807e3c425b1c0c31d8d087e12c821e8fdb03343f64aef87f60e823f1c1310fc51f7e01c87de95b314145774a3d8a022b620f0c1e114791ff602787fc8e830fbc3a045e1835217825adc1a9147d2ae601f8ab896af14448274b5384d233b22eac5d51f512d460d78dee968f141469b4b4181da3be259bc1a31d592ca606a8e548f7b02f43de4b278c5a3cd2266c5ab09992c3e3648f5a89b306a426c4b0784d6333a577c14909c52b9e20a8ae584de02e256cc1490ff12b5e0eb820a959b131c3564acb9ffa38fa555c5d90c523dc2540c2650421299e22b81008def1bdc000800d1e092906072801b00620d6482f8356947b0ad41074a3583ae083a517c773145300341b24a1f9f3e185a509c6551f361a62500cd6300bd26ae14882f086d30c641b4488d882a06bc294484f83a2404a426c93505f6230240ac84f109a12b442a48119426287c594480f8a0e11ca406c88d09e2213a404c0db01ae157a403c37f10252016346856d0b8d20062f885df1355173e2e788048fff17cc2f889a68f631ec432947fd847616543fdc1d903ed1fe622284e08f6f06a47b447718cde381c3a5c57900691d0618d83b307351b3e2d7902c87a7165402781f70c0609043508aad0d7e0f4c21846c7833e37122f0c40d20a51606317857b074e18522a4c28f203114fe07282b7024514e631d86c50fea1d2c3db82b30cba1692266c6630cd2353422fc265041911666e88142883301240434363870a0eec02080c307e20c6481887671afe1d7c3c283410956109a0fdc065032a1b5c81841d586320fc47778d730ddd02c63138580804b189c66640178162027c02881fb002e00941c0837f162a10e429f8025804a014400b81fb00a60dfc81a8ad92086085457340278a220612012c01703f6075401283790076153c2a185550aae14ac02880b1013e1afc22f8b8f15962c1c50080c50262063c7048770804b005c0fd805106fe00948218ae6804b005c02881fb06fe014c10a8ad8802f07ec02a8549002e0de41bf8363004e00945c18547170e066422c4025804e152401281fb06f20dfc1c1801706c6320435380531792062c10a8459181a31fc6f3853d101d009e2a4802503f60de41bf8383002e0d8c64086a703aa049c01d84a501f213246a484430fb211dc3d58419004d0d8e2a48aab0162027c1b1843888d3143423b436383aa049c0fd8379002e152406f80af00a614ac2aa85430a9e0d8c0c580c508b22f3410a87411451116629581d5024e07ec1c183790a92129406f80f907fa106c6ce8717098a201c3ac88150a3628f434c436380a62d44517821516c10d860b78088802f00942a48e73002d074e276843f08b1009e25280df101a132429c84550a7628d420d401783aa049c2a48017098600942a480170d3e1b1c5338335094a01540288807098a203440084f30a26128c21e84590f161e9c29d40178ff21b1c5338549094a075406f81fb004e005c40a867108d20d641aa84c9159a34cc3e787fb207620441b083630bc200ec0e98199032e1b7a0e9c52b00a6045c38787170eb21b3c3fe8aab0786150c5ac8b9b1726074c266851a8ffb0154029805117be2e5c0e98547087a128a3fdc81508d215242648c4915021b1c533868b1022178455686bf0ab22e5a234c6c714ce152425281d501be0154028846908c629044068d490fa21f643a887ab0a7214ec28981990836)) (q (ReplayFast.packedGroup 6 0x27324e7d17913a2177c4e751798bb217a44e951778bde27427f6cfed017128ae10a8a2a95e704dc0958af295d304dc0958ae8a2eb00b41ab5173807201da8b8c0e3022d45be071814083cf079c118516d881a136c811516b834e0bac7765169881a408a8b3c38107062ada8b2c4cb02a1458e0f38d2e9ad7094c6b551618b5619ba8afc72d0379457601c805ea2b7028405a8434a2af006c8ab4a598062006c3178a58a2b306a40a7515780620d5a6d9c18b1b6604528aac7630de9234e3188f6691a3234c28a88d09cf3033473c515383be09ac10551518166048a797cf2f033e05fa74bc37b1d2d44663169118a29f0ea457e514d84e60842870c6c921c1452e0868d44a29310341d751478a36050438d879ca0b70a3c82d51458d1a450e2ba85c8a2830eb426f513f889e127a2eac5d5183544f617d87aca277013c568509fa126427a89cc62f19a544de70c8405093144d60ce814ea26718dc1425131819e384a897c17302a144b62db8cdca1e300ec070815b018a0504878805ea2570664865512987fa40c2893c3f1206144961fb831d06c9448e070818902813b161c583b71d894486297818f17a1447e0768b5a8e0b00ec382511d8332047288dc1310256293288cc56f0c2d1fe628087f8a22f15d479251158e6e080a889c3990c290ace14682b2a2230de4640510f8ea20b8a29bc4f3095214da7cdcf9b0d290a060638280a21b0bfc79045d58fe61ebc2ea510b8be209fc3128f029e4b18c479251098b862fba5eac3f117a9440e0929108a1c31a1c8815091810a4242843c505210d2e7e3178b9e96f302fc5bc4fab89fe43827b0c5011ec13c360198faa9acb04a46b246fd83261bf276cc18d1e190f9606a8ed887c70f9435e83e2a213062c8655107870e00f402f4f0582562f541bf8d170f8e00440018f04a20b01944194e398ce638e2695c04d1a560442881c4c50d5144060268354a1ff09a47da50fd8a2a34ea799c06d00d63cca87dc49f2182127287cc11f05ad43de85190aaa1eb199433380f6a1e715c41a585988e43030439040af815202ba878c71b0dc543be2e0866ea1db1a342e64c39814630e2875c19d197d43a614d8cbea1cf00d40a28f689e3b1a3c78e4e3b8a2a38ea85ac1f5216943964d581a11ec53de61478f78a1c70b0c33750e18a3a3daa3b8c4430ee1437e1a5844708ed31963458c64990b068473781ca98c7321463150dd833a072a799c09d014e3cca568c07115a1436e0d782f0a1b3428c80450d789e613d44af50d5813a02a41414c8981ae072a642cc850d823222804c44b2011434e13182690c2d40a60509028a1a3013c2cc4b9380822e4a867c291055143360d38cbe95a30c9401a4a5795a229e40958a56a197037c08b4ad1824e04c456850c9842a303a863c331075d431685e903ba15640ea861c2710419430620883729fc319c47f050bf851e35f285ec28f201142ee17c8d96a1730e941f04c17981a0de460b50b599aa429c85a50b78d1a428c33750b5820a0aa2859c03b00bd42c606f818b1acd42be191902ea15b0c8c853448388f6120c68450ab8d1e3192854c1050069429e14982950069428e14c90a29c3b012470e50a5856e19ba658c0b506e532be245847f0cdd31be6588c6f0d8232ba851c29b00692fee2038432978b302410a8bc497df09cc1064b4b97de31bc1708b4a8a7713d429d4941977608545fd492792820c04493453b883a14ea850c68f089e0a6c337509f97fa08545de509d8a26216a7f2c0851fc93f1e7dc895d12e6129c4c14fb99f8e3ee284dc17b0d7d426649a83011235425e07480eb0cdd42560d08310a127086410b8ba4a123144477e508f900226a42f189ac984b072c0be490981de127a42dcc2520b1216642d84ad0962216242dc9090972216a846c3c70d7d422e34585c896032c141bf8b00a113127c7608498a10f0524272508581460284189508397c608546135081821a419a217c33f085d2d1e28e8b46a0ff1da43c1442f867a2662216c42f085a02e283ec50f08e541ee345866f0e9715dc3a550799d7e00d283bc34708ed41d6027835720e700cc0fb47718d161dc2269c65f09a538ee3e887cf0f2e32f471d84d29997332c2c1452782922d1c2938f62a0e3013c73544d187321342837c44d0aee3952836c44d1ef141ae6d78426a0d31d6c375506785ba0aa27f4c33f067a26523e0cfe90f81416e16d905aa0cb026c3d0851aa0c3020c013505d89863ce282dc10d0551414e025873ea0a3049c574504f891a34da2d2c2010b49411e08681849ca7015472943bd883e0ef281ec2731b5940ee2268cd48f931f2429a503581b2072c814c0b5086d194e13f86529e3b11343374a1388421fd62f8827f14251e6628a84f30cf212a478e87990fea3f746a3813905fe26aa80fc2db1a8934d669a81d28f931eac3e4501d866a074a7b1c2f51ec60bc2809c1d70b993ffe3eb87b30b493ff619c81d29fcf05fc0c180d101153f7e00e803306a91dfe32c877e9eef15b47bb4fdd887e3f727e3c4a9095a12c443f423784fe08da29cc6810a713eee71f8ce09f7325ac25989509f5313cc27689749f3f01ac038809d01563f7a7cccf3f05dd2fe65fc8bb89bb7143c2218dda9f2f3cbc1788f89834205fa6adc2631ab53da617882f300de3cfa7adc06d00de0bca79fc29d053e) (ReplayFast.packedGroup 6 0x3b444f451f186561b3a8f7ce611f2947b610b89e4a3d706840d589e30256277a8f4cdc313d944262db820c9cc339844ef80b313d60afc56b4e618166354c1558e6123ba04ac02e89fd13c606740d181d71f963e044fc91090b3627c488e83fd23cf1c5c3b7836aa3c30ffc4fe4e6181663f2c8f389fb0b6227f48f091e713f616c44fe85b713e20ffc6a989f113fa166c0c382ab02361c5c3b7836b06da016c00680110daa098412d8e6113d9479e05080b30432479614489e8a3c727dc7d08137033e278a8eed1dd025647864ef81ab13da06b45d051df8a0e11da8eec9e3034227b40d18ba0a3b708644f451d98556082a730ce6113cd475e129826113d227f406d84091bfd47564f582bf1b41474e06b8e1ea3a30fbc8e7c31b073947361f887851afe40c28e5c6c113f920f60cb82af0016360c3698733001e080a005c009001620f28e4c24d04ca099c4f289ed03a20abc10187131bad31263268c48a38f27f405b80a307ea0ffc20089f513e227e41b78575143e147421c51c58ee61c9c37f875705560afc1828e4713be0b7c4f0812b0daa2a8406e91b6a387062c0c689df059627b28dfc0db13ea0fc41f991bf13e14706095812313bd46fe24a89f89b970fcc6e551bd843227ea8ddcd7913d546e616f91b782b2053a8dac18d04a61dca8d5c06704b2360a701c25104ae27a470189e6a09b27ac15f89e49ef7381c7bd503f93d60afc4ef4fed8c9227f27e6c0a3014a1922799c0cf0c9e10aa3ddc21513ca075c06787bb1afe1e8c1ff8f330b363f5c7e589e704e23f344f6819713be083c7d3c2bf13d53cce1bf8e8787fe0daa730d1531b870ae44f54d9b8556279c6cd89e09b1b35fc1b54bc39786278c71980ed13c2064c4f690851ec92f0e0c48b4113c12e8e24a8ba18d8227e252fc2431c3916b62d68a5e96b30de41bf8c7c966b3514506c04b022125b64be84a912d927464e88a0c96672484180893a9663121c23e866e965f12342498d4c96572dcc55fc12f158d2ac648f83011271292e0978135026e292a550c0c51b192a1e347849c94fb3e9c5504a6994d22ac41db89f494d30eec1d989f29467037c36a4a2b809e0d6a511c0bd1b85286681b8782940f03241c8842b1bbe017a4ffcdaf0851211e6b39045108b00441b2484385ea069c17748318aa63792417c82f042e0864511482f945628ca411cad3209a2d62409d03f10260854543482181e6053a40ec20d05b11e363c681d289ab0f2c26a9168900b110c72a40219b46201440e802090232044534481d8be2210a402c5ed004300840168029003200ac402902e902f1aec7994805900a2862409c217043229f2402c6311d311b5e333866b0b8d07265b4812b15d901862e98383102500862e988450042018434480a9013a01ac03782db0512211c355406180421a2405580a9013a01c400c806f0056174c14182db0d56424c0fb86b9041a3a6c40240219c1602a40538021015602747f685d300c21a1c0e48e87106107262e98e6114923f6c05480a706260084055809d1fda01c4014801900da166c2f286d709ca13fc28281c9103a208c40b811113fd1b5e2258e6080c301c403691ab0042029c055809d01523fb410b8b3500e201bc036806116562e84267882e80c3008405380ab013a02a47f68217166a3f6c0368313157e01c4035806110422ccc5988a07165e0fe41c180bd04b21b5c89248218152029c1898219042e0084055809d1fda20841448ba6966b02a4053831300de01b45d18bc310422cd28d8c0a9014e46c2422cda3108946ce3778f9f9afe4492750c6331f3d2066037806d1d41205e40c85e5102d46c6705831090430b8441051af82ba06e28d6c46d06b1398605580a721c214a2423c6b90495211642388449c1701bc0368e608fcb1f947058bc6908f17a442351ab8896139a8accf5d1dae0f9a751c6330b312bf6018845115fa456426f49479196306c46448b992d613dc46048b79172251c27b88b6917313c427588b892eb3a8c27b84f112e9089e8d482271f3142e622283471ede155485c51a9806a05347b451a7868e0e9477e51a589ea13f445c51a38ade00c4115829f1e4a3a2417a840f029a0eba8d0d0cf00961a0a8cfc2fd09ee1eb28c8d15323213e4e3108f92a33b1d943c84e0f9c1e44923aec7650eb9466e1eb8ac0a333030c89283b51e31465e0cb90caa32b032488351938d1a0b628c8c6032115463e31885750c2d1a0e115822f03ed169634185a4a31b039c5ad4909921242228c5cafd0f6e137a7a2cf4518050b1633785d11a9a0b12736c01d1cd90b1613882c5041543fe286834d08e143de87b803495b3105487f46dd87522b62159c3010cfa178c15986dd1b3d462631385eb14c1436e0d490daa30f112c86342b384020aca8c2c9011836240a0ddc53103754166063824f01351d8628a905881ff037c0c580fe86870c6c1ce87610685460e0238f54a303367428384c122fb01342384b1f86020a341714a0b8cfa2c7a4e8d17d13a2282a270c0e701d613828bfc50f08ed45f60b08a0aa2f724f41808922a2f30cec0584b258aba03642b04a1b8cea13ec3d64a0f941e057c0ad8a1a941f283c0b08b2494f33a1c3244a6993ee29a40ae8a7894cb29940ae8a729417285c0ad8a0a93a3057c59049cf93a2273a7cdcf9b0ca927462f185ed0be2)))) (q (q (q (ReplayFast.packedGroup 6 0x32415789ed13d6359c7b281198256278a002c05913be026406e800507da1044205840513f227cc4fa819900d203243694005800a27a40188373042a27942db91bc800b00144fa803106e6008c014812d13aa036c3e68d930df6471a002c03106e6166c02c809901922f0c4fc848113ee349c08c8fa1072227a438a8d1710ce1cdc37389e500be00141014d27978627e424080590232345c7d086e717463e525e1c0c900620dcc2cd844f00b2277c04c80dd03320fcc3698065001627844f280f30b892e8e0639107043227bc89689fa90cf00bc09689d504ca219a08cc05913be03742408fa10231275602c89df01ba00c44ea826504ce098c4f289ed13ce0dcc2cd85250e271c4c42749d580b2277c04c80dd0062008c014812d01721f3405d80d713ea278c095818b022a1b5468b806500021b9c4f0805f01e603d41c98d1313f5219e90189fd0b860832330c265063f00bc8ec42f78da60ab6155820e80b30ab402c89fd01e309cc4f282691515016618f82ad01da278403280f101de026433089e904ca27944ea8059042e27ec17b85b313e10bde1ff8dcd019203144fa904513c501664ea82ad0cc227a413289e501da278413389ed04c6279c17080ef05ee0c7c0328099241a37345d189f10b4601644334ba3855a19844f480ed04ce27b40778d271741275607689e1055a19844f4826713da098c4f382e104ca27940e880990fd7361c1114661842a279401780ef01e208644fd89eb057e083c2da9160863f0ab405b80ed13c2008c01481890326278c4f68b8704e23c02156c029004604b418f80b9055a27b44f582bb21090c8615d8bc2863f029487789e5042a4792156c0ed13c2019404c8193055a0ac418f83ed08261054207870113e227e44f98779099e1faa18fc2ad21de279407880ef063e16b48fc431f8c920ab2158c023005204b405d80c9017210244fa42ad804600a409689fd055a02ec06480b913ea101c5d042ad93fa03b44f0819321de2794032809913aa483c90686ff1b061cdc6bf8ba313e2168c5cd836d00260c8418f820305620ab44f586610f9e0e041c1805d0d2627dc4fd86a7113d483e34580f101de15d4337520d81de03b420083ff13f2349c4f850ef9f4e43ba2e2c5bd0b8a19ba905c9f501b6476a855c02f0419026604c920b23d20a6c130825913fa279c30790aaa417026412690ef805e082a701cbcd13bd0e862dd90ee8133279412b89e704ba27b490582eb006200a4011801b1e7e097c4fe802f0c1e02644fc844f18e6125c07b409993ca095c4f3825f13fa18444f9825d13da482c17589e105be09444f480290742008c5c389e31c0627d404c809501ba14c42678bc70e461d6428d520b93ca04b412e89ed04ae3ca44f343a193ca09744f6824d025a0c4412f89fd081e27cc20989f1063a10544fc825713ce09744f6809901ba0b7c17589e1099e2f1c39187790741380e12f89fd025a1024701520983362f0c15d89ec96a7085c5a941e383c6077c0198373240f102c30e4dcb831e372a902c5fb139e27ea748c2991d223afa901c3f507fe0fec4fa89f113e601c43e644cd832e04ac90184cd0dc21c346ea44cd8192017c1bf8393072227c44fd89f7099a2cc2901c197019200040038003022a1c5c3888fd30ede166c3df89f10b8627f4900c3f504c2360a15bc9ed033606344fc89e301ae27b40cb89df03262784076818d13c604b45e182b703960bbc28e8cbea3ff0ffc2d18366a3f733b44f150e3853603c487151ef884e0ec467391eb8996146a8f1c27523bb04b41894d9384d2364a6dcc31907fe0ddc2cd83670ede1ba401e910513c636e44f29045151536e601e831907fe0ddc2cd83670ede1ba46bf84a51b7227a4063805f1f4235e415f89ed22a62f0c8d589e69b730ddc01e91051b72278a882c0c5026e017a822c0db1da704b47694e838b360daa730c25b04412d4e7e989e4940341141b247e98e6e213a096c12d23de27d406487e913e239844f280b507220e1c1c989f713de27ec66e84810b3616bc24489f913fa277c8f891dd04be20f488289ed034e2782096d1ef13ea28041f989f90fd227c4096848113ed04b673089e523de27d450083f313f206bc4f681ad13be0abc0d189e303523e040648533025a36ca500cb5313c647bc4fa80c91cc227947418065000200244f081a5034e277c4f6812b14023bda741ce6113ca47e45a989e323de27d406487e913e239844f280b523f627f42d78cdd13de478c12e825713da279c0d791eb0c2227e48838a690a623a0a8fec789084d478e05a87e913e247ec4fe85af19ba27bc8f789f50192061c6c186e5220e27ac6e491e2a3f747bc4fa80c90fd227c473089e5030e477412f8d830dca441c02f89ef006e000c19185951c2e0d5c82f8d670912277a5a9d1ef13ea032473089e5030e067c0ce81a113be27847c089ed00ca097415786d5042a47744f48b5313f9286650c8426a3f3085c4fd51f780ce01a44f3861113e53fb602f800706cd1fa673089e50fd2277c0d589ed04ba061c0d289e100ca47bc4fa819f13c603341bf83f11b0635fc05a80b31fd947d61ba8e949fdb0dac5cd859b1fd91fa68f789f50fd2278c8f9c3f1019a3c123f4d1ef13ea0fc473089e5033a06844f089ed01921fa28f8c3fd13e210041fc89fd23e227ca8f7c0b323de) (ReplayFast.packedGroup 6 0x99422c900c863f120420889e9092a2cbc4ef8fa117461b84386820f041a0aac138811b032e27b202cc9eb0a4a27a412c8067099a031415582bf063e277c4fa874901b6099409683ed240637fc02c89fc8a4b096403384cd238603141558053000a04b410c89eb13f60afc8e281d713be0fb4292871300be184c4f7804f0cc11c4e1f68053000a00dc01e89ef0cc32b4489689f307ee27c2292c6e10a4a1d54182c2df0609184e1bc838b23e227c44fb848113f11496002812d0dc21b9c3aa872d1c8e2a848db89e0899b04ac81f445988b22a0222fcec113f1116606b89e301b627d4220c9eb063f0aac15f82b9056a277c26689ec859b0ffc12a80c7059a279c0338f9505ef27dc1c08d79146a27b415f89df1f42065c42342cd9fae3e52158c9e7031a46aa156c12308fe122c8524143855a050c4f489fb08123e5405185b10c910ab60a189e913f610240968f9504e616c4806421386461b3a0a1c2691da103d621a8509087103c601080c713d203244fa812d01e21f3406289e301763b2c6c584a081e3031c4ea4099831e3f12011c0db1b25002e0058023208627a2005c059025a002c1348e1a80b300140158019005a01c401089f313f60fdc4f885af205d008e0298f948017278c4f4800b0256024c04b83ed042a279401189ed00b20aac04c852b0a8636cc0de89f70c92000c39585c30b621b944f891672209026615589e30016025c1f6812d0a5202644f08dd50e2a1d5c72389e70c1e402415a89ea80b3002c56b402393c608544f2800b00b2008c04cc5e113e60fdc4f885c3165e0832011c12d00163e044f0802305be370c18a405982260fb40968543085a3a342e185c113e20fdc4f99187093d008e04b888d099611643e3400b84e63e52002c12d0052008c018800513e2050c4f0800b07da0ffc1fe83f707e227f44fc89f313ea136c1d785e101e210b2005c00b13f20264109814313c200144f8805913be008c07a89e91c4227d41568f0513c50ab604c80f519da27a207ac0f51f29026607a89e5000a27c402c89df01320ac415689fd0b4620f45e189ec856302dc07a89e5001627e400289f100b2277c06e808f0192031c4fa89e910ce09a4131811d13fa279c38a85a30fd10ab607a89e500b2277c04c80dd04ea09bc4f689e7032e0abc70840f5859a166c02c89df055a09944f480c7013209ac4f3806704e227b40cb8d831afe050c4f080f501e600144f8836b0d160e0c15842cd855a09ac4f38067013209944f480c700b2277c13889ed032e037401782f6855b0ab400289f100b2277c06e802f06fe42ac2cd836b0ed6345c10582ab0a4a47a2158c66f0b5627ea156c00b13f2084c02c89df004600a44fa8e1913c6062c095800b13f2050c4f0800513e201644ef809901ba359c37b806906f227cc4f784db19b1084e0118029025a02ec06480b9080e27d2005c02f00162794158827123b2002c4f282b104e201644ef8199000a27c40a189e101ea03cc04c80dd005e447438b876f055a1b4c0338069001a279c4f9836d0b36084c30982cd0cdd0ab601782ac8563002c4f2802f05620c7c06389e904ca0ab6156859b04190c7e4f680dd00b2277c158819901321b4c8fb91ca8563002c4f282ab00b20014289814313c203d40178441041d002e02c89df00160abc22f89ec801708544f4800513e20ac44fe85a3063e01644ef819901320374156800b0da5117e10a89e9000a27c415889fd0b460c7c0968840863f01644ef80dd04c6099c4f389ed055e1c4c88e42b1a3ee08544f48269056201644ef81990132037436982ab055e478c4f64143863e050c4f4431f863e27f402c89df00ca00144f88099004600a409682690562117c05c80d701b6278c4fa812b07e220ca22fc31f13fa01644ef819100ca00144f8809907da103c204870113e627d43b7831d06fe0d920a1c1431f290c7e0a189e515160c7c00289f1028627942d1805913be098c8e489e6863f00144f8814313ca168c02c89df01ba008c014812d063e117c05d80c9055a02e44fa82af080e100c4f689f913e6397c3f2445f80b2277c0a189e508be0abc4f6831f23b9117e002873713e10c7e00289f107fe050c4f285a300b2277c0c880650132037415586d3055b00144f8805913be03740118029025a02ec06480b913ea101c20189f9179a27ca0a1c02f02860ab4063845f13d10ab609c8143063e00bc1568660863f00144f88059005e0ffc4fe827304260a6c22780f6828700bc0a182711b86082a0a1c1430192031c4fa89e904ca3b420a1c9ed063e27ec2d585b1028600144f889fd0e6f0ffc330c05913be01940c880dd01321b4a0a1c00513e227f41ff805913be0644032809901ba00c401782ab0cc227a4063820b22a6373405b89e70e360b840a184cb143d0c7e09c800513e201640118029025a174c39b8273063e0fb41f8920b01710c7e02c80050272174c39b82730562277c0c880650132026c68b831f1bad1cde87a86d70b8e19a407b400580b2277c002873713ca0abc4f682ab025a0c4c5e1c26715151cde39b8005055600bc2db8da723b627ea433c05913be008c014812d10cd1cde018873706e527564f4826523d9219e74e80db13da37fc15789e48e6f0014155805913be026406e802f016e02941f684110816101410989f913e627d44f2819900d2)) (q (ReplayFast.packedGroup 6 0x85c0f189fa801303d44f480091b4103d6004821501ea075c4f240f580b2028c10a820b13c900264f68059013e001407a89e50406019c03489e713e6077c004913b13dd0026101800900020aac01b89df032e016405d811513d2036c06b89f513c60e1c0958fd500bd0456101806513c201a44f9806713ce0024155803713be065c02c8005025a09ac7c889e3025604546da871502b21d5c182426b84d61d9402c80a3043227ec7eb902b056d09ae1c38059014a1e0410c89fb1fae27ac2d885ab0d1a0ad44fe866f226213741d890c684070aac01b89df032e016405d80a30ee6360c3938d7f0e220ac4101826b13d227bc10c89fb20563f2c15bc9f10b36184a158c03713be065c02c80bb000a04b44fa8f9101b6278c4f48ddd1db227848dc8aa084d7016404f809d000a27ac15a82c1040b075c7bd420380b2035c3e640f5855600dc4ef89ed032e016405d80a501ea085c10a89fb13d2036c4fa81e383c21dcc6c186d50dc21ccc001800f220e017c10189ef06fe166c66e89f083c3016406d89f5006e277c05d80670012279c08a87fd1a2e27bc373910681eb00dc4ef80590256278c06b8a8a806f016405d8005025a03d406d80d713ea278c01b876504d607848e08137099a27ac4fb89e5057612244f689f1031a09741bf8a2e83c3078c4f281e104d600dc02c80f501ae278c05d89eb057627b40c6825d0ee6019c10289e684d701648df80f4840b03d40fec23b0509078e7d381e181ea01640f189e508b21a2c0f041e380b203d406b89e303c627c424a89f9031e036c4fa83f3091227dc2998391101200dc05d8929107207f43b941e3806e1d9402c80f501ae278c06d89f5017600141bf83f1173644944fe89f30c22279c12b86f7031e117a0f0c0370eca016407a80db13ea028c22c859b1b5a12444f891bf1f1900de02c80f5006e279422c868b03c227dc23f8d4d1b4e00dc82641e180b203d401b89e508b21a2c37080d713c6036c4fa80bb013e02740028137220e27bc6d081d705923dea01bc7910dc2016407a80d713c6036c4fa80bb042e27ec4f581e113ee0e4409b8533220a441c25d803713de11543fe859513ce385c12b89f107e21bdc19082b683c3001409686a7055a162c2ba920481eb27a47ca8005025a3e9c09140f188061f5202cc0f11f2a03c407a824d04e627f402c89f507ea19340f089f10f76149407880c701ea093413989fd04d6279c02c89f503c227c410c89fb07ea019c4f58dc905ed078602c89f501ea09cc4fe80b703c244b42db89ef1eba0d0c4f941e1a37a03c202cc0f1237a01644f885b71dae0cbc51a8f1d03c227aa02cc0f500b2078c0548053000a27ac0eb8a350582050a02cc1e3146a078c07a827313fa09ac4f3827113da02dc078805913c627ac16686a70aae158c21941e381ea09cc4fe826b13ce019c13889ed049a02dc054805301e216d42d58205056227cc3ea89ef0632078a158c9fd13ce019c18e81e38b360ffc0638005025a27ac0a189ef06f236e41b389f71afe0ab46c1819713bd050e1508f7a81eb014c07880c7025a03d44fa8d7b13e601a40f189f107ee0c7410c814313d627f47e58d7915ae0afc12a859b13da277c0cb8d6883c703d44fa8053025a101405c802d004227ec2db8ed681eb03c48de80f101ea27c41f88fcb0b3616c44fe82550c9a1eec32140f58b6e078c2db812d08264032078c9e901e227ec15880f513ca16dc7e940f581ea27d44f482b100aa04b43aa866107ea0fbc4fe89f304d201c405c466193d2198470a89fc8cc327a43a4871313ce095c07a89f501921f940338d830e66213c37f874303a219841338223060227b23f2c71313d627a474f82b68eab1c4c4f381d104ae27ac07a89f5019227a415880b707da104420989f913fa1984904819913bd198603386ff0e86198207ac9e901e227ec1588405087203d45c79133050a3d340f8860285631fa43f2875513e220f44f987d513de0de44f880f10eaa1f9441e89f30faa27bc18c814313fa0ffc3a483671afe3b6c420828913da278c13180c50561210676987e4907b27c407887e5028627f41ff87550e920c7441e80c513c621041b387671b0e0a2414282630466279c0e88e6090830e0421c855713ed20f603480f10fca050c4fe825f13e20ffc76d8289050a27ac1318233056e279c37f81d11c191fa66d589e48fcb27c44fa83f106fe03243aa87490fca279c14489eb04ce27b415b8d8d23551f9609686fba0861bea3e6c44113c51d263a489e50b3638544fe85a313e23d743e689f5171e337c202828501ea3bf23e6c0f113f638544fe874913ca168c4f8859b1eba27cc1a189ef19ba1d5605b82888687105c1fd803d070e29a41a1857f0bf91d262cd8fd281e303c42cd8b52823309a472940f181e2014c8f640f1804200140968119042e27944f58dff04ca36840eb82c1057e35e41f682b501e23dec4f7874913e23c1c26691fa8e9327b44fe8411174117066a6820c82330084096826901722d4c0968021004627d420789f3082627c46f8876f0dd210544fc8393019209a410b89e50b821d248ea805f13be33b408c4749800a000c01e89ef1b42075c7bd82ab0592380a39bc2731f951c4e60889e88cc30a1c1198e60860b0c140a7461387e20dd472b45258b36190a0f1c1e322110c7e0968411063e) (ReplayFast.packedGroup 6 0x3b42490c9210c4e2462710c32321812a962548aa49c37428c01a857d2015386600c917499c3030c67044d38a2a134a70accd90c29384638691029c1b103c1d748cf896212e44674e038cd619a4700c11f01ed37fe45984f1126d2c962b0819f164937963238f0e9b8b371439544d3827613c42694ddd809e165470b4dd59b8622ca6e4c065099e0fe48324dc58e222e826e1c301115533861da8ce09a4b110c7b74ce187de3492592cb2503861582569c5a919b929ee2218ce11edd250e07b874a916b250c27b88b4935f02fc03d499594f6049c569449b8896126a45cc8b909f613cc4624991932a26bc4c884b5110926566e18995095621ea6e1c4a7095e221a24dc49b09bd2bb65488b69024a2bb212cc25d04b22e7224dc44b1ed63bfc24d4db9a182127a6dac4851dfe3daa6d9c0f302a92e8e0c48ba29607189c5814a8b81b22a2a41cc18910711d5601e875495fb062c6ea43a5874a2bf26d5c06720b1369e1fa91308e43064c3904d9b842a3f0a588c3f71621364e1d991d096a7141c5a94d8f87e247d2698c6371a61356e11e8d5a9a7f08fc69f4d8d81b63ae26bcc19f1b1535be28690769ad302f48ae4d6584ce42526afc129225535360ad9122838314040e045b582ee16d2330c16d0cc1352e3168eba9a8f110c8c04157834a055a6a0c0d52335349e0168f0c994f0a3c81d45498d1e15221e9c1d907a507561ba81d4993f037c6b2483387fa20ca509c62b14251fd631287f4982b15c47884beb89da3f7214cc2991d7d27ce20289f2955f2abc8654ae58c2a186c2098ae4979b0344560436181a20d825e1c04b1a812e8e05f91ae974306448b84b9b846a45ca5acc049064a0f341ab4841834e09b2379c6f307022d623d4d049188912de27a833f09523d1221dc4b70876352a3d3c4b310821e9c3d487af0fa6327c8014471898611c46a74b8f8d0e130c35444d989b2127a5a9c4c708e52cbe7d28694965718ec7024b0389f2380207dc67501f52bce3388c14954312b47fe45a58ad61692545c409025927be4f78f6e950311147208e6a846f189411b4a2f964a10d42ae49fd8d16127a4fdcd7d0245116613f845893f3461c33749f78c36185413786488f831f0432849f580ce35ba4f9c5571bc927c602691ac93df15747dd856093db15b472a49eb893e039484449e985aa0b5c13885c093cf2d3c0958ad493cb2e741708bae93c7454c78f82f504e227860d383128d63131c358453f888e112466a447188863ce4238804d06ae00c419483230932127c0d681230a7e402a4efc3f108512756020834122aa01e2494c5690cae3f8c30b4867840619a48a7484189ea3ab2029c275035e219c5a88311052e0614347884100a2014c49448419d1a21045a881af04ea0c4434782970aca19bc4338275035e06040368b51062205140c2829720da1a3c24789d5021200d24eac20712530a9c16b488d831606e2433c5050a162232420c1af04ea1054680826d00da3a92099c1331cf120f60998e64907304c48784809888a0ea48c584768ffb16c48a644d39a8e1fcc3a8879709a60b923f4c8a305f222ca3f2c2fd11f9015602a90ac8fab281458147cd818600e478c8df08f77028c75a47b1821204143a54779809a3a3a3b8c3fd0a5e0d948ce84ba81271d9c37183650126017a3abc403075d1d561c591211b1e44123a4c1331cf2357c732470581c21c12399c3f91e351c8e02580470305087e0e88eb7043d1c560758ca68e27101425046ff851e3de483c46f781ce054236ac0451b8919860738613833a05422dac0d10b030114044452588a6114466a44dda14e19ba266c62f20ad117e019823104de160222cc5e90c4a18ec3d88aaa88830d3c23443bf8d760faa1cdc28f21890d9e27e86230da10d0e61b8beb05c22cf207dc4fb01f63cb2190c071081a3eca18fcaf1024e2a52182c29721d10bde5f78616859b18dc21a420580a60812164caf316550b0622190fe856f0bf431583be84730bf4315807509fa08e215ac63922310ac619a858684d7006c0828fe684a318c4115861a84070ea475e41fd9c16469c0f781e90069078e35d86b907c20fa406a808683c318dc7f241df87e6066c3b9412d84ea3eda08ac0e7225d03d6430830110c9027e1f980c3076a133c0a087230e3e1de4378839b000e01e202cc6bb030900de0668ece8017099414140098c5e3c3a002c00500122794128825713d207f44f340098012278c0028059013a04b48dd89ed04a6475c4f489f508823682004c05901ae27a4002825313da094404f40058012001400589f100b20294051812d01b6480c4fa89fd006e279410b89fb0b5e33a2004c00500123c0201bc00b13e20fcc1fa89f913fa170c18f400b806e277c02c83f107fe0ff44fa8f9113fa002c4fc400983ae0164051820d001227a410c89fb205616c48f089f080130164051812d01b6480c4fa89fd07e2170c4f840058012001404fd1bb13c90016004803713be016405d8215042e27a44fd89eb01b6035c4fa89e30256062c04f87730dc200140018d66813f00dc4ef805901ae278c0c5812b00ce01946cd81e0800b016405d80a5013e0274002910700be27bc1c8837f0b2a013c4fb89f11c2e1a9c66e832305ba428c3b84009806e277c02c80bb014a27b40cb80f513d2036c06b89f513c604ac00489e5055e))) (q (q (ReplayFast.packedGroup 6 0x3b3e16e90ce980722f417e88f68f6b0bec45e46599dda138a058c4f9067e12dc32b86590f6a02c2581cb0318053b2e10e86169d7f256c2f3895c98f70be447b4b45991631ec2678b449d73105471549a78c5e0ea410186190aea3a324d0cf310dba19a428183a9040645ac271442f934210bc4d34eb7904e280c8a080349d6b19bc651c82719450ad610e82b49d5b43ac0c24ea7833a05b40e14ea5868e1d3272fc2eb02a537de41381092151379618c83408a7308042ef85389b8309fc7cd4b8b86f22e2a6d9c5011e852a368288a8c949b04d40978a4c9b5f2b140978b64905f2d340b0882e9b4b0a447b14d8187e20d926bbc4cb075d359626581409ac714748024d61811e017a697cd63174112de31384b698b3063c0dc4c55821a3fac8bf4c4f8d063c7a2b5c56b1ffd3126278913c85e713343348f3085db08ac79b82f30cd60a5c0d78def1e49079e33782ed03cd3066403911119351b5e33586670cda173481e86d6972f013c77844798a1e11e2522c6231fe115ce2b98c7294030ed43de49bd80da30624d2cb97148a3c5455a47ff937a17b43ff85f5134926f64de9177135926f62f487fe908f102c8c3411b937a046a006c847001a2802182c4db060a0bbc65f4bf7a3ce045a5f4c3ef076a109c6d7807a9673141c23c4b259e3a43da419c06510652c4e1ff8d80878b0f14846434588ae010c1a24ae782b22d6a2b3c24b0d72159a502c66f1407114c2288034928719a44a147d5940a1f5450183bb1625117622e8766946f0fd4326842a937b0ffc8f347759da202dc3ba49b389fe1b2422586870a3a2c9424e455d8d9213142ae49978ade20866f289f687bb0f7456047e384a2103c79247218456389a1d2c6711b490c7e0a6845301ed087e0378ae6841701946fb4103834e0ba44104101932e26cc19e89bc815b028405a843880a3112c24e401787ea312200ac30d1e7e3d8a005ca950202433c0058eff167203840328d4505523f6c14a801717ee36247d78da1146e2fa45db81d1002a378c0914015807e0a54028823303de429c18b80150dde2de4081401785520a540058d45002e30c40d58122802f0aa414a8d45152a0404867800b1dfe2ce400b83a5146e057c3908be922a23eb200bc2a9052a351408090cf00163bfc59c8a95002e048c0cf87e316e1002e08090cf15e23154005806b01a231645fb8d450552011c1d28ded0cd6076c119823f049202b45f48b39063e313c10f8bb7041609cc30b4c59801604046c4400b952a28dc01f8c5515e2037c08090cf001608cc1548295226a2ce40af8d2f17ee030462c4d2f98aa0404867800b05520a5489a8b391a8a08cc578823b1b420c7c5f48bb71aca087c618400b952a28dc01f8c5515e2037c08090cf1a5e2fdc06b800b176e0c7c6b28c311dee1c3c6ae80fd02be2ce40ce8db29a5f2a5451b803f15e2433c6b081d9160e3eb46978bb7016630c41578dc11672057c18f80df1cd235da6e0c1011b673bec1544d61946e2a5462a8101219e2fa46b0815f167244d407982a89ac308d40608a95007e2bc406f8c5980ee1bbc383831f01f90e960808047074a021a62aca9515e22dc40928101219e35141548c59146e01ac02383a51b1202245fb80ad01962ce40ad803b18aa313e10a8c4f186131660c5812501be0cde01f8161017e3582107c20f02f904060808b711a8a056454a803b026203143668c3118aa0cdc5784c55831a037c6b049f582fa061428290cc8d9b433c6a2830c874b028c0698bf71a8a0aa433686671b5a08545db40ad904236cc0568503074a429a1cfcd19174104060808d45066f2d044fa4101952a00ec6a28159219e2bc418f80df020203f459c87030e1a1c6419b8bb71b820854618839f17ed0cde6aa915318623a9c5f44101952a00ec0ac80df01fa1c2437387070dde1c0c15486670cda3514867806d02de28dc03180bd1ad201dc03c8233020231545fb8c3b1f5e368419b8be90d9a2eda627cd55176d27d615482951a8a2a544fa8d45219e3f6c0288a9516720384032803b05520a540ed815901fa1c0c62780bb017a031c51b8bf7008e090c0058faf006a2edc5f483170d99313e54a803b02b22ce407080fd0e121b9c6a28fdb0552017c00b8c4f18a6315461d83790912311262ac1db009e01540fb8c450b2a0e0c62b4c4f871631640278c3a841f40cc0ab410181be030401f80fd0e061c1c38686ef00ee08d45f48b0722c62edc77b8c30802f005c15481ef1a8a433c7ed90a7062e0a5410781e9020211540f88a950076397c622837918762b441a98c4f0762078477f8b3902062a54070815b1d8203f462a87030eb61cca72fcc590912314a62cc3810716311402a8c3a841f083c54a49f58262040a080ca950202083e098831f0207048c0cf8b70820300ec10781030202056406f80e115e23bfc59c420f846600ec38386ef13ea2dc41078a37017a01dc0ac815f226a2ce2107c233041d27d638386ef04662de451b820f847e090c5f48bf700ae017410c821518ae2edc6aa87fd041e30c462c85b7188a0e041ff8c5313ea066c0cb8c55090a2bc24fac0c7049e36ac4fa8709001e040272bc067049e360a3bac0db08711066588877522490f861f3841907c13956207902299830ea4004465f8d9e1852172c7510f2e0b9432f8cc09ca706a40a94e47a1a6) (ReplayFast.packedGroup 6 0x13b446150e789e225e286fc2f510861bda86cc34919a940ae81588fca18f0a4c15450c58972220a7ccc50f021a3e625cbd0ad172d42e60da88fca16f15b440250b584fe2ff2856cc551e560d2c78350ab898231727b4c1451ed20052854cd5522a63c7a853c21517e12d5e5ab8ad103c12e5e0868b9718a924263338908a14b23e417c8932a1471eec59f508d819a03fa7e9cab702622e625f3cbe712f93c5605b8f149d8b02f476242938cda0a4a092c69102493b4e7058ed28cc7198c7e944a98d223e42058c4a9016128de0678a36936713144d94a7b898229ea3d3c5eb0f4d2e6e05e8b9a9d2f033474b41bb819a06ea29fcf2b0a7d112679584489cbf069c72f43498ae20d226b7c4471add11c63438470856f13f415b41fd8a0607f200bc255002d3c560558f149d8b0104762507b832a451a653c669194d3aee3198eba8f9b0ed43e64705826a1c12404c503101141e606591b4806f063c01b409f832a027a74bc3f11d2d06ee0c781ba844f3d6c1134f199eb63c6283bc8fb05f224d282cc84b05fa215a82bc8ab05fa23aa828c91505f622aa826c84b05f62192825c8c505f624e2822c8fb05fa2302821c8bf05fa23e281fc93305f622fa819c68b0cd640cc782503d824e03d281dc04d06b5221619e833b11093d0e3378e0708ce4402449c4431b3a351c0838f42897312b425c88929633049c58c503386de1742817ce2908963d0a742c2a71d0a161a809c0551e85282621c83e280fb01f4013444180620dbc809429385263ed42208f0491c71bec177453f821a14fc8bf428b84860a2a46ec8dd11c526d617d8a0891c726d427e88e29bdf069c6f743139e3e210c18949b18d220b720a5c14b1362138c33690da9363052c27248db91b626c44704ffd9ffa231a18fc8c905fa240214fc29f063d40ae17c8938a027113484449098cda24226fbcdf71e0a0aa2806c1af035612826f3cde709f613e445f48db89f613e446d5007855236545064cb9a02632e2224c50f021a437c239844919a9401631b8eaa8ae715b434584430982351c692834b0ae531161c983831889400e88787f29ffb0bf447f4f5592060be449f48dd89f613e446e41859f6e3d540c246d78dae0dbc7824ea38b1e3ff21a4c3491d45400684b81109f6f011c025818486130d2c1844eaf869a3a8a2f1c9670c56240a1a8c3510bc526a62b6839a9003028c75745e38bea1a4440085e313510d467db856d00420e6a184c56d06a20c2223bc5d321e600842cc86690cc611da7ffcfeb0ade428217bcfd705ed3ff6231866e9c9b069c7264ff181ca33527f5ccd50ae20e6a3f4c7e905f60bf44784fe58066007c0fb49b189fa26c27f1c4450cdd3f0e7e18034861332cc7964307860e0c2405c4d27803e349a7eed05305513ed60878fb49fab37dc0c24fd38cd216f42514fbb9a8e3eea7e1d17d08e53eee1ab8d2488ef2f0c23b4fb78d221ffa46cc51d11b13ed6083803491cf13ec27688e69e8b081c8764f2784a6077a501ca030dfd28f62268f429217145451e890a9d9f039c08841e3874e078a75fc2ff125133062ba880494370eb412841259d9e3e444ab8ebf12b6188445e8e0b0ce2367c3e88125180623dc5798a1b233e13a427e84f112a225544a789531c82330417f8f1f106e18bc11790b91e4d33066cf87cf197a381460d8cc0824b44346cf87cf197a381460d8639222e256207fc12501fd3b3e7c882910a4e3b3c0868957122e19f44ad8f93066a3d148bf4ecf9f22245c33e895312a23b3c07c869710d13b4e14881ef1e6e051476942e58522149a09dc2fb060243f428a813b05ca1fca7d9c1ef006927be221850713dd3e9e2608d2493df367426089ee89a70bec26940518a3a01427d2c3ad0c293dae2828f6a9f4314548254a09827613c45044f999e8a11ca7cac6cb19a5365e10e8928998318e466048678ea2365c58f8139043a219a660c94f198225627c8cb7d061a1ffc30182dd186d1916322864701712df648b830112612bee57d812b16f93e362218f429f1303dc22080349f0307bc0f480348f6b1ed449845a78b4e402a7bdc0a5016a070a756c4cf0831203e756818288f3043423c880f009e401a7bcc10d219d31ee63d89309e5f2d047974f45821a3d127b4c1a71f113d163369066904f36540a8421f904e087a4dec827137928164138a049407209c5014943904e250a592c827164915ce41385729c37209c70d4bc3904e2f0a00ac82700292b964138ae48a7f209c29f4a8b904e2a2a420c8271081149641385248643209c1904715904e1c523a5c8270e953d0e413907a8f63209c3d844dd904e137237fc8270dfd07f641381fc9af7209c6bd4f3f904e3dea0a1c82702853ce6413913a8047209c011412d904e04b2113c827044d3cb641390b69e4f209c8d44f1b904e3c9a639c82718e53c664138f989e2b209c89b4ad9904e2b62788c82721cd2b464138ad0994f209c6534f0d904e4362783c82721690e6e413839a9e0b209c853442d904e10b2780c82721453bf64138f3e9def209c7b44eeb904e3baa776c8272001349e4138d269db7209c7da426d904e09b25c3c827170d2cfe4138b3e837f209c0df4d01904e340274ec8271d3933564138cd499af209c66b40b9904e02e201ac827006932ce4138cb29973209c65c4ed9867e21ea769cca31e49)) (q (ReplayFast.packedGroup 6 0x339a448c62715e5222619d899c9103222444883391101221644289b6914f3bd47ae88d8914b229c27c84fb1149313e0f88c4e8b4b17642d24b019b462c02484c28f1211265e3168996922315ec4884447888e3a926b7cd6f1f1128f60168a3c9b9306546e44479819a372a224c44908f1265e05b89968fc709443f183ae8caf195c1d24e158c7629125f4ca49088a3cb23bfc4f9095a0ce43bf49e9823e27a228fc0c317d10eae312862311f1070628f83ab03810ef652283bd1b6b18e4889477f8ce21eb43e8877f0d2535467bd85210abe102470a48d98d1e13fc6b18db511b1203e05b8d508217143c00d810b101d3a8e24891929ac713fc6b14b27843a44624fbc55716ed19661d484cd0a0609444fb8415016a19624cfcc2f06fe30c21f0c3a9099a27dc7e6840907c112e62d78ce7164d12c686284b90962267a0e9c4ad03a52abe0cc8aae916b469445a4dffa2322c9c11880b720452eae10b8baa984b029c036806b013a30925f7c631226d2e662d49062956f027405482891fb1291e5238b99156e04c45114a2b9c0e28aa1d0c3a117dd263e65d8c9709392416482898e94e71894539482785220bd4421882698fb1c8c7f3426b8a0a051c1354a0583d207bc1508a048517011c1454939a15a112429f82a11d4524d616e8c7d1f31241613f8904896f24cc49a8939096e24ea4a1c66b1285305e0f781e913892cbe5c18975074929ce13f8b2e94cb29cc60b4a0f8456437a44fcc4b06f23102217c89f085d00165078a65000935c61518f429a2b185c30c857b075d2b16819913694db00d438a80e50939220e88d8a6d024e2b1220fc41f11052e2e1a58fb493070114088494d990e01bc6518fa5006923d652489828caf195c68548f391e6188431488f491e723cc312894c90bf24e4279893483c7382c0878fb50c5e078a42ec85d10bd2e0e5c186250c52261a5c1c9030c4223fa490c921163e24ec31389329593189c31488f89307328c7f148cd90f2260c4664a6997060e1c5c542f196823d8c0d582f0938f04dc0978ac88fab29a409387d4934711b44d144df9baa13c448e83011bfd0f1e5568543078e137a4e0c4ff093526ee5bf8131153526de43e8ed91101268e7f78a8c8c0b15f4302485da29a188442e491392320c044994605994618140378c8689cb3aac5b544518a3a3ada1d6c1490a0a11441d684e4914302dc68a460f889a35c222fc57b08be2442302cca30c1e18140548912913f227c45089c691833da4460449b8a3a126a450c339067a270244fc33b067a26da44dc9bb13451756450889f0baa226a75ec6730cea22424c1c1b513053aae1bc8b6c9a1f0a44782845f1a1d342e3398d0a83c70d1c0f18eaa9a1f19ac4888f04967704dc5bb49bf8826481a406c199167513b640684fb09da2142489c57b190e343c3244911874e3af2487c9110c4a188c310890e92232444489862b137d244631386291221217e42f914d8c4a18a444c51479dc6127a8a0c47f05ad44f60f481ef1bed42ee69487148e9f0be43a790ba9fd33fa44cd513b852a048a7ddc4c11f4e0c8c7dd51379d324442504c06b00e202740558a08a26b0a9477150b7854a42da61dc28f200243a461d5133977e2ebc3608bbaa2630eb4782474b8c02427a2e8c68b0e961742897c04f00a9274e2f985e513a52c6658c8ab69a5711b4695512d81c2027a816cf5d205a1862891c2651b5944763188aaca18f339c30a50498b522cc2691c68b1a4627aa7c6c10f1f19296e0279048932b0c8c68d412b932a04c40958a5a9617431c1ca8b0a960315bc3168ae494a3294458051118aea29f2417c82f1025302e2ba8b310b992a7e0f6856d14f9214e100885294fb319451e803494eb3d748168b2694a7408c4fb4a51824e29445294a73870e0dfc6054a6994d229f454f4a5394e60de453a4a51826204ac528837914a5431e585838b07223202654c03106b131f679590c718a92c2e63e8387071a32a24d1c9ad133210844d14b098a1e14441a94883910621ec210887e91172c5c1c38b08910f013c03883251389107e4458895083e221a3fed1530ffa4462580cb0b1601443e1338ee6a21b013c1ab51098c061cfc84f49c59e0a2712883c603213d222e20e8423111532768a9909e989b3b3c17a49c3977204bc56a45a1993a270a2cec59d0b3e1684626459d976616745df50f798ae31041dd8a38a1eb2ecc1bf8bb68b9f173c7c84c878c2e18640388ca298fb321c1c98c7c95b701348004a8d809a0d62542ca85042a2a32542ca85024e2b6a875d0eb16e143c62ca9048a0e72fd41bc8bf2a09341cc1ac4fef8062007c0884de1814602cc0e24cb988623fbc86c4c459bc2071261ec03b0072001260cc0c5037901860308c1896170e1c1bc8b0a8ccb19a43328cb891cf239c1c9838718812c366228c3c8f531ea48248b0ca18f11b41a390c6a1df0d342184c3d98ae0dfc62545778cd615dc2bc89c59f6a0aa24e1c9c518791f2620e89c28cab1f2432a50eb870e2daa874c2a9009633da61dc5bd05ad27161bc8c46921b1afc2c985fc91cf315c1c68c3a801710c400548a7914e13f448644ef89de258427888be91832304278896891c3239c4e284f111c124ae4b1833f12d522be45784f112552c8e037806b16453da627d90e889df13f427788c29e233c447b48034a1d3) (q (ReplayFast.packedGroup 6 0x99c18948598be617942f789cc909b456c2af482d8a12392a40fd0270d8520360508efa8fef18cc66247e39106086409547c994ee049c56747b3917a06d44aa475d97660ff45dd467f9a8a012c0f6867f07351cee7948dbf04951c862fe86aa8dbb3f5c86182ee8cff19a42b8868f1e0227a401a45e3934a2c5a23ac68f08e90eae1d585e285f70a6c17d46458d121b2435544d18d1213422eed0030d8916962ee8e148b0f08746644537809e00d229ac6250bbe18ec7a786528a33145429a87f70cfd13c680e8d4a85ef075c17b44eb8b32013c59244df8af6286c50744cd8d121334268c6c915991336524828f0156029c34484c31a9e110c29486af0d7619bc64c8ad31df112c623f8e8a88eb0a6c87c443b823e386a19fce7b06ae11d2080c57f02020cfc44443eb9136272c3e489ac85033ea414043b98c8a3e1a1d3c75d1bc90bee2278e00821701bc035824a8103020408542c58d1a0a3c59a90e901d6237c16a85b10b6e16ac16242e38f8a0b5a159c33d0676257a042c4f912d5020e31781c10a221a442bf82b30106021455b82e30c0633947b981811f6e039c6518e471ff20a9c64e42e3956e07841d382dd2279020e04181c10d2224d2041c28501061a442bf82dd0c0621642f690b50961020e0e08691126a1a4416e80830d2215fc30185ed18b9020e159862f03820b8c041855919a50b8e159862f05f60702041c69105ba0acc0e0857f024a180c1718b0d11ce020c70b42fb8aaa334a171c62f0a2233fc1f58f09074e2a32159c62f03821a447ca428192d213ac4b5414b850219a40a54295852a203455e42958322065457a42939bf233a2140c3a9210d052e28883a9099a1b740a4814b1d71080e33c8f9a838317b434881c10afe0acc140829109de229434885751122080a140c2b30aea1a440e0862f1b3e1f443e78797197a0a5414986cb05c61afc80284e907720a04426904b0fc60bec49b843f0dbd0a066cf87d10f2e1e2c57982810c4214dc2c342e385260a541598575038215fc3f4843b050222dc4798af285270b8c8288cb70d6a1acc2788295056615d434881c10afe1694295862f1d320c0449b881f09a242644498fa7068e0a4a268cd9f0fa21e5c3c583b103a610fc28c86390d82134400442e3852a19e415985750382137c140893f126e0b8c45945a58e763812278c295056615d40e0862f1d3215fc3f4845f09be0a044798af311820a4c44944df89be0a561598575052a0702171c62109e22852159c691038218bc171882d0d9633d415982911e4208ac3b088a11cc6186413383cf0e410ace41681c105c61a443658d3119ea13a41dc86790d2a1f3c65e87d70f66169415943b9a0a20ee2416c2e30d22070441682910cba22b2416c6790d2a1f3c65e87d70f66216c41685a5996e16944a38c1b05f624f2416c85b03823d24159c6790d2a1f5c3d981c10b4a20b470282b30c4218ec87383a48567262c159893e8b4b45ec18085a5127d216e0e08f4909bf19e434a87d10ce6247449289151156188462442e38d2219e434a87d70f66070426f86cb1c9613a4171885b03821a4426f86cb106e19e42bf8b2e85c7415c171443b88760b8a26fc8b10d2219e434a87d10f5e15fc2fd81c11706218c45284de90b71ee42d2831e89bf0a1434a87cf197a1fa418683a509be216c4168c0909e209fc4bd48b19e920702457c293198122b65079066914b209c448c2dd2341218e4918aab11d520b633e86950f9e32f4459882d128d216e4789185105b15d414047e39baa230c87e88aa8ec308ac1894651820e3e3228ccd9f0fae1b64702885b0ca23c0c181819b0a32033c675473b8c7246448c746df8ec236d47fd443b915e13dc21d45378cf2252445d89450a2a2a945f5815b0a6d0ee657986210771161e2c3894a8cbb08ac79089a71341161e14082b30aea272214ac44b052910ee27588ac877324b4458892f0a2a10ec43142e39b3e1f4471c8af30c4223ba14ac4cd1e6218e484e42819b3e1f443a8830f163e18e410e8f86838317b42c386310afe07041dc8679114a367c3e887cf0ea232f41408ccd0cba24a414a821d207e0b8c45a86568503367c3e887510afe0ee42c388a51c0a18e43598281222e463c10e8920850318846cf87d70e7615fc1dc8587114a381436f840104661f8c28b882d1232259410086410502086a3f1c57f077207044b145878bda15fc1dc81c120862b244dc8656877317b41dc44ef8456445c323831287730ee431386791b3e00943e887cf0f5e32f42c38295067612a21dcc3b90382189c53189b90cae1fa418f829119810ee60e0862711ae195c1dc86790c4e009434a87d10f9e1ebc65e8587067e213414ac63105223c8c1158ebe838317b444881c1052a237427787e291bb22444db4295838207a40f784ff112218c434888a51c0a1b7c31c8513129a0a5427090668fc719e45798ccd207e15a43f141d3867a074a452c1ef05fe313c48941c1921e2244821865709d2367c3e887af1bce13bc2c383351fca1a440e0844515023a1468d81250c06227a448c5ed0c4e367c3e887af0b0e0cec09243b98c4e19e46cf87d10f5e161c19f904511220ee445247e3852208ac79b87e3108600c40a848a591ba37044524a3d806228f26e5c399043a186a4dbc62112cd267627e86568b4b18ec2d248d98996) (ReplayFast.packedGroup 6 0x2d3c4ed909f0762105c2e9895b0862188c2958bd102c605943e54a0b9446263e11a891f8c222e7248ccbb51c1e2ecc5da86e30dda10b45df80d5144a036c5d28d9b04262ec448f895a8dff03645a786b50dfe263c5da891913bd263e06d80d9169e10b45df86b50dfe0cac367909e923303645a786b50176036c5d280d5144a114c45c8a7f0dce1cb437080a10132094c1278baf173a06dc0ac815d165a039c7de48b98dce1cb44c746ff97661b843868453085a2efc06a8a2501b62e9437f83f70eba2ed42a1848515aa2e842f08b2c8dff1b843b286e511ba2e7489286111769114e06a8a2500c603645a780db174a04dc4f38131177229fc0728489090a11fc2458bb30eba2eec0c7845301b22d3c09b8bb913ce02840988a7f091211fc07282f3085a2efc052809d1fee013485f86ff1cc5114e05d809d1786256c18b827d1ae910b606a8a250072036405d845311722ee448c8bbb14163fdc216805f141f12144f3442d94162ecc1ff89191776036c5d2825501aa289403180d9169e02ec370842d0ee606245964a0b91722ee448c89df89022eea48fc27f1e15246645c8bb908a6036c5d282550c720354512806301b22d3c05d8401031e2f4c3b98d7f0dca1c9c48a8ff71232247c53f898f82c206da48fc0d9169e063c06a8a2500c6100406d8ba504aa22e45dc845317a61b9431c8d7f122a3fdc48c809d0096122456a847d090e287468480dd226a00d248cc0d90912279a48acd6913ce12244d08bb29173114c5d880db174a095406a8a250072018c06c8b4f01760e2c88286e111722eec200818f0ee522e605d80d5144a03645a78453176200e41c591050dce1cb409b842d165a05740c481b6885b1b8c37686e108a62ec406d8ba504aa0354512803900c603645a780bb085a41e43b98baf03162b54076885f076e2ed426d911f02ae05645cd886785d62e7242fc07b00f208d40ac8fbf173910b605080a3013a0ffc1fd8bb3176a405426d842d1a3d14de84b8bc288a7036c5d2825501aa289401c806301b22d3c05d845317660ffc29b8bb90702441437090790ee62ebc0c7818903162eec5968ad50d8b03b404e8ec10d1e0b1c48c8f3e89e7013c01c8d9b0b2a13cc7f2823300f62de41d88a7f08da271a29bc0d9169e14dc35ac18f03162eec2e8c48515a914de2298bb307fe036c5d282550c72035451280630176373437680d5144a03645a780db174a02746cd8595009e13cc01885d10bf913ce1ab89f107622ae453f445381b62e9412a80d5144a018c06c8b4f014a02741918d1b08a61204244847d17762b544f38401143a0374684853688a702941918d1b01b62e9412a80d5144a018c06c8b4f177204dc229849515aa13cc1fd8bb50786336428e843089e70c8c04e8a1d01ba245429b445381b22d3c5dc813701b62e9412a80d5144a018c05d80a1177614bc200818f1cce41940ac815d0996263c5964301976e43d41c38cdd17610bce5a789e702621cd453f428182a226aa0a5c727018e14cc0de414787e2032421387851afe1b947f64085810a22e40a3814b0501051e1408147010a217c1d4862f0d6a0c04362863905e61864289821d1a7636dc58f414789e60a0427488b9010a38a40a3862f08a63e522f8c2a717e1114e34482db051e351402589de846f17c450586390fa21d145938236856b0ad411b4147828e114c8a744f3923613cc48f4085a1ae02144b146c58d021ad418086c510ce1fca390c68905b61c824f4c6850d511eee7bd87bb137a387c07b4921924221da464c8c910e914367808d7c83d7368c0f54477869a18cc286810708ed1e363c690fc93bf112c75a47618ec23c8c13a8ed28877110c21d8a86939b0f0c66c80f1086239b41a99157202e3d7a4e5c0c51ccd272649380831665271e2ca835293731264250844f1c65216e14883128e6f0a4442d45b18b621cda4d6c4db2291269e18d83b70e6641a403c49a58cd219ac07b474791160e4c1c68b048cf7118c1ac456b8cf615ac3a3406780ce3ac24d0ce9506d6310c2d18bb0932f0384267907a8ca71894329446b9a96013c31681ed0dae44da158c50f021a0ac423549878c72422c8a9911892f7406489e496b83e20a124b4c2db161d25961868bae8be317c4539494da10a3a7a4a5c98704fe23fa0f9c22b1a9107ae0f981eb0069252661e805e928f085c61b49459e1a048a49ec93d043228c249ecc1d042e2ea249ac66f1a1203cc79c492f978a086410b8ba6925b01a41fb8d829253381c5e143bf8d720efa491c49f0942112c68f48c9919206d44bf4921919606d44c048ab86a2195a32cc38d11550f86281862f0cb20f8248ece89132e3eb21dcc5750771246624784971a112456249848d1a11243e46b907f0e8109268c1824919c523ce8d08fae8f9f011c3f081f68dbf1f443e78797197a1b7a357c6870d5d23be0598ed091bb030472b460fa12e3354152860e91af0fbc1d987f0908b0dd44ef43fd8e1a1d941fe8845083522ee01e805f232a03145aa48b78fc231f2458c8b110ad22d65258a56916725c413f88fa916309fc43b48ad938e2bea122c245050922ae1c18b8091130a1476880db1111229605b8df490a72e141bc8b8c9093214c424489b8a6221fa449cc89016633b2448c813026a2a12444c0b70599220e3648cc690c7006c654485b85de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d3c5dc80d7174a093c5d98d9b090e11f47ce436b88fa32d2127c0a1014602940298bb7177614c45a78b3f144a035c5d2824f176a0dac1d883bb08532ec419283d397ba366a1b5c24f176a028405180a500a62edc2988b4f167e289403180d7174a0c041b58235173a18445df8517002d0dae05080a3014a014c5db8531169e2cfc51280d7174a0fcc18087bd0dde35fc6cd8d8f06d62ec42cd85950bf9093e0298bb70a622d3c06b8ba50142028c0528b3f144a0fcc180831d049e46cc500424f80a62edc1da830101760e743ad878104fe10a2110c053176e2eec180860f17660f4c51282cf169e035c5d28039006e2ed42df827b0a3d00de06b8ba5006e014c5db83f3060202ec11084270f061bb44c787bc8443035c5d2806300a62edc1f9830101760294050809d07620eec308860d17622e741929023049e08846c387431b9a406c0ca8ad5009e2cb40768944844308d41278221039e004c79c8d7311ba06540cc8b2d01da2b52167c18f00a62edc1f983010176029416787850f3e109c1d883b507762ed45d891eb20450b3e01c81b30602014c5db80a1013a35fc3728d69220a279c09882f3177229fc072868f08fe360418b8bc2806f014c5db83f3060202ec01b8bb504f30c741da8a18806f2efc13c8ba501ae2d3c1808053176e00dc31f87ed0f0a19041808d7f1d0d00de01c8b4f031e018c0298bb707e60c0405d80371b061b843c08d7f1ad24414213813117720ec453f8915009a11b47a8427980c6014c5db83f3060202ec05280a104f2095451b87830f021bb43b981df041606645d78b2d0b7e2b5401c8bb501da217c1d883bb02462ec416791871a123ce21e9c60f17662eec1808053176e034c0688ba5169e0f4c5da80690d8a2efc12a864d08f11b165da8053176e2eec3cd86c517611e6e46b87830ed2364a362cbb501a22d3c0c780d3174a014c5db86c5173a093c3cd8aa88d8b0124069823f0ff6165484f43d381a22d3c0c780d3174a014c5db83f3060202ec36284271e6628dc1d88bbd177e18445ce8e5707a635fc3d143d386322ec402483d28f470c040298bb701a62e9451b8bbf0f7e1e6e2cd8fcc8d8b03445a78053176e0fcc18087850f0235fc3d18a29006d183e5dd860f0d8a2ed43cd8a250f47034c3d1479b97761e6c30747a38f462e923cdc6c5176a1e8c5d280d70f351e8e12a824f123e2efa3cdc6c5176a02540298bb707e60c0405d87a30dc21ba43cd878923dd1e8e5a7803906021e8a362c053176e0fcc18086c50f0a1e0c372876911722e9406980d7144a2d3c01c87a39ad244143d148b984aa09e484f8bbf00a62edc1098d9317611b161808053176e02ec21383b5076628945d880d3174a0954362460f80a62edc5dd83f3062a289406980d1174a13cc5a78053176e0c0405d860f026e1e8e4f3864389122ee2307c7850f021b9401b800100bd13ce1808053176e28dc7998bbf177a16bc7e6431580a62edc5dd83f3060202ec03184f315aa066418a44f380c6014c5db8bbb07e602ec05280a3013a13cc5a791d3174a16fc5da832b0c86082c0ef8b2d0c1e2eba362cf33177e084c5de460f81da00e45d2830100a62edc05d809d1b361b146b486e30dd21bb43c4885f146e183a362c0ed16821a3c244849117722f0c09a8a7e8c870c040298bb701761e042138a371b36183e1dd8bbf04262ec22dfc039174a018c0298bb707e60c0405d80a3076a147c2138233046a1e045ce820b03be3eb459682eb175d13ce5dd818f00c6014c5db83f3060202ec18ac77320ca1e04265842707620ed418a430180a62edc18083911771114e53f842d82ca2ed2180c053176e0c041c98bbc862b339c5da4301885a014c05283150b5e0c0218ac42d00a62edc05d80a5013a114c5dd84f317623374191859b2092122456a8199062a2e9406980d7144a2d3c4f385310a6e29fc02690328a6f05846b69102862b2eec5df80a10146027429b8a2500923bf478083150d822eba29bc053176e2efc326825517760fd405d806320361e8c32144f380a60e1c5db4453890210b602990f487a70c94717416381be388a029c0bb01b6035406c8ba5144a2d3c0318039085a2efc229805300be058c35a8d9b17f214dc5d98ff709e616541e986ed0c062e744e6824f176a0fdc6e64537885a2efc06d8ba501aa289422980531b3600e405d805f0d6a2fe406c8b4f02c6027436282130b5e1b3c5dd8bb10912121c7ae86010bfa0c5c1978ad5176a0edc1fc860f073a29fc521877680a7114c2168bbf01b22d3c06a8a2501b62e9405d809d0dc21b8c372875b0dda014c0b186b5177222e453f89191776276c29b8bb1071a2ef42d786cf1eba0c5c5da83b707f20e7229bccdf064616fc2dc847d0a6d276e01c8bb31fee1d741c1846d009a23745de8b9d138e16541d887fb046601ea48cc6b5177200e42a186c517663fdc1c1804d177a10c41d8807b046608d42ca87cb8ff62e72362c6b509022ee235ac38b072a0e045d88bbd04262eca0b1c18f03161ad45dd8ad517720e0437f40538dc61bb42168bbf01aa289401c80d9169e036c5d280bb02c6063c0c6818903162eec5d78b2d15aa014c076911f10be2ed41db86c517611bfe24a8bb282cb05640ae8b2d01ce28fa0b1c0db174a0354512842d177e114c48c8a0b0dfe2ee4373872d01b2) (ReplayFast.packedGroup 6 0xa940014095899602540818b2d01a228940af8a7f0096000c265809502062cb40688a2502be29fc00087f902b219ac333900081a30004001866d0996040c2738b2d012a02740688b4f02b629fc02291308207000c04a8159101902560298bb700022eec1f980bb0376289403182c7169e035c5d28039012a14b41278bb917660b3c2448ad5061645bc596800d020601dc5d78f270dd50c2e01c80630e3e1bc404d827b00ed040e06b8ba500060c04081800d02da1f7c0938a7e859f00041278bb31776014c5db852d177206642448ad4812b0b1c5a780d7037628940008bbb059e025418a85bf176600de01b8bb4859f02ec0298bb7060200045dd83f3037628941638b4f01ae2e9428d80390f3a1e84376878700ee09fc21542c780a62edc0008bbb07e6000c05d80a1036614c40c782cf175e0b1c28d87590e5e279c0dc42e9877641ac5c942cf80022eec0c78053176e14c40d981bb144a02ec17481b913ce44845dc8489059e2eca174c0011776063c0298bb70a62018c1f9830101761c9c3978789084e1b041da8bbf176a184412c87728377014c5db800117760fcc0688b4f0a62063c54181ba858f03bc7e0416582c205920a5c83916590036001866b0cce19b40518233046a0ba2000c00300a62edc0068bb10002465437086e70dd21d94386875b0e5a1e246c78bb3090212545dc8ad502962e845d78b2d232e065c0798a7f058e2d3c33084cb09b61d045da42c78a662f4446b815916b62ed2000c00d1762000c0298bb704422ecc1f8830b01de12147608bb9058e0d8c5d7800114490c2e0068bb100a62edc1108bb31b1e1d9c37680a50142028c4f38b3f144a0eec33d4221890212544e1400d80a62edc006809707ea0fc41f78bbf17662ed41098481092a2ee456a89c3014a028c04e8221169e3b6c84f42e983ce2e72110c053176e14cc11086e10dce1c3439687c717422f4406e8ae7165908861808d69090e2892006c00d000602840518291051e0c2a0a5c14b169e000c57e8ba105563e0c596414b80060c0405280a101462cfc5128d690dc21c340a58ad517422cb41748d048297000c16380ef1d810036001866b0cce19b418080a5014602745d78001144a052c5a78edb174a094c0068bb90442064c0cb8b2d15aa12545d983d31ad21b843b29125126a2ed21e9c135168229fc14b8ef28443018c001830101761dcc3708d69026a076e1528a7e801b2ebc04e80a50146052c5a78edb174a094c0008a2500c6000c18080bb090212145d98ad5032e003438081270ede29fc89281db01d23ce45da414b975e06340008a250602014c5db80bb00720d5c1108bb880030c040298bb70176034c0688ba5169e06341ab8bb9044200040a54357890218fc5d942218a6604dc6fd910480070c040298bb7017608841ab8bb907a628940688b4f0a6604dc2298003085a44145d786e7031a457a229c3f507e20fbc5df8bb3176a1234249900e885b0f4c512842d176201241ab8bb901a22d3c09b8053176e14cc0698ba504420c0405d8003220a281c374864d0c9e1e245df8bbd084e3a341d88fc90b59000e2168bb107a628940688b4f0442014c5db809d007629fc0018bbf08f22ecc8f9845315a911e62168bb107a628940698213213d000e001800700020d5c5dc83d3144a03445a7813700a62edc29980d3174a08841808255146e28743c28ad51afe12541b28bb2829704dc0c69079029510b61ab8bb907a628940688b4f026e014c5db853301a62e94180851f11761b9c374872d0f1213cc04b8c1887a70d5c5dc822100a62edc23c8bb107a6270c1b186fe87a711e45d883d3013a029411080a3085a2d3c76d8ba506ae2ee41808053176e35a451186e10dd208d43ad8789173a37cc5df86111b262ed223cc3d3013a029411080a3085a2d3c76d8ba5060211e45118233046a2e7402787fb0b2a366a241c3ef176911e604e822106ae2ee44e1813514fe114e0728497091e24a21e9c3b10442014c5db83b5176a0eec5d88325013a0294051842d169e3b6c1e98ba4885b00e41ab8bb904420c040298bb70a66441409b86e30dce1ba4376872d0f122e8c5968453176210b41d883b50c1d10b61808053176e02ec0508ab900f2109c53f83ef0859114e1ab8bb900720c0488286e90f121b8c3768053176e14cc11080a107762e4c46b8ab908a505960b28a7e8853125456a44198dee2cb21abc60d144a11e45d982210602029405080a3013a1b145a785471db62e942148d9b09062ec41ab8bb50a52132c20c4483969e014c5db867b09061bba33dc09d014a028c76d8ba500a62edc05d87bd04fe21143c284839afe363a1abc3250a8e013c2ca8e0913e219ec1ab85e1090a120c6b74429813a029411080a308f22ecc30686c5169e3b6c5d28a2500a62edc1d883b5077610a45da46c580a618fc5db4641965a183e8b68bb48c1b11e411083010176034c0688ba5141e147c5d880490c1a017c10c803b177a29fc23689c700fe43c2306c6e10c1a183a31fc48523e62b52307c30112b518363b2822108f20344507851f17622d3c0698ba500a62edc5d983f1060219343278bbf177a18345d78e8d0b3616b46f884631ea62ed2306c82920f1147e5d98301017600f402f86e100a62edc3b28d8e890f034c84f4479890208860298bb7014a2eec11085310a5a)) (q (ReplayFast.packedGroup 6 0x27e01b8003169e000404f8a7f026f049c09a864315a9027e19181771aae070c0cf89c308da07c45464037826e2ec401b8ad5013e029c05a89c3024e29fc026846d027a0c8c5468d1b06e611f42b684dc827b28940018b4f013e067459681a317762ecc20b90f502f22ed40d08baf0302029c02980c3027a2ebc59686110dfa2e720bcc3b51d59027e01b809f138504f63608bbe813f060401b8ad5144a030c0018b4f0002049c53f8eb3175e070c6448ea702b205e42a38559165a1afc5dd80e307e6027c5eb8bb50c162e7201bc003169e067c09e873514fe00dc2448135177100de5128003169e067c09e873514fe00fc5a08b2d02be0604091802900a6030c20b8bb3006e2ed487a9198806f000c5a7819f0e6a29fc01f8b41165a057c09180dd0062006c01781e5175e064c5eb8b9d04c63bdc01b41e5833e048c01488a1170d06ee134840f1c3d04f651281371762060409e81bb02b229fc01f841700062d3c09a8bb909122ecc87a9199176a01c41928eb3009e14320ddc003169e067c00081c2827b000c5a7819f030204dc5d88a25000207940ed81bb00da01bc0388b2d173a2ed409e8159038504f601c80c3082e3e3c09e86ef177e35fc1098bb321ea44920f2c137176206040018b4f177a00840dd81db864e0ca485e41bb809a3acc2864181826e2ec45128003169e00e40dd815903022ee44e18391026a29fc71f81e503b6427a0f2c54906462ed48cc8bb283b706ec09b8bb103022ee409a8a7f0b2a04345464181882e076c56a8181091243d20c0c1e5037604dc5d88ba503022ed403883251b36013c2ca913d1de106060dd8159144a04dc5d88039174a030c1da83ef1f1e0604377864d213e35fc5df8595042617f45d9859b1be107960ed8ad5037605645128137176200e420b80e5009a122c244847f1a122ecc87a8ad123322ed20edc1bb02b204dc5d8812714fe427c2368ddd144a2ecc2ca89f10bfa0c942cd87cd176906ee0008003169e06ec68189c28377424c5de8001026e2ec40018b4f0b2a268c53f81271a062b520c0c0c313fe01e209bc387144a0eec19a841700062d3c09b81bb1d6606020ddc003169e014c1dd81bb04663bbc37a87890fe214ac44941bb80062d3c7598baf00a6030c0318001037605645c986eb0eb60a1c6f1824d04c61dcc0ef819703262eec6c98ad5165a2ed40768305168106ee0018b4f1d662ebc02983bb0186018c00081bb0f061e043b48287049a1dcc0ef819703262eec6c98ad5165a447c5da41bb8fe214ac6224181975e01b403780711eb62cb45ce83e305c2209209bcba5144a06041dd8335082e04dc03883e3106906061dd86ef0eee1e143de8da7046a2efc5ce861123a22ed209bcba50776018c0018b4f1afe366c09b8a7f0096363c5d981811c7e1a3c11084910912342489a8a6c83032b544e18181002e2efc367832f054a2cc20c0c19913bd04de09a81271772034656a8d8f012b12245d9405387ea0fcc5df8ad9177500361dd89d4800706cc09b89e71772122400181b3026e2ee45078bbb026229fc4f38bb30eba0254029800d21d211b45d88ff7007a06ac5d78b2d00ca063c06289ab01a236246f18faf144a08cc12c815d1bd5034618c8065031e03145d282531ae900360d580b3014e2eec0c780e5018a056423f848b12523fdc5d8875d1766039423f848b001a28940228eb480a702540d981371772283c3ae80031776063c0988a7f13ce039406282f30d1e11fc65780d1144a01ac0228f1b00d62ecc6848d3f1cd6090c79f8b9d174a2ec47fb80531cad03460728caf08fe1a3c5968bbb018a06cc01c815d01a201cc5968109229606ec0c0802d00e200842888bb5177a269c2c5835b176106ee6848bc31e7e0ccc5d889a71769034606890e9177611b47d38ff711a103463fc90e8812b06cc09b8bb9141e1d740018bbb031e04c453f89e701ca0314000806d034a2d044fd80d1144a018c04a8159036a325c0a78fbf09960c1c5ce90650a36096c3d08bbf0f0e39142078bb721ea2ed41da842681a301b48088173022a0c1c1d18580812b11fc5a080e500721a3c0368bb31a12012c7f58f3f1cd62ec47fb823308ba3a52029cd7f1d2900de03182310c2208cc5df807704c23612006cbaf0072018c0008e950ece35fc3768d8300ee094c11982871749000e09881da80030284001800d012a00dc51280d3174a00045dd800d169e014c5db80bb02062e7411f80d08207063c29883f322be36aa068c037144a034c5d28001177600345a7818f00a62edc29883f3000619ac333866d0176028c0f2823103ce0b9c5968baf00ca35aa04ac28f05e500de0008bbb001a2d3c0298bb70a620fcc18080bb006e109c3c186ed012a00e403c409581a229fc0068b4f012a02840ac815d083100de0298bb7077600dc5d840d180a62edc0008bbb001a2d3c29883f3060202ec01f816105d22ec401b906b00f100de04a8053176e02941d883b520462ed2006c0011776000c05280a101462cfc06b8a25174a034453f80370e3a040c1198235001a2e74596819503ca08c40af80e11cb5040e01b86ef0142028c0528b3f144a00e404a8053176e02ec7778a0100f62ec45da83b1204500de0688a7f0142028c0528b3f144a00045dd83011afe1b946b48127026a2b545dc84891766093c892803681a3) (ReplayFast.packedGroup 6 0x2ee2020c0bd002e0b9c5dc831515aa010419a81590a56000c0008b63176e155c5a782f311190c561738bb900820cd400b81590a56000c000848517762d8c5db8557169e063c0dc82f38e561ca437286ed1ad201e47fb83b11f610b9e0ac82f315aa0b9c180cb2d094a010400b852b00060e2c1748b631d8a35a41d88bb7176a1b9c201872d17462d3c2a58e3f0d1e461c7d58ce709310b9e19a8159002e14ac001816d169e0b9c5d9837706020eec1db8bb7176a1d546b48bbb0dc21b9c67187650e5a06e4303809713410c06020800305d10b9e0b68b4f05e62b540208159002e14ac0018301076201e4378872d0372063c173430182da2d3c0208159002e14ac001830100f21bac378875b0e5a06e404b818f177640548e78bb486030eec1858bb685e7005c020815906021dac37882f3172601e45d98bb707620c2e2028305800210d2180c159002e14ac0018d170e5a2e844468b2d02da2d3a179c31906ee01042958003224e44a41b29125176e2eec04b83ff176a152c5df8b4f17b208cc6c6898f17490ba66b480bd1d850b9e24a8bba85c3093405c42cf800635a484f8d8914490a1e3b2870d06ca004408b4007800e0e72134c0cd000600e46b486e30dce1bb439680791f1e2e8c1d8864084c73c4c5d04247977a0d7c0018d7f0dca35a402f8a25000e427c3df859d04d236a20f3c39f1b1d079600083b1077616045124137826e2b5200bc0170397000c4344017802e2ec400083871fee336c5db41c38c061ffc5de4017802e000c218841f176d005e0e181e503962ecc00b800303ce2edc1eb83c307aa28945da803707062ef4264804d0d4238d20f3c1c303962ecc001837f03ce2d3c1ab889b1775079e00181cb17662f5468b80c906fe0fc40f2804d002e079c088876f02ee1ba4118cd691449070e0e58bb3000600045dc8381048e0ec41188d1704c62edc1f8828701922d3c0f38d7f0ede1e1437484271ad214b45128bbb02ee070a0f3c3b103962ecc0268017000600048928365176a001c7a9805f144a1b8c0f386ed165a01e45d08159058f33dc56a428787e20e0474b87851afe1b941b280072209098e00183d707862894127c09f1769091e0e58bb30702005c001800122020c945da809f224a28943b585b5158205cc3968b4f02b22cb48908189177639e45fd8bb683cb072c00b80eb01ca07945dc849f0d0e3f1a118c6e700060e045ea8d69176e0f5c51241e5802e218c26486870b1e425a0e5c04d002e385c0e5817901d207940fdc56d18c907961918a7482f3297402681791c2d072e00b804d06460d5470b85111d42005c0268e1706463c1a0bcc32319a9005e0018017176e05e45dc839110fe072c5d981fb0646119c00b8bb702f22ee40f28ad50722000c00085330a5a2d3c5dd84110346430468d8231165a2e8468b86e71ad228940bb81c484630134036816d01ce3bac3db41fb802e2edc0bc8bb903ca2b541c8845500062ec47b091950dc21c34118853303f508c6001919504431b9c3ca84ba83cb05e45dc8017176e0e440bc8bb9002e2edc0e58bb3092a2eec29681e483f72d3c5d086611659079e0b68be0839705e45dc8017176e00040f385330a5a2d3c5dd81a30395079e0bc8bb9002e2edc1bd81e5800621fa0e1c1a3038906866c7804107760e9a0bcc017176e06841d881788343005c5db846d17620e1c22a800310fe00f48ca86e10dc61c343af8de506822ecc008848109122eec28b811715a905e62368bb100020eec512810d0b01005e00b8430826f2e84596409f870200de7078d68802f0ec422a8001103e2d3c00b8bb9006e0f0c5da809f19b62eca04fc00300020e0418e877119e22eea01bc4430e99005e22a800108da2ec400b8cdb1fed005e062803d0006017c37086e30e1a1d7c6f283411766004424487c715a9000e0008003169e027c4e1819f039600040018b4f013e270c0cf8bb9026a29fc0728e3f1d4e2cb43478037144a00e405e8017176e152c2ad8bbb1f56070c0ac8ce5026e0a9485f8eb323622e947f58a8b10762efc5d88255134e07ec5da8bb3078a0cac3ab41378aa6156c2a58fa708860f5478a8a2e813f000c5a78017176e155c0e38003169e005c5db8557006e289401c80bd0002056421c843107da101420183b117662ed403c831d0dd61d6c1ce403780062d3c01b817714fe049c56a81351772005c6bc8bb6806f005c5db8003169e000401b81c50aae2ee44e181350d8e29fa01bc017176e35045d88003169e061c0ce81a30342067c5968bbb175e2b54032812714fe091c2da8ba507620f240638253176a0c6c1fc86f90e65005e000813700062d3c00b81c300062d3c0cf8ad5006e270c093855914fe16d46638d56802f027c5d98003169e000409b81c5033e2b540ce8b2d00ca06845d781871a3a37841f88037082e43d4064812714fe16d476f83b1174a005c1298bbf1b0619246bf8e82826f00dc0018b4f000205dc53f812715aa067c0e5803700062d3c0bb8a7f026a2ee40bd80010ab21afc09b8dfd176104de01b8003169e05bc596817714fe04d45dc8547177615642958137176a133c487413780062d3c01b817b0d7e05dc0b783d1116d027e01b841700062d3c04f813714fe16d40bb8d570c6e1b1c4e18179079e1afc0c0c559038d05e66ab85b50fba38c209ecb87213d))) (q (q (ReplayFast.packedGroup 6 0x156c7638cc70b01044e00380650082044c3308f611419044e0328bb9000e2ec402080170a56000c5a7803d0dce1e5425d8455141900f601e9104809b005c02680071f4d0136020804d144a01141638065022604dc0008041009a2894763863706be001c5d880170006128428e8523022a338c59681e7176d0136032835f0082005c2958003009a2edc0ae8ad509421474291854b0dee2d3c0dc8b2c82bb04dc00b800700e614240b2862f07d104de0ae8bb5000201042c0813682bb00040208581144a01345db835f002e14ac001816515aa05743ae854b169e06e48c68b2c837337145d14165809a2edc0328bb9000e2ec41bb8041002e000c6b486e10eca44a45dd854b035a447c5a781650601057600080410b0228940328bb9000e2ec41bb80031d2a1dbc3748d68809b01945dc800717620ddc02080170a560fc40f280c3239a109a003c0650082005c29580030002013400383dd08de142427f8a2503722ecc0df815d176a336426a8e55176e2eec2af875d177e030c3308cf7165a0a5456a883301c60a1c5fb87810c7a10aa0dfc1b9176601941c08bb88373005c003850908de0c8c880415d8082000400383dd026f28940328bb90006027a003c065177201040018007176605745db8d41144a093c0038bb300ca2ee41c0815d176e0c941e1807100823504512804d000635a437086e70e1a1e540dc845506b6335407280e7026d06e60328bb9002e14ac00184ba82bb001c5d9806517720104001800106f605743c286e503722ed411883cd0b0105760038bb302ba06fc0328bb906f60fc400b852b0192109c1d89100837f01047f741b980ca2ee41bd8f9e82bb2ecc0328bb906f60fc402080170a5600040ae8325088e2ed45608a25018609e20aec46708aa2ecc0328bb906f60fc420b80170a56000c25d87910f261d943c29125176a05e428e815c82f32b2c2af415d881a452481283b1144a030c213400782ba01940208017000e2edc587817908ce0c2c87f81c2800f001c512815d064601340328041002e05dc1d883b5176a01c42058ad119ce33740bc8e6d0ae6126a0bbc00300ca2ee41c88d690dd21e24373872d017a010400b852b084e0fcc1fa83ef17762efc5da8b5b00e2282c5968ba51746014c5a7400780ca2ee40208003000216046a083cd07622edc5da83ef01920e440bb87850f061b943b4800700bd057600180dd01ca039c56a8b2d0322057451281170e2e1e240bbc0411a822edc000858100ca2ee400b852b01920e440ed415d8646039456a80e7165a064407580e901ba01945dc8003022e345c3738d6907220e540a3cbb7177a040e2028d1280cb010400b8147020601945d8804d08da0c8c0bc8e17220203a4284863303f64562032c017020628940a3852b000601945db85570a8610145a78bbb031e05dc5da8c19017a00e40ae8b2d00da0edc0c780010e521c9c3768fc5135e093413d80b911de2e920aec15d134d05de0a3800303960e345de836b05220a3c07a896480cb051c03283f313bd040e00b8001008216042848ec70c6e000c6c4823f037e1f845d28b9d155a2eec2ac80c7176e040c5a74147802e14ac0018bb302ee2edc87a83f1019201945d8846d03720ec40a384270b361e1437282471ad228941ef85090b2a3d342ff41bf8a7a15143f041b980ca2ec40648041002e14ac00180011582440451283251ad22ed437483b523f905de0bb8bb100823504512846d009a005c2a18bbb0aae2d3c2a780031a563b3c08883c3165a13845da815d099e21420bbc0170aae2d3c2a180c50eba2ecc0018379007a017c37087651d29019602080170a56000c0f291951bbe1fc2020c0170a56000c0ac8041144a05dc0b98b4f165a06240328bb1037e2edc06681b90e561b948ca41bf80ca2ec40208a2502ee2d3c0b98b2d0312005c0ac852b0006000401e80c503721cac372805f07163fdc5dc8405086a0f6c5564065808228940bb8b4f02e62cb40c48159002e000403283d71f6214ac00180c503721cb470e83d714be08fc1248ba5173a1d746d54065808228940bb8b4f02e62cb40c4806502b2005c2958003176e03340dc872f0f1206fc5d983f11cce43d40ed842b04fa0a2c5d241bf808228940bb8b4f02e62cb40c480170a56000c0ac8bb7019a06e439787890a1600040df8dfd1e9a076c1458ec9213d076e1d883cd0906109a0dfcbb707260e445de8bb908da3772020c01702b214ac0208bb1037e2d3c0ed8b2d00da0b9c5db826921ea0e441918bb91e0e27c2134c0bd000635a413486e717761cb462c42e783b62cb40df8b4f00822ec400b82e7177211b455683d50b2e0d4a173c06d017a0564295800300020b9c7d88bb3070235a437186e70dda1cb40dc9121031a2eec5d7840710823a7418acb9d17362e92173c039017a0ec41ea807919c61bc45dd872d2241076e0df8073002e142c66741bf807201045d8804d02b2005c001816d165a0b9c56a8e3f1f5606fc5db81db05e60ba41d883b51eea2ed40388ce722d210ec5658cd720750bce5db83910c8643d20dfc0bd0a56000c2a5855719b22eec5dc8bb5013e37242678bb3049a202c20281be85cf000c0c882e70a962eec5d0870f0e3645bc26584cf19b22ed2173c0e30322000c73b8bb7007202f400186eb0dc23e3c03c8d69176a0ec41c883251eea) (ReplayFast.packedGroup 6 0x3cc5a780bf02c2077c0088bbb02662cb426d8cd91762115c0ae8ad501fe14ac2f0415da23e3c242f0413381e62d3c0ef8bbb000e29fc0b08011177203840c48147035a04dc383883d02662ec43948cd90e36359209bc72b02b903ce5dc8071000e29fc00180bd01e62ecc1c08d6902ce2cb40af87050326004409b8bb082cf000c5dc80f317660e046b486e70f2a1b8c3af86e10eca0e640dd8bbb000e29fc26d816719b22ec422b831920620da425e834507fe175c2b54167873206ec5dd84db177203cc5d98381081a02f40038a7f176e00440ac816702d2447c68881fb15a903ce1cc81bb1776068c0008bb900e2001c0e18b2d09b6079400881591976054407987ba83cb152c2f041c3865602f40038a7f02be1c140f281c3176107ee0038a7f000614ac0fd8bbb09b615345ad85410062392c8a441fb81be0fc40cc83fd17ee1e043c8842b084e12fc2ed862315e5077e1cc81bb817a052e5dc8bb5000e29fc01d800303762edc1c8852d07e6017c50386e10dce1e540ef814b1f0a2ec20efc765176a102c2078bb3177e18ec743414b977206ec5db852d07220fcc001800714fe00ec02f86e90f12109c1d886e10e1a357c56a80710002408c2658f4b029602e4126820b165a03b47ef8f388297001c53f819f034a052c5a741bb9772000420181bb086e001c53f803b000600041d883c9078628945d8838b05d205640b0815f169e2f8459641bb800203c42958bb9000e29fc01d800317620e2c22b822100bd066e0038a7f0076000c2018405176a3e8c5d940dd9c1e017a068ce7f1659004606e909f01ba2e94008804f000e29fc06880df15aa000c2ca82f30fbe08cc11a87ca81bb001c53f80d101be2b5417981fb04660044027800714fe03440708b2d00da037c56a80dd176e030c01f800300020ba46b483b1076a1b945da832515a226b40ec8bbb173a0fcc0ef8b4f03763b545df8baf0336019a0fdc00714fe034406f8ad500060bcc3ef40d180222edc0038a7f007e000c0688bb903f608c46e38d6884630dec0e18bb283f70344001800714fe00fc5db8bb9176a0ed41c882e881a32edc061800714fe00fc00180d1176a388c7c740d1825a00465db800714fe00fc0018bb117261bbc6bf870700220e140684011976e2ec45c986ef0e0e35fc001800714fe00fc00880d1977203f40038a7f01be0342008cb930dde1c1c06184571cca004400641e580e2001c53f803f000635a417483b119ce26b42658193165906560038a7f000612248958ad4827f00041e68ac100e20c9489e8fd0825b001c53f8003025a070c240848917762b540cc90cb1a2e1b9c6b4412d825a2edc1e18176825b030c0f28bb307e2001c53f803f064a000c5ea805f0e121c7c37086e30dd21d94376878906ca00440fd8ad5090a2eec0ef8b4f025a2cb40ca815f1546408403c87df027e115426583b104660b7c7ef83531caa37fa0efc00714fe05842988268825b0c945d981e50186000c0038a7f007e017c374878907e21b843b28365002207ec56a81a5090a2eec0318071000208c420780b9025a09340ef8bae84632ecc1f88003000e29fc01f80c300be1b840318bbf04622ebc13081de8463000c0038a7f007e030c02f86e90f121b947598ba5146e145c5e941fb80062f5468b83f100e2001c53f800123e62e848cb841b169e2cb45d78bbb064226b4680826707622efc7098ba483cb105c87a41c383862eec0f2840b000207ec67384cb046203c45db4231800e29fc0018001082e0fcc1798ad5155e1094298841d03ce2d3c512816f158107ee20583b107860f345db8a2501860fcc0f382f315a9079e031800714fe000c00080df0332359c865824d0e1e26f43768ab9169d07960e1800714fe00ec0018b2d03ca0ec41e183cd176e0bcc51280c315aa057c131807883cb0c9467387f9009e0d520e1c00109022ee41c88bb719b20f0c26d8fab17f5064e0038a7f02be038437086e30e321bb40c98140837f155c21b4193800e29fc0af8001032a064c5dd8baf081a3bb45c38314837339a4881417788060c12099c00714fe056c0998bb882cb001c53f83b107922ae4512415d800235ec201800714fe1c7471e815d174a1bec13389e482bb062400180ca8267001c53f818902662edc0a380c522421c145dd8bb1092a33645d984cb070220e20a3c189000e29fc0708ad5018a327c382871d1762050409bc4cb19b1032e06581b68233133c810411387620ed41aa804914490196010800108563ccc3258ba502322efa026c00714fe000c0d681a303522b545a78b2d02b62232020d1951bbe235a00bd1950dc635745334007802e01040038bb102262b54072804d176e07947d3817713062892026c04d176610140898ad501ca019468d8491026e2ef40108bc2826f044c56a804d176612441528d1280cb01345d9800700ca010400b832d1ede3fba089c04d176601040018113006203a407580e7165a04dc0a38bb7020634bc16741478226039c59680071762000c6979194826f03ac0748031009a2ecc0038bb100ca2ee41c28389028d044e0038bb100ca2ee41c58113165a04dc5a78007176201945dc8041002e14ac0018001007a1b9c3968ba3144a01ac0228ec70b0204442238c16826f044c59680031742345c37380071762010400b8003000246546b48bb7144a)) (q (ReplayFast.packedGroup 6 0x29fc0268bb10086004c5da800300ee2b5403c848917663fdc06e40799762003c0038a7f00062ee42978457071621fc59c887c80ef001c53f91031a2e1b9c388872b0122001c53f804d1762010c007818f0006000402f8ff7080a10e429581bc809b003c0c7800714fe000c026807715aa440c388872b00f202440db4079801e01dc56a800714fe037c0098bb507f2063c0348003152501de03b804d00262ed400783f9031e01a400180c500f22cb403681a501162ef404a8bb9091202345d984cb063a325c0ab8097139624b42958d7f06da166c30086a1227210c204bc06d0002093405c8409177e098412d8867175d02560628013176a003c1fc818f00d2000c000852f03360b844e5408d89122ecc03c8b2d036602340098bb5018a013400783f9031e01a400189cb1b9a14ac3b48b11076210c2046c0ed034a01b40038001049a02e42048bbf04aa098412d8ba5175e2e741758fbf1ab6083a045c395070602545dc4079818a001c53f804d00262ed4007818f0006133c6a687190e4e06da03bc077165a01b403c81a500262ed4007800714fe000c000803b018a017c37087650132093405c8405224a2eca03cc00714fe000c56a803b018a017c70886e080ef003c0098bb5000e29fc2678838809b001c53f815902c23504512400f80262ed40038a7f177601e45dc800f07ee0fec5d98bbf009a00ec88286e10e1a12548818ad4809b1ad45dc400f80f22ee403b8bbf0d6a01dc5df800f175e063403c8bb91776004c5da8069000e29fc000803b018a441404586e30dce094c12c86ed0e5a2e9410f808d009a06a45128533165a08f45db815b0e0a38745d8408d831a001c53f800302c202245bc80cb046636345d24077801e2ebc0c680791772004c5da8069000e29fc1308077144a00fc05f808b000e29fc03b8a25017e003c5d78261031a01e45dc8bbb00262ed403483811b062ecc64f842880ef01dc5d8807917720234000839107022edc5d9808f87ae3ec2046c00f175e09840c680791772004c5da8069000e29fc01d80c5011735648824077801e2ebc130818d00f22ee40098bb500d200f61c580c51ab200f2007c07917722eec0098bb5000e29fc00081af0116101c1368b9d001e2ec4021845706360e2c062803d0dc21b8c372875b0ebe0d041db8a2500d634045df806715de06240c584cb165a2b540ab80ed060e3b02007cbbb035e0004045840704da2e7403c8bb900262ed4034800714fe000c062800f07021ad45d98bbf092a096c8588ad4801f03140038a7f00762eec0d780010116101c1368b9d00f22ee488286e30dda003c512816100ee2e6c119910f1749003e3718d5d0dc21cf40038a7f007606bc000840704da2e74001806b1c3a3504680823302b22efc730800f01f9022e03c8bb91776004c5da800714fe000c0008bb7011203342998a2500d634045df803b00820e448828a0717621ba43268789174a076c14540799776120403c90f5177600042038b1a80f301e45dd4089800e29fc0b0801080f312045d98013176a001c53f8485224a023456a401788222c6a009c013002e022c4ef40178112289403c8b4f000e29fc0b08011002e2ec4021800302ee0ec47fb82e8811701e45a7818f011228940038a7f02c2004420180bf0026000c0008489032a2b5438785370dda14ac0b284328113022c1e48088811b3464881408b82ee022203cc013000201e4512808908060f240df408981122eda029c0b3176e0324000813d175e065c84f80530df646ac5ce4089802e2ec400180890dc24652044c0171762004c3b2870d1b1e2ecc2408195177501e60398063002e2ec4009800714fe000c00080bd00f2057c596808908160cac2408489137a2eec56a824d032a037c0cc8d171ace1b9c2008dd9177e1b3c5de4089802e2ec4009800714fe000c5d98ff712921b843b2870d1d2a025c3ae90cb0ba101e605e800714fe005c5d880430026000c00080110806155c03c8ff705d20ec421b40798022001c53f80171762010c00989f309020ec45dd80791e26065200bc013027e04b4512401380262eec0798a250732052c09980c7176e2e941e4828a8027001c53f80f3144a02241e68bb107922edc0098b2d01c2001c53f8bb90006005a044c40d000e29fc0098b2d01c203cc5128bb9000600040a98bb1011202340458159003e399438283af0e06023c2658e80811303cc512804702a62ec407f800714fe004c59680e101e628945dc8003000202240ac8e650e0604dc5a7817b02b904de0038a7f1772004c59680e10006399438381890e922edc09b81ad028d05763188159165a01c4003800102fe0c841128b9d1d522ebc6808617190e380c186415381e604fc51240ff800e433a009c00702ba2eec26d81a9002605648678152802703fc5db8bb901e628940ae8bbb081a136c8128bb1070a001c53f8457008606a400080710172000c0b38ad501be3994381870b0e7a1d943b191271766339c1d88341002605a4729816f169e14cc8464169849a0b7c11682231739059e0ae8bbb09b61034038800101da055c7608297060e35f20aec0ff176e0e64099c0c9029503fe00080f3144a0f246f6800101e6289407f8bbb073205bc5a780c5029503fe1e484db035226b4018801f0af632fc04586311e4a338c6c840f39772001c53f8073007e) (ReplayFast.packedGroup 6 0xd4c62090f711ce2d8c217800d1eda264a04bd0cf0096382c0f480e7006a0a440a484de812b433c14882f501ce07a40258b57141a07f486f4027850a08cc4528dd30522382c16e82ab0126025405180d701a6025c17782f505fe0af415d81f10c061ffc15382450256178c04c83b1004e19746a48cbb006219bc2b485650aea186481685d50136073423488071f721324523409b8baa0cd443183cb08e6129434c87d10f5e161444c8b2b112d026614282331c160a446e988a505ba0254069809703e2180c3ff80d705de0aec1558093054e178c09581ef03d2091415e82f50146107c784809902a2280c6b1409980620a7c1d78e9b1a29025e1158284812b0c1c4714093914a374c06d8ed10df6390a02fc2fd00bd024654a86a71565023e344808d851e20ea045c63b0bb63c0a044c16f214501e65c88379171101de2fb89e880cf019c467881480d301a41fc8401192901a664983fb1941019e42a88d5095e2392032cc33070230ba02fc4fd0c561b42029c4471f8501362ba8eca8087130c3574041817e03045b3403d887e1b7a01bd1ff0b4644543b6402398221cda00bc5091e99004e11d87368023223c02e899a801f19e47c94007a13212ac07a4003814e06a44d28034800300dc0078b4f0002000c5d881cb07160e1c5dc8bb7080a37a2001c00714fe00dc0098bb50006000400b8213177e0fec0118bb701920044240848917762b540ca80df03321c3c3888f3500ce1bb41268255173a2e941418233047a280451240118022008c5db800317720e4401e8bbb0a5a21fa01ec023176e2ee41c8803d002200dc191800f169e004c5da8007000600040d1848d10f6071483e8112807b00440118bb70192004c5da8037002e084c5df83fb0646001c53f803b00060ec401e8bb90722017c3748789084e14b45dd8009218100f65db80c900262ed41fd800714fe00dc0078b4f00d2000c000848109122eec56a819501be06643888f352402019c1268255175e2e745d28eed0506078468e4011807a008c00b800f169e004c0038a7f1dea36740208a2519fe00442c8815902be218c3098b2c8083001c6ce803d0a1214ac0118bb700262ed401b801704262efc1fd800f169e29fc02483df1c2e01040ac909b02de1534596899717750106295800f169e366402083911eb215645dc403d807a00dc00383231b3a0dc453a8352807b00dc00b8013000e337477a8d9d09720d4a011c0370002101421a8001006e10140078b4f07aa0e5a00bc037001e2d3c0098bb5000e29fc0008bbd007a2edc202802315aa023c51280bd00860e545dc801713e62eec1d883f9033206540f3870f165a1c6c08c4043800e29fc06f8bbd0042000c6b486e10e1a045c8cb8199175e2eec74e909e804700dc5de8021001e2d3c0cf8495008644cc011909e808700dc2028bbd0042003c09e8b4e807b2ef40038a7f007600dc0078b4f00262ed400183ef01920e4c02f86e90f1200f456a819f092a12240328bbb0a5a2ee201ec003177a0e4c0038a7f0076032402f86e10e1a1b9420b8021006e003c5a7800121962e840cc8b2d1776104402989bc806f01340078b4f007a067c5d980370702362c5dc4037800e29fc01d804302b2004c5da8bb3063a003c5a78003006e024c5128d5d02de0342026d0f5176e03240098bb5176644943b786e9000e29fc00190b28087003c5a780011a0600f2020c00f169e004c5da800714fe000c01d80c90082017c5d886e90f12109c1d883b5179a289201ecad51766004c5da800714fe000c01d803d009a449201ec00714fe00f456a80df00262ed45d9831d07ee000c87a80431776106c81b870e8087003c6798b4e807b001c53f8ad500262ed45d983f7000600f45d88ff700863a54026c76b0ede345c3748d61219500f656a803d176e0ec45d9804d144a004c5da800300ee027c5dc4077801e3b845a7404d95aa00f45db83b100262ed45d983f7001e2d3c0038a7f000635040b78b2d032201345d2803b018e01dc7708bb880ef0e0402f82870dc101366a0804916520f9201ec3b100262ed40078b4f00020ed41d98a25176201245e68fd106c20564596803d019e023201ec191000e29fc06f8bb3001e2d3c0098bb5007a1c3c388871b125a050412684cf1776068c59f8415177e095412d8ba5047a2e7201ec191000e29fc00190ca801f003c01e8bb70a6203340098bb507f2063c034800714fe000c03b8d831b9a399c6c3815902b62cb404b803d009a2ec45db80cd00262ed400783f9031e01a40038a7f00060c8c044807915a90226000803d011228940268bb10092021c119806b01da325c77f8035044e0b7c17581cf1b7a2e7203bc03d011228940268bb1009201ac03b8ad50122025c04a8bbf04aa022c5d24097807a2ecc87a8013176a0c746bf803d1b022eda04ac3231cb21a2c2dc849109b9024601e800f176e14c4066818f00061cac0de408d84862e92045c24d007a0224512800104b628445ce4077800e29fc06f800f007a2edc29880cd031e000c0de872b0e22106a026c03d001e2edc2988013176a000c020403d809a00f45d98ff7011500f601e807700262ed400783f9031e01a40ca8d17018a026a045c077001e063c0098bb5018a3e7c496407981be359a01ec07700262ed40268bb1001e0fe40c78069007a2ee203bc091000e)))) (q (q (q (ReplayFast.packedGroup 6 0x3e42096cef50259067e4509085201a10d41368f8b0acd04b6096915b050104b60bc852305010196186892700c904a60e0825112ae0c345998064823b073400181c480f7018c0e680031f4e0712031c03f00920734001806300f6255c0e0895c80f739f47d38a17039a08cc218811d16e1018e0248a17007e0734001823316de018c5b883b500f6047608e8b6d06f607545b989a316d5047687580c3864639ca031c06316da3eec218406380c610c40e6800309823e9c5b9915722b605441c08da51f2101ee4ab81c11331018e77a8430807f000c0e68d9d02520b740e381c514de012450b806316da04745b7831d007e08cc2188b7101860ed403d86ef1afe30fc6c0411d800607346ce8129038a071c16e804900c62db450b8455023a067c01891570eae2dac0968b70833f000c0e68d9d025204740e281c705ba01240318b6d142e11540cf8b6b025a2dc4814880103e613947c8419fa046336405b80b503e630fc7c8411d85ba36cc736888680c707346ce81c7000608cc244848100c601c46738f5d198244bc6d94063958e2dd40cc8a6f01be285c0318b6f07f2047473a80bb01b642145ae8b69149e094c6b3411d96de2b1c5ba819914de037c50b803f035a2dc40618ce1076a093403d86ef0e22432c08e830313c22bb2094cf3b0252067c0d784a0833f3cec8ab81cd1e96110c00180491b3a04a40cf8122835f0c8c886419f816a40a481181a9168207140cf82dd035b27445378b7116ea285c590912d16dd06a62508995093904a66ce8049039a000c0ef81ad034606a40d782dd13a207145378b73142e2c845b48ac70252370c7be41df9b3a3d2c22184731e76135435e85291b2210440ef90630c29077e0018f3b22ae3b02024c1cd000601242da85810daa028484281df0e6a078c7d381c521d63e44148823f05dd078e2368e7305920c8c55d886883bf000c16e404980060b746ce81cd0006071c02481c503be433c7c841dfa1d6139406a8e748093071c03591571cda35040248ac116b200d4050908506520c8c0918a4f10d2267c12880f4839b04340e641db94aa1f220e6c50f20ba36740e5c6cb1ead071646681c117cd070e18e83f706d906fe5ef838d179106f66458387195506ee3659004836f185c706861a800718c43478443051e07bc85e8cc10afa15bc2bd81bd1b3a06ec0db811f05f6000c2f081bf05b2070c30c86831e51070e13a8d91029a34120dfcfd7074218620dec443217a07bc31881a48377110c85e857b0ade0a3c66081ef0c621a3c0dd811f18a20dcc81680b50d063f5c79482d88377110c85e81ef0c6203fa0dbceb511ea3c5a0d2c10701fd0686227829b0b8a11d20cec02100d601bc03683431fe6206a0cdccaf1e79065634584408327064c2ec85df1131064e44b85e91139063e0518dce81f712ac07d418981de063c8ab8e6d031103be221908901de127a0bdcb4109b21282077c0ef02f506260c490ae82f7113c018801b02f63cea0c8c44b1975063e2218f3b093e388424e418d8b2a20ea0c4c01b003e32c40914005800a0e2c408417b8cde162419f41778896211c8a484a082e738cc0778c6482df15d42d790c682db2934542416992b609fc47b403784be00da0b3c0e702da28320b2c28f1a8a349c60b415f888627aa0aec92104fe056e42b90b91145055e34382a305b61de42218d230bf9054e2db8a34829705144888ca30c5e3c646f78616811302240b78f7a828f26ac4328b07169505063398e4e827f080c4b9413d8d92131c2218b531ede141c69686ad1ae216242384095869a025423440798cb201e209bc9a90cfd044e27f811282671b245584089833a0222096c375034104662bc8f44822f14241e34115889a451a089ce2908a103fe2ba860481e7131429087130ab903b615380eba0ba1aec5c740e183e2255a06ec3511b3d034e344828f05b6350c80f810901a31cfc8a08e6a819f0b1439040cd8c461b643be87a522f20cec2b483bc819708e46e582b6818f11146d98b9f101205cc8a740c1816e0eba05fc215000102f609582bb1375027e2ab881e8137222c0938ab5070e2a9a04ccaeb024e2a3a049c291004e0aa416e8e0b0c06162c0f681f51649009e01382911c16024c0f481ef04563cdc7a380e709be00d204bce0b075a3c1a04ac10d03c5024e013800d0522382c049800d0c060a9c829909e812715bc31682a70a4a024c84f90a91eee0bda049c56f0522009c70585250cde1a2c3004027854e00341488093012a278c0138a0d01d6441c3a5829113d9009e01381d900960a4470589c5147a0a4404a89e3001a1d2a04ac093004e076402582911c16025c87480951389025e0068291012e237c3a540978126009c0ec804b001a0a4470586dd0b361a3469382d51f6a397c1628c3b200215b42dd87ff1a7e3a3c62f8bfd14722bdc6208c4b113e2cf412a80c700c60c640c88b128127009c0ec804b1c1637dc049809583b20034148809520da1d2a04ac29120da1b72049c02703b2382c0258df70522278c0068291147a1d2a013c04b001a0a4478f884305ea045407380270126278c18982752232441a049c00d1c163fac88440279c4e00361488e0b050a374c4528027219e03e40258243047607c40f482ef05ea1cdc30187ff060e039c0498a39017600d462b8317012a025c37b81592296) (ReplayFast.packedGroup 6 0xa3c80489bd116a21e41a880d51e120554458800d18561b0460440d59f8e31ba04ec405051e0b3408580b90242464c10385bd03de29f2022c04501523b42022c285000a3b5c033828f008a42f4248919304120a22022ced7051e15e42de9193023e3eca002c067080a46c418380751dae0a3c022809d000a069c06a8087005e15e480490cc81ab0b3439d400580ea019c022840523620c1c00282a705f627d40c185531909001604e807500ce01148d882bb1dae0a3c72882a712862cc4002409d80ea019c1478405008a3b5c15d91b1060e02740618e51054e033400240bd85fe0b6c05e887909da3f82002c2bb000a22d442540c382121c8c0be85111061027600d801d2362069c866814f0a0a112c7ea8cf3190a155c5434045808a10148d883071c9a3b5c7d883c90011021e53e856d03ed01168d88ed7051e021c04e80452221027604391b105f6011c01a4087880a46c4183801d1f620f6415380871c6e3212043c1e902fe021a033c09d1dae0a3c033802f00364442033c0c300ea02747f582a71dae0b6c14780c700ce03362ba8b3080cf036c06c80d51e7622d443c83510c0620bc84180671e123f1a063c4910aea42f2061c09d1dae01d414782070b6e16f48508a7d100a402459882bf0572036406a80a105b60a9c0f788b510f20d440618cbf02fa001403381468187036406a80a1135605448308f09086101d606180c70d1e3b5c03a91b103420a3c10385bd0b8a00d44028cc31669031e3478ed700ea46c40d0828f11be12445e186cc80eb0a3c79e807505a5030e47380c30bfa0dcc05581368187239c14785b30b6e124446f40b191e63c7a03fc4c71a4901ee2ef865280ef01dc10a821917c501de5d58c2680eb12442e2407384821fea006c603001a30a2020c0c500822882035c82900ba200a032c6730d6d018e03b894a806300a40188c171b29014e147819b09620b8a024c04910320a3c0f881e903de2614592856900a60b6c4c683510cf23334310898a80a701240f78819051e07a459286690dba1a3c23a8eb4809301244bf805312d22632029c04912fe240434883510cf203743e887af00a626143148ac3199a0cd42b4898b0bf60a1413f8bfd1f4e4284153896f10ea2a3c22b8099184e0484156405390323ffa024c901103214ac024898d001e3ffc4c2404990320b6c09b901f00961a24735844b051e407c02587fb0d120b6c39f82d71cd6209c4bc905b0a2a25bc43a847f091e12ac62d403d8d22014c01e80490381014e00788fd00a6003c01e806511da1e9c33c806280cb15fc33e80630f4e0492031c513038215fc031890b0951018e27a86270a1e17ac19d84b3083a1a543e887d90ef61eac1e0853b00e606cc8234053801e020c47c81c1007a1a44024c50f039500f60428083001e1a447e3803d0092257c47d891b12a218c433e85eb1a661f5c06689708093020c024894f0bd60acc4db8a60809315fc05885eb024900f63488fc7010a020c4b1892b002246244aa402585221d82007c00f0c52009401e835101ba1f443d782b0807b009400782330d220b745cb4025838203743e887af0c5219e41a8802504661fa41d2800f00a615fc02488bf12ea2b0c19a80c6804b00940e083510cf2003c3148ff51d25009600782330afe1a447058b971bb60b7483a8347069e365470d400f8d22003c02982330afe018c365803d118a009482287e9117e1e6441b88c2807b003c7dc828f06a218a46658569201218a41a880631f7215fc17c8ccb0ad21a64119867900ca40ac83b8937096e18bc01e40658d220d447dc86990fa21ebc3658ac3227224ac03289711426257a032c0b10f322582031c35100c9003e3148063010601ac17c827f00ea24ac0074075838201d4499895f05221e64293896080eb179c3488421016204fa035c5e700cb02143148af280c717b40418971130202c44b3405382b208cc2bf82fd0c5207041a8865714c63f946cf84f7010a18a43e887af0b0615a44ba897f1c822fa2024c0490382189c1a8805300c60bf44ce406380922314012c62714c607041a8828f09ea02c445590450fd20c7c33c80dd0d1a0094540865b1c76230a029c04903820d443138053115219e427a80b1004a0e9482285691d261fa2029c1c106a2189c27e88ab0fd21f9433c80b1004a41142b48e9280931a4447f862b076223a47fe86710fce1eb439287d1118e01d4024805312da2c72029cffd150219dc029869501f20d440e2816a80a741d46d940498ce208e410e882712ee25f449d84d301ba2cca00ac1cd09823e9c6ce80150c6a0b041a5856f03d6468c0748c65138235445294015809201c4260803f088e22bc7d3803f00920f0c03884c1088e07347a48d471b3a000c2218f5d0bf2273c0bc85230dee005417682dd139230da024c03f0c6e351c6ce804900d601fc02985210a4602e40d2882080a700fc7d383d7098207346ce84430abe1b1c7bd81a8809300fc31b850707ce338c283803f0c6e0f9c6a38fa70982000c2218a7b148218dc07f8fdb0c3608a4029403f807e07340018443009238fc031846d018639f425089fd093e068c59b866700ca3bd433085f91ec6173a032c049039a071a031c049039a3e9c0e3404980060b7401f8049039a000c221806300f611b48ab8e7308de030c73e8329023a04a40cf812d00ca)) (q (ReplayFast.packedGroup 6 0x1a3c25280610232150c2ab88890f9e010c03c8f0908121ffc00e90ed14f219a42b480a304ea09bc8ef8435059a3c7c08b80510fd2332c4708fe0803b0b6c0fc82bf025621e43188699116236ea006c01900520b6c00780310d1e0014147800d03ea07b430080610a862ab4628858d1fd63c7465791b100660b62006c00f00323e9c01482db001a00c434784a5000a0a3c2ff8061155a155c2a7861f00a6012400e81d703b207740159009195e3c2441382d90fd202f2024c029001e00c400c800505b617fc030854f0aae014c0fb8fb700f22ab4444861f00a218bc01884a500520b6c007800d0d321f443d780191f4e016c0248f711ffa236c7f0405b80520b6c00780191f4e003401884a5114e1fa402d405180a221e202dc8c11fc1014e0148031001e006400282db0bfe44740304051920a1ffc027c131151d010e2e585c7057e198a018c0290032001454e82db005b0a3c301860103ea07b42c99136801f00a416d8019000a003c15386f3153a105c01881c7008600b4466860303e2056c3fa892080873cec7e34031801e006400280290de60b6c2188a9d0c06164c7ca402d80320014429400f80520b6c00c8005051e1324001900b0992376c0e382a70ac610c40308a690b16003a014c019000a1ea42d08029013e1392015c555155a1f847bf40298056010c0158019000a2c3c014402b9a8a00ac0258019000a16843d4828f0d1e00b40188431141225ec84840318d1e0a3c068402d826e2824218402b8056006400287a9005a00c40f88ee702ba41ca018c02d1a8a006400287a917ce17bc44f8ed120e610c40ae85fd14120594162402d803200140218029005a220c0184043803200143d485a10c5a2ab2018c00500321ea46a285a10aaa00a43448645027a033a016c00500320a3c016402b803200142d087a9014602dc015818f155a0b3421a8019000a16843d48555051e1fdc016d00709a200a2015c0b70146006400287a9087202dc0518019000a16843d48aad059a10d400c80050b421ea42aa8e4901a600a630187ff113d006600c800500521a34015802d057e165481c402d8ada1a341478f771a8a0a3c70381f108ce2b6c78385951c1646c486a819c805700a4002802d00560b6c301402b809e1a341478e07031a169c0188e91005600d2016c029005a00143468019051e1ffc7038043057e15d4876404398960e0462e89f1055100b6346828f05b6023c67d84cd08c615dc337402980a217f401482db0086023a014c28f00a2006401482c3005900a66a280510bfa216400c8005051e014c16882bf1c0e312c4f8802880a7009c02885fd0032014c0d582bb1b7e427a029c28f054e35f2028c58f00a2006487182c303da368c0a14051800a165400c8051001a312c1c08c5d0b1e1a3c0294051800a0b6c3228b0d1972039480f400f919a056c0078be6806702bc10640198d1e0a3c019858f0cde00cc00c91b1194d006600c80330b1e0a3c16c8fcb01520e6a019c28f005b20ec027802d088639aa016c28f000620ea00cc04f051e00b4747802d00320014001804f05b607dc30181188057013c0158e1903ee18dc591402d8b1e00142ca90ed0412171c2cb802d00de01c40558e9a805b163c1cd4019851e006434688df05aa46c4103868d051e0814016813710c500b6184803080330a3c00c8f3c80530e0462e4019851e1f1434782d6801b0d444e94005805a0064002868f051e00a400691b11e7d00360028323051e1a3c0068019005a00cc1b9802905b20b542de88050286368c41d4029801a1a3c1478029006702dc4078371103900a619190a1003600a414783730ada218c0018086805b00b424890bc805b001400c811f005a0c8c1b9856d0d1e02342b68669000641c2016c68f051e02ac79f4019800a0774017802b003a0c8c347828f1d6a00641b98cc1194e0d6200fcae91b5d006601580a5016a102c5808ae50c5e39b2006c00d0afa006411789be801b1a3c00690a114b2006c19185750ade1a0c8164019805e00747058323051e0dcc14c82070886124446f8fdf06b20b6c04990d8801b382c1478f3e800b0014197801f005a00cc1478b24800b006403a800d05720a3c00280a506e611f48248ee52289001603a82db00a2024c00691b100a20c1c209841107da01d415d82b9000a0b6c155805b0e8e009c0358393070e03240de8bcf191a026c553819904be28ca02dc1bf0826104420583ed05560dc4024874700b632042cf8c8280b70b7c1c681bd195a32940cc805b17da0bac5a480e31bae37445e3405b80d6097c0e882231b0e016c6e64051803200344078373051e033200cc075000a2c2c00682bb0d1e0a3c00c80459f9e127200cc075000a2c2c00691b105b6113c66a8602801b1a3c147800d091211f416c804506e602dc2e0400d800a01d416d8b0b001a0dc4300400d80320dca002c28f1dae001400c8045001a08240639192808b0a3c2448b310b7a464a00cc28f0b6616dc751400d80ce101421c800d1dae019c2028005008a0274347828f0d721af400c80b90242148c8c9805119fa15842e189bd13563eb450f4019805600640fb8ebb0869003676b8067080a003474c80b8801b01d476b8067080a0014022809d051e029c0909193040e16f42e185c52142201453e84eb091a0a9c023800d0362030c76e400d85b6) (ReplayFast.packedGroup 6 0x22b42a084a08067000c0148687004a1314016801f002e4384148803305e219a422681770c2a1b3c250817b16a226aa01bc00300521a1c01284c5005a007c00b90e105fe2df44d5829100660bc40bd8669089a05dc32f4033800600a43438025098a4384148866f05e212745cc81151b7100b6012801f1ece00a2012c003005200c43428955004a22f427b802d12ae00cc01b895b0c4201242e9829110d2071c17887b3009e1a9c5cc88050cde006421e80fa809f21a414886730fce1e3c41590cf01f2194455f8d0b08b60062024c02d12ae255401288bd09ee00dc018803312b6188433989170d0200a43428869038e1ecc14889e305e217a441182ff0fde18e48a14037806200cc0128049180500ce48b8025117a25544988b7d0f6a00b44ab84f712b6007c3108065028217a43a987f31a16365c58f402d92aa009445e8917105600c4014801f0bee15b4868802d126204ec4a9844b0dae27b2016c01f005200c42fb856d21a220ac0f881ed0522021a012c033010a006448b8955004a2df41868037006207c44ab89170d0220ac4aa801f12b618842f4804f12a643f43f9879718ea0e6478786390f82105c0f0802c809f00a40f8895712b617a42ba8685003e4104225866f140a44f461b836f0d42242201bc9310cea1a0447b8c7b12b61894668874f1f42144c09c8f6b12a500964158955005200c400f829110d212ac01289570bee15b48688a9e804b00c414889e30052256c4aa86850afe18842f4857505ca00944a98169050a145432a802d0a2244e401b86a50d4601da024c29109dd00ce69e8028806325644ad8031000600cc29c89168067000c17f8f2116f900c647b895b0c76000c0b489170bbe01ec10087c30e72086a00fc95b00521ae4316801f0bfa341c4ab85e909864384318862f050a05a41a984311826308c0808fe908421164483401f8c5a00c4148800300521a14019801f0cd216a402186a705e2127a021ce0b0522433c2bb87b1009601cc626401f8c5a00cc014868500620a44337800313c61af4318862f050a05a401b86a720de21a41788177008626ac00f86091e3d007e2258e0b05221874690822d045e0dc453e801f014232ec084816c803f26f400f4043800642147b2801e806f000c14890cf2342425c42d8fe5009602dc323902f143d00ce01486850062000c14889e30d72302c35440318c6218b44ab895b0bd205a4142802900062df41868bf1181217c43538a8910d204d4603402d929e10844aa402992ba00a4359802d18f60a44018862d03ea07b44ad8169011644dc4ac4031800604944ae402d800600b40f880251f2100b6014895d0006300c0e080e0805325740148003024900ae15a86528053257400181f111ee245c33e823712b5009e8138e1e803b28ec10b8a268033254402e886c801f0b745fe400d80d64152002c06b0da5000e00182db005a0032001c00510560064147800303ae35140828109001e00345928feb0b5617fa001c68f0032003c0068d45003a07c400185ff03de16ac800401d9a8a0064002828f1056007402581d7010e1f1200ec0051056351400c828f1e7a047c0258feb0e7d0066147868f05a646c423a800f001a3fac301400f801a0a3c344800f055207c402581e900320b5c16980e5236200d483785fc8033003c0f4828f0552012c00680191c16007436e4019801e00340f4828f0552012c0f880190d722c8c00e85fc8033003c00c80a7051e0aa402581e9001a02cc7e5801d8b562c9200cc689051e00646d882d480331a24356800f051e07c400682cb033616ac2fe400f850a0014007800d0556006416f90cf00961fec0fb873f039e00042fe81690b362f9442782570fd61cc200cc00502d2001400780190d12003414782ab003a0b5c56f87c504e21cfc2d8859b0b6e0c4484a804b17fe2fd40c38a4f0235007600780051fca365400c8e6f101e29ac344800d051e0b2c0d58ecd00023ca413a8be503a2007472e8bff05562fd474880371e7e0c645f9401d8bfa003200cc00f0d120a3c7ee82d2801f00144158136801b00144ad800d0bd2255c0f881ed03ea0084147800f05b6021c847400f800a256c00685e912ae008409b400d800a256c147800f0d22003400e801903e20aa44ab80270c42298c3da88ab105622f44ac84fb02ca254200ec00f000a256c00e82a7001a003c002895b10d20a140b48099151e013c09a82bb057e2d9c613892f038e15442a3818118521afc30f86c11e050036007800512b621a400682a700520a140b488f70132442c15f86390c7645144ac4029801e00144ad801d851e07a40f781f112ae18845318bef12b1003600780050cf21a4400688692296351400c895101f2012c08281e90d2e044c4a9400f801e0074002895c803b0014147868905b6191480f86ab0032012c082881703d21c5475a400f803a001400788d4803b00140ac895d001f0b6c322800e80330a140b48bfc801f001416d8869038e1ecc5bb400d800a21a4007800d1a723f1a007c4c90d1e110c0018ddb127241c2006cc5d054e309458c8fd3057e30e481391d300ed001601482a70062003c0148019000a0a3c006801d155a018473881f10ada0a1453288b100661afc2ac802a80671544015ccaf14a1007601482db0c5a180c0028019001e003431686bd0d72187c01482db0062))) (q (q (ReplayFast.packedGroup 6 0x413c51740698c5e10c2033c0251c160a4402d869d022a1a8c35f85930bfa2e646328f810cde002c0c680e30aba009402d800b010a0a4434e8115031a00f436785930bfa2e64337808118ca091430f82a70d46382c03f800f0106071c10e806b116a01a40339059014f33240ad407f848a002c89c807b0c3a34fc03f89910186027c3ea88b1181901fe03f8c0f0196308203fc01f1161016e058807f004a433c02d82911c1617f467786850aee063203fc0b100fe000c854800117f2085405340b1800642a40f88595050a015416488b117f2029e0618bf280ff000c4a680b080ab009400180551a7a01fc0e3409588da0632038c025000642a43428069017e0094148800305e2382c35382a700d607a4024406b804a1a9c1538b9914fa07bc0244069804a0a445ae86a700162d940c680c316c1019e0e3867317ce275a032c273016e02cc05182a1146a15d41dc868b13f2187201fc62f012a15d4004861b0c7208742ee403381361e32018c0c701a900a689d82f0802b14d413f89d905262772007c29100e1002e018800b0052013c00a800b0062000c3018065050a003a00ac00b006200fc00a81ba80432da40e481310e6a2a4200bcb491956133c652400b8062000c16e8031002e36747a080670015005e0188003002e18cc1a680a700420b74019402188ee005e086803100d6110c1528069069611b415380d301b6008405a80c1002e311c4f68a74804300847f840698062000c7d3843100ce01a2069c595054e034c218806718ad01a616e81c700d22dc205acaf1025e314a053d0b700621802041c02f053a34a40ec884322c901c6421916505e901b60d18096806300c426180030d0e020c0af844300da0c8c05a8cdc80db00c40728ef90d7617f45c740318986000c343808302be110c0ca837100623be435d8d4f171e0a8c68940318986000c343808302be0dc42218107021e0394237901300da01c40538fdb093a38ac6968031161d020e34384c3000641740758f3b20be1af404180ef01d2084c46c8f0e81d3130c82f8f3b01d6039434380030311039626180e501d6165479d40e58d0e130c0018443021e041c0af8c1519f102d605a873521f5038e246847b007901ce7db807281c300d41178c870c36103c6bb407580ea220206dc00301c2174c16e80da81c343bc3ff40db8982036a06ed085114210e206dc0d300421ac403580dd018e311c202832319ba346c6ce8d470886036c16480e52025037604e80d281b7110c6a38d9d0a96156c4f7829914d9034e358806b01b6034c62e8b3b0a96156c00189ee81a7034c4fb40db98ae027c85540d5819e315a069c6b108da01ac0988a96802f0df400b40d186f2005a067c37f002d03361c0801681970e1c00b405780ae005a064c393002d031e1c1801681870e2c00b40c1871e005a05ec5e5002d02e61c68016815f12bc00b40ab8846005a04fc391002d02761ca80168137129c00b40998be6005a04bc4cb0a5100b6271802c812b0ea4016409389ae00b2047c14d005902360a4802c8117141401640838a0200b2040c44b0059009e61c802680f70cc40bb40799b4611aa021c56d0085016e193805a80eb15fc442406f8676005a014c02913110096014802480d700a443c406980522332033c02907d50196014890480c318c42ba822521a6191c13b405f8672005a02ecc8f07ee01a202dc4671519015614890cf02ce4392024c8b5116100f637980168053000c0144033802e1664473889f0ae215b476b402b8a0600b2014c02900aa00ac02485950a7e1ff40fa8da303da32cc0f88691002e180401e805b0cf21a543e9805d11d6228c01980930fd100ce0f881ed0c5a19c41b3803311f20254478405d8d2207c4142827f00b9016e2ca853f00b501762ca82dd20e5016e33c86950fa607c43dc81f51b4607b4659862d0ce2240c49288cb0066017c49f809512cd012602a802b005207b40fa862d0ade368c0f886711a963abc87983351716335402d89671206032c465850f04d63c44024405b80520154015869103e219e434a87d70db20a142b78eaf002e016c47c85a5148a261c480405b84fe003a02ac5f5002d00f631685af158900ae4d880291b4607c434880170cf2006425686930fa21e2c015803d1e0e117c0498348807b07d4687801903da021c2b783e10c0213c4016402b8cf2005c0148019095a1a4c3eb86d90fa21e2c3bd8745136207c43488017050a0eac01e88f912ce09fc0158bfd0126429201ec62d0ade07c455084f906721dfc01683bd0f72025c7aa4029805200f40e0883f002e00a400c833d095a00f402a8679038217ac348808306a62c0c16e8b47061a244c6164055802e00a42f5802d00aa006425686db03a50156014803d002e070434882dd010631547bc84491e562e5c84080810c0618c402a8aad1619014e10b8c4a80a31ea400b404f8bde005a026c4b5002d01262b7862d036e3eb4060891c8067367c3e88751061e00cc58f4037867a005a019c639009900c62618fa702ae3672016c01700ba21ba014c01700ba21ca012c879003f017400bc02d005200944d9801f0d0e13148708017006600c42ba816f121219ba019c00300660c3401b8029004a131400f80170d921afc87088690cd2113402781770cbe0122027c029089e00942628003091e38cc42681228093) (ReplayFast.packedGroup 6 0x3346344027804e026c00c403b8006001a013c025000a0114001852b010a00040248fdb004e00ec84c804d172a1a9c025404d800603d429581b51baa3cbc04585110a2a34d402f891280770094001800118d62a645bd869f0d4e11fc09891230075009e06b802680970094022800500021a7c001847f2246007c01d4049800a0114001852b009a0124635804b156501260018049004a1a1c0018a9915f231b409380c7007631a423e91228093012407a404d804a0004353809118d6012e81e8b148093224c0ed403b800603d401d8bc0808b000c0114043800642a2020c21918d900ee10b8c6c80630a9c000402f80060014011803115620094000801f005e31ac3538c6d01322252017c09d018603340178c6c806300940018023000a4384262801f01ea31ac06180cd005f31846ee8c68802302bc02680108057086454d40218132013c44c401b804a08446d6866919210036064800c802f034464d4015802a005c06480b918f2133c5a14017819202e463f4015968a032c00b400d8196033c63b40018006008c00a800b003630b40008c310192033c61b8ddd185d00060068ed10046003400a90a715ae000200dc01b0046005400680d1019602e46178c31186e3b442db80bf17e1006e0118015001a08440008021185a032c00d4021802a008c0108c2f0016337c61880c91bba30da010c00d042200040118015019e006e6188ed1214d003600680b300360c3486782911ec6023c025808d00160442006c01b016e02cc0518015001a30e4010802b000209945f88219146a30dc2db8439185e033c618402b804a02dc0518015001a251c8538439005e0a146188c33083e00ac3508cf4805f02dc0518015001a10e404f8c30803700bc00d800d0a2a21c2017c0b3016e003404b8015186a099c6aa89408037003461c80b30036008e002830c8037008400ac003000a003e00f80f4801b2c3c012400580260094007829100060bc40ac800d008642a484f893d054e438400280c715ba015c0678bdf002a0d7487240159026037c5a687e3037100160128043001e000c854909f054e204c870829105e2001400a8b4d0fc6085c0ac802301be440c3878d5d007603f200ac291000643748724005804a010c00780032152427c153881321c21a1c14882f1001a382c05080a5017642144918f63125e1a940a2808d04ba44e404b84a30cca11348c38cd51f9a10c402e80150046065c06f82af0009005605e804f1309003e0128687004a0a4400d804321c2000c178800d2152003c25190db1ec6178400a801380260a1200ac1c7169a204c49e89210132031400a802322061c5c388876f005e070c0ff818b125900be10a8c1e80470854575401595ba2eb45ed818b220609f4388892c801f0094148801b0086433c87081c701da021400182f1001a42a47058665089e1134040805b1f0233540078dd31a7e2d3441787e3124223240ad884920b218ec00a401b804a0034021800321520a9c35586c90002014c84f8775006100360128291008a1a1c771804321c2002c0018e0b054e006c7c08cd514b600341b880231dca11f4683802f0082439404483bf004a010c14290e100160a4400182f12152224403b88b1083e2644439806f181901060128e0b052201143438ee3054e006c7c08043001a33540118ee508fa0a1468380810b724384005808500060bc485488b50092217475e8b4d0082003c82c858702b5010635d86b900b23e5c7db8d3f02960382017c81f015a10e4218807d00b5008e0218003215215d4845400d804a0a4402286871dc6382c00d8cd5054e3e0402190e100060bc48548373016e0fb445090271bf20c4c3f188b11a7e064c5d68c0915d62d34020800c8037009402282a70086438400580850d0e0a4400182f12152113c07b808f028a071c00d80a508220dc4011849d0fc62d3425288c9124221c4055851880370094343802f05223b8c705801b18e615d41b940138006004a022c0250086000c85482911c16433c34386af1dc611f45e180e71ec6374c84f4043804a0a4402286a7219e012c34d80951c16000c033805500d219bc2d98577008601447678aad015a3d8a02ac02500ce17dc02286a70522433c34d809500aa1a8400190a91c161ec433780710d7e01cc42d8f1f04ea2cc469b4067804a011435390cf0d42382c033806b121a01c60258175217501ae012804505221a6c337858b0bf9019e02280670bf901a633484652001019e01282910d4e433c025869b0d42164c2c586bf0cde118480040458522000c178804480b706447b14045804a0a4402d869d022a002c3518e0b031a019c35e8069007a1b3c0228669089e33542fe808100d60dc46698d770c2901ae012805b05221a74005818d00ce01a401e8045022a382c2278cd50bfa1b3c35e806b00f63c3a035c0251c160a4402d869d022a0a9c005818d00ce01a401e8045089e3e041428cd50bfa13a40158509038e22d40078ebd10ba012482c821d014e01c2022c115008901a601286bd0522016c34e81150d46000c034806b0a12037405689ab02f60644081406b8862456c6718f6303221272034c0251ece334c2184067804a016c15382910d3a04543518e0b0d7e164c2fe8b9918ca19bc7c0806700d203cc03591391c4a0612035c02501020a4463286bf000642a4007882d0c12)) (q (ReplayFast.packedGroup 5 0x1e003800300b200c46a98a3515ae075c0248053015202dc0058047002641bc53e80350cc616f44a18097227e024c00487e08027011c0018ad70152075c51a8059010d002e0018007003e010c07a830d0026006400a800b11622b845af8a2d01be062c19b400b8016000c00f804301ea0c340098a3500a6012402c9153049607c431b8a2b002d004e0018da0800f007c0018025000e004c07a4007804600c401282850466000c4a6801f000e090c00e802115362bfc5bf803916f205840b14021804a25ac00f8020804b001400f800301ea0c344974023803e000c43b88610a7221d2000c00115ad006e00180288033001c0018a34802f10c40254015806200ac544401180160062006c01f10ed00060328000801300ec00040078016001c004809f004d001e0008011000e01040048045001a0d4c01e85b7179643240008007001a01141a98041001200f42db828519da29c44528b8700c100460038045001a007c03a400d801a071c284862f00a100360008007009a44e2004c00b000203640038cf3008201240048fb10019002600884050d86015c0008007050a011402080150012000c002802300b6030c6034009802a0004003828501b200442d785a90082000c002802302e6005c0788008802f2b8c6078c01025e03d200ac001000e33cc00885af008a0134020802f116600dc52d8003004622c40578c62802300040038cf300820124006c0031371001e000800d000e155c716803b227240d2006c01100a6071c00d8511011605c400b8b09001a236400a401b8006014c61c8ad70002001c0028025002200ec02485751c961afc2e485cd0c0e12041a98b3102e600b41518089003501661508000809f022c7ab401b861a006c025c04b019602e4636404b98c20324633401b87c603d43ea89128023000c03c40078006001c0f78195000e0124027804b038e15d40f488171e0a29f2003c00b00060124027804b000e1b0c0c78409080a006c2e54007800601240278285009630e402c80050022017c0038c0901823012008c2851162004456b807680bf30840648c26802f409c036400d800200f4020800d002d00b600a802c805306ac014830c80b342147744007800e016202ec04d0001005e02e80b9002d017664080c718e1016e84c803716650096261802480b304cc01240579106009202ac8d30049014e870802480a33d34012404f8d520092026c6a30049012e364802480931a1401240458bee0092020c6a7004900ee3528024805f018c012402780020a9c0178005008a000c013803b001e00940008c6b180a1a9c020403b808a000c01d8c05043208546368bc102a6) (q (ReplayFast.packedGroup 2 0xcc4384009803e003400188610002174c008853910ea011443980370c4219d40028865001221ac27c8d0c8013000c4308681051a18bc01f8009136a212a003c007009d0026669800780ba000600f8003000e2d0400d89ab01ea00044978031050a090c029889302fa1f6c4254001800e000c8a98fdb0001) (ReplayFast.packedGroup 1 0x3000a003c0068001000a000c00f88650022218429c8875008a21cc01b800905f2413442b800700aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30814 : (runProg 6 (evenMask 217) (s30814,get4 s30814 0) p30814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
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
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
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
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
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
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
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
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h28 h32 h63 h64 h76 h82 h84 h90 h94 h96 h100 h107 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30814 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z3998 u32 32) u76 76) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z926 20),Z6909,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1997 7),Z7697,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨⟨Z290,(R (R Z4843 u76 76) u100 100),Z290,Z290⟩,⟨(R Z1206 u32 32),Z7100,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u107 Z2220 107),Z7810,(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R Z464 u26 26),(R (R Z5242 u32 32) u96 96),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u63 Z1566 63),Z7265,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u126 Z2380 126),Z3390⟩,⟨⟨(R Z702 u94 94),(R (R (R Z5635 u32 32) u96 96) u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u4 Z1827 4),Z7461,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2581,Z3689⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4372 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1046 u53 53),Z6944,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2044,Z7723,Z2044,Z2044⟩,(R u62 Z2783 62)⟩,⟨⟨(R u71 Z320 71),(R (R Z4901 u76 76) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z7147,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u107 Z2240 107),Z7831,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3114⟩,⟨⟨(R u107 Z538 107),(R (R Z5437 u32 32) u96 96),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u1 Z1675 1),(R Z7297 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u107 Z2432 107),Z3447⟩,⟨⟨(R u71 Z739 71),(R Z5670 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1897 u53 53),Z7572,(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z2623,Z3754⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4662 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z1109 82),Z7018,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u57 Z2093 57),(R Z7746 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u63 Z2843 63)⟩,⟨⟨(R u7 Z337 7),(R (R Z4981 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1376,Z7185,Z1376,Z1376⟩,(R u107 Z2269 107),(R u63 Z3231 63)⟩,⟨⟨Z621,(R (R Z5519 u32 32) u96 96),Z621,Z621⟩,⟨Z1734,Z7370,Z1734,Z1734⟩,Z2484,Z3521⟩,⟨⟨Z799,Z5741,Z799,Z799⟩,⟨Z1950,Z7600,Z1950,Z1950⟩,Z2657,Z3826⟩⟩,⟨⟨⟨Z194,(R (R (R Z4800 u32 32) u76 76) u96 96),Z194,Z194⟩,⟨(R u7 Z1149 7),(R Z7058 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2163,Z7771,Z2163,Z2163⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u1 Z392 1),Z5015,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1461,Z7239,Z1461,Z1461⟩,(R Z2344 u125 125),Z3351⟩,⟨⟨Z663,(R (R Z5600 u32 32) u96 96),Z663,Z663⟩,⟨Z1768,Z7436,Z1768,Z1768⟩,Z2503,Z3635⟩,⟨⟨(R u65 Z851 65),Z6885,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1971,Z7627,Z1971,Z1971⟩,Z2674,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4018 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z961,Z6920,Z961,Z961⟩,⟨(R u71 Z2013 71),Z7703,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u117 Z2749 117)⟩,⟨⟨Z295,(R Z4853 u76 76),Z295,Z295⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z7119,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R u107 Z2224 107),Z7814,(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u90 Z483 90),(R Z5248 u100 100),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1591,Z7270,Z1591,Z1591⟩,(R u126 Z2388 126),Z3417⟩,⟨⟨(R u7 Z707 7),(R (R Z5641 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1832,Z7466,Z1832,Z1832⟩,Z2589,Z3696⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4423 u32 32) u96 96) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1056 117),Z6964,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2053,Z7730,Z2053,Z2053⟩,(R u62 Z2790 62)⟩,⟨⟨(R u71 Z325 71),Z4930,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z7153,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2254,Z7844,Z2254,Z2254⟩,(R Z3118 u122 122)⟩,⟨⟨Z550,(R Z5447 u100 100),Z550,Z550⟩,⟨(R u65 Z1695 65),Z7303,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2451 u127 127),Z3470⟩,⟨⟨(R u71 Z746 71),(R (R Z5699 u100 100) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u117 Z1905 117),Z7581,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2642,Z3760⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4736 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z1121 82),Z7037,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u121 Z2119 121),(R Z7751 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4986 u32 32) u96 96),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1381,Z7193,Z1381,Z1381⟩,(R (R Z2294 u76 76) u100 100),(R u126 Z3302 126)⟩,⟨⟨Z635,(R Z5563 u120 120),Z635,Z635⟩,⟨Z1744,Z7390,Z1744,Z1744⟩,Z2488,Z3550⟩,⟨⟨(R Z808 u96 96),(R Z5844 u120 120),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1954,Z7607,Z1954,Z1954⟩,Z2661,Z3831⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R (R Z4826 u32 32) u76 76) u96 96) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),Z7064,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2173,Z7777,Z2173,Z2173⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z421 65),Z5036,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1485,Z7244,Z1485,Z1485⟩,Z2348,Z3359⟩,⟨⟨Z670,(R (R Z5609 u32 32) u96 96),Z670,Z670⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z7444 u28 28),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,Z2507,Z3645⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z6890,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1975,(R Z7647 u28 28),Z1975,Z1975⟩,(R u20 Z2679 20),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4030 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z968 u84 84),Z6925,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2021 71),Z7709,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u117 Z2761 117)⟩,⟨⟨(R u7 Z305 7),(R Z4862 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z7128 u28 28),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u107 Z2230 107),Z7819,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3071⟩,⟨⟨(R Z488 u76 76),(R Z5265 u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1603 u96 96) u127 127),Z7276,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R u126 Z2394 126),Z3425⟩,⟨⟨(R u7 Z716 7),(R Z5653 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u4 Z1836 4),Z7472,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2598,Z3725⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4452 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1070,Z6985,Z1070,Z1070⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z7736 u28 28),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨(R u71 Z329 71),(R Z4963 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1359,Z7158,Z1359,Z1359⟩,⟨Z2258,Z7851,Z2258,Z2258⟩,(R Z3123 u122 122)⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5509 u32 32) u96 96) u100 100),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1703 65),Z7325,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2463,Z3500⟩,⟨⟨Z754,Z5711,Z754,Z754⟩,⟨Z1924,(R Z7589 u28 28),Z1924,Z1924⟩,Z2646,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4743 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),Z7045,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),(R Z7757 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z2899 u64 64)⟩,⟨⟨(R u71 Z362 71),(R Z4994 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1387,Z7198,Z1387,Z1387⟩,(R Z2316 u61 61),Z3321⟩,⟨⟨Z647,(R (R (R Z5588 u32 32) u96 96) u100 100),Z647,Z647⟩,⟨Z1758,Z7415,Z1758,Z1758⟩,Z2493,Z3591⟩,⟨⟨(R u1 Z823 1),(R Z5860 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1960,Z7612,Z1960,Z1960⟩,Z2665,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4831 u32 32) u76 76) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),Z7073,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2183 u122 122),Z7798,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u65 Z428 65),(R (R Z5222 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7252 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u62 Z2358 62),Z3376⟩,⟨⟨Z682,(R (R (R Z5614 u32 32) u96 96) u120 120),Z682,Z682⟩,⟨(R u107 Z1808 107),(R Z7448 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u121 Z2541 121),Z3656⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z6894,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u7 Z1984 7),(R Z7688 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u20 Z2684 20),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4104,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 (R u4 Z989 4) 20),Z6937,(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨Z2035,Z7714,Z2035,Z2035⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨(R u7 Z316 7),(R (R Z4891 u76 76) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1276 121),Z7140,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2236 107),Z7824,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R (R Z517 u3 3) u43 43),(R (R Z5432 u32 32) u96 96),(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨(R u1 Z1663 1),Z7288,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u63 Z2415 63),Z3441⟩,⟨⟨(R u7 Z723 7),(R Z5661 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1871,Z7484,Z1871,Z1871⟩,(R Z2607 u122 122),Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4487 u100 100),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1101 u18 18),(R Z6999 u28 28),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z7741 u28 28),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,Z2825⟩,⟨⟨(R u71 Z333 71),Z4972,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1372,Z7170,Z1372,Z1372⟩,Z2262,(R u126 Z3201 126)⟩,⟨⟨Z599,(R (R Z5514 u32 32) u96 96),Z599,Z599⟩,⟨Z1723,(R Z7357 u28 28),Z1723,Z1723⟩,(R Z2479 u64 64),Z3510⟩,⟨⟨Z780,Z5732,Z780,Z780⟩,⟨Z1935,(R Z7593 u28 28),Z1935,Z1935⟩,Z2651,Z3789⟩⟩,⟨⟨⟨(R u20 (R u4 Z158 4) 20),(R (R Z4772 u76 76) u100 100),(R u20 (R u4 Z158 4) 20),(R u20 (R u4 Z158 4) 20)⟩,⟨(R u7 Z1143 7),Z7050,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2157,(R Z7762 u28 28),Z2157,Z2157⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z369 71),Z5005,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1393,Z7222,Z1393,Z1393⟩,Z2334,Z3335⟩,⟨⟨Z652,(R (R (R Z5593 u32 32) u96 96) u100 100),Z652,Z652⟩,⟨(R Z1762 u100 100),Z7421,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2499,Z3613⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z6405,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1965,Z7616,Z1965,Z1965⟩,(R u20 Z2670 20),Z3863⟩⟩,⟨⟨⟨Z269,(R (R (R Z4836 u32 32) u76 76) u96 96),Z269,Z269⟩,⟨Z1182,Z7078,Z1182,Z1182⟩,⟨(R Z2188 u122 122),Z7803,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z440,(R (R Z5236 u32 32) u96 96),Z440,Z440⟩,⟨(R u62 Z1509 62),Z7260,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u62 Z2365 62),Z3384⟩,⟨⟨Z691,(R (R Z5627 u32 32) u96 96),Z691,Z691⟩,⟨(R u4 Z1822 4),Z7454,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u121 Z2548 121),Z3670⟩,⟨⟨Z917,Z6898,Z917,Z917⟩,⟨(R u7 Z1992 7),(R Z7693 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z2713 u100 100) u120 120),(R Z3895 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3999 u32 32) u76 76) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z943 u3 3),Z6911,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u71 Z2007 71),Z7698,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨⟨Z291,(R (R (R Z4846 u76 76) u100 100) u120 120),Z291,Z291⟩,⟨(R (R Z1229 u84 84) u96 96),Z7102,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u107 Z2221 107),Z7811,(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z466 u26 26),(R (R (R Z5244 u32 32) u96 96) u120 120),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u63 Z1571 63),Z7266,(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R u126 Z2382 126),Z3412⟩,⟨⟨(R Z703 u94 94),(R (R Z5636 u32 32) u96 96),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u4 Z1828 4),Z7463,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R Z2582 u18 18),Z3690⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4376 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1049 u53 53),Z6960,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2047,Z7725,Z2047,Z2047⟩,(R u62 Z2786 62)⟩,⟨⟨(R u71 Z321 71),(R (R Z4924 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u90 Z1317 90),Z7148,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u107 Z2241 107),Z7834,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3115⟩,⟨⟨(R Z540 u76 76),(R (R Z5438 u32 32) u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1689 65),Z7298,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u107 Z2434 107),Z3449⟩,⟨⟨(R u71 Z740 71),(R Z5691 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1899,Z7575,Z1899,Z1899⟩,Z2632,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4684 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1114 82),Z7020,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7747 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R Z2848 u53 53)⟩,⟨⟨(R u7 Z338 7),(R (R Z4983 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1377,Z7189,Z1377,Z1377⟩,(R u107 Z2271 107),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z625,Z5535,Z625,Z625⟩,⟨Z1735,Z7372,Z1735,Z1735⟩,Z2485,Z3524⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5750 u120 120),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1951,Z7602,Z1951,Z1951⟩,Z2658,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4810 u76 76) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),Z7059,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2164,Z7772,Z2164,Z2164⟩,(R u121 Z2955 121)⟩,⟨⟨(R u1 Z398 1),(R Z5018 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1469 u61 61),Z7240,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R Z2345 u125 125),Z3352⟩,⟨⟨Z666,(R (R Z5601 u32 32) u96 96),Z666,Z666⟩,⟨Z1771,Z7437,Z1771,Z1771⟩,Z2504,Z3641⟩,⟨⟨(R u65 Z853 65),Z6886,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1972,Z7628,Z1972,Z1972⟩,(R u20 Z2675 20),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4020 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z964 u84 84),(R Z6922 u28 28),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2016 71),Z7705,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u117 Z2755 117)⟩,⟨⟨Z296,(R (R Z4856 u76 76) u120 120),Z296,Z296⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z7123,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R u107 Z2225 107),Z7815,(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z484,(R Z5250 u100 100),Z484,Z484⟩,⟨(R Z1600 u96 96),Z7273,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u126 Z2390 126),Z3420⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5644 u32 32) u96 96) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u4 Z1833 4),Z7469,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u82 Z2590 82),Z3708⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4424 u32 32) u96 96) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1058 117),Z6969,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2055,Z7732,Z2055,Z2055⟩,(R u62 Z2792 62)⟩,⟨⟨(R u71 Z326 71),(R (R Z4953 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1341,Z7154,Z1341,Z1341⟩,⟨Z2255,Z7846,Z2255,Z2255⟩,(R Z3119 u122 122)⟩,⟨⟨(R u4 Z551 4),Z5481,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u65 Z1698 65),Z7320,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2454,Z3471⟩,⟨⟨(R u71 Z748 71),(R Z5700 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u117 Z1911 117),Z7584,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2643,Z3762⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R (R Z4738 u32 32) u76 76) u96 96),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1126 u94 94),Z7038,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7752 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z2884⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4988 u32 32) u96 96) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1384,Z7194,Z1384,Z1384⟩,Z2295,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨Z641,(R Z5569 u120 120),Z641,Z641⟩,⟨Z1746,Z7393,Z1746,Z1746⟩,Z2489,Z3575⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5850 u120 120),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1955,Z7608,Z1955,Z1955⟩,Z2662,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4827 u32 32) u76 76) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),Z7070,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2175,Z7787,Z2175,Z2175⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z5209 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1487,Z7246,Z1487,Z1487⟩,(R u62 Z2351 62),Z3372⟩,⟨⟨Z678,(R (R Z5610 u32 32) u96 96),Z678,Z678⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z7445 u28 28),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,(R u57 Z2509 57),Z3647⟩,⟨⟨(R u82 Z897 82),(R Z6891 u28 28),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1976,(R Z7650 u28 28),Z1976,Z1976⟩,Z2680,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4038 u76 76) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z969,Z6928,Z969,Z969⟩,⟨(R u71 Z2022 71),Z7710,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u117 Z2764 117)⟩,⟨⟨(R u7 Z306 7),(R (R Z4865 u76 76) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z7130 u28 28),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u107 Z2232 107),Z7820,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3092 u64 64)⟩,⟨⟨Z493,(R Z5300 u120 120),Z493,Z493⟩,⟨(R (R Z1604 u96 96) u127 127),Z7278,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,Z2401,Z3427⟩,⟨⟨(R u7 Z719 7),(R Z5655 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u4 Z1837 4),Z7477,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u82 Z2599 82),Z3727⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4470 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,Z6990,Z1076,Z1076⟩,⟨(R Z2078 u100 100),(R Z7737 u28 28),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z330 71),(R (R Z4966 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1363 u28 28),Z7163,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2259,(R u62 Z3192 62)⟩,⟨⟨Z559,(R (R Z5510 u32 32) u96 96),Z559,Z559⟩,⟨(R u65 Z1704 65),Z7326,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2472,Z3501⟩,⟨⟨Z758,Z5712,Z758,Z758⟩,⟨Z1925,(R Z7590 u28 28),Z1925,Z1925⟩,Z2647,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4746 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),Z7046,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),(R Z7759 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z2900 u64 64)⟩,⟨⟨(R u71 Z363 71),(R Z4995 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1389,Z7200,Z1389,Z1389⟩,(R Z2318 u61 61),Z3322⟩,⟨⟨Z649,(R (R (R Z5590 u32 32) u96 96) u100 100),Z649,Z649⟩,⟨(R Z1759 u100 100),Z7416,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2495,Z3596⟩,⟨⟨(R u1 Z825 1),(R Z5866 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1961,Z7613,Z1961,Z1961⟩,Z2666,Z3860⟩⟩,⟨⟨⟨Z247,(R (R (R Z4832 u32 32) u76 76) u96 96),Z247,Z247⟩,⟨(R u71 Z1174 71),Z7074,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2185 u122 122),Z7799,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u65 Z430 65),Z5229,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7253 u28 28),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u62 Z2360 62),Z3378⟩,⟨⟨Z683,(R (R Z5615 u32 32) u96 96),Z683,Z683⟩,⟨(R Z1814 u100 100),(R Z7449 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z2542 121),Z3661⟩,⟨⟨(R u82 Z909 82),Z6895,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u7 Z1986 7),(R Z7689 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u20 Z2685 20),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4200,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u28 28),Z6938,(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,⟨Z2036,Z7715,Z2036,Z2036⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4892 u76 76),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u121 Z1277 121),Z7143,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2237 107),Z7825,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3105⟩,⟨⟨(R (R Z518 u3 3) u43 43),(R (R Z5433 u32 32) u96 96),(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨(R u1 Z1666 1),Z7290,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2423 u43 43),Z3443⟩,⟨⟨(R u7 Z725 7),(R Z5665 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1893,Z7486,Z1893,Z1893⟩,Z2613,Z3750⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4490 u100 100),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u82 Z1103 82),Z7007,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z7743 u28 28),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,(R u63 Z2830 63)⟩,⟨⟨Z334,(R Z4976 u120 120),Z334,Z334⟩,⟨Z1373,Z7173,Z1373,Z1373⟩,(R Z2264 u43 43),(R u126 Z3202 126)⟩,⟨⟨Z609,(R (R Z5515 u32 32) u96 96),Z609,Z609⟩,⟨Z1724,(R Z7359 u28 28),Z1724,Z1724⟩,(R Z2480 u64 64),Z3512⟩,⟨⟨(R Z782 u32 32),Z5736,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1937,(R Z7594 u28 28),Z1937,Z1937⟩,Z2652,Z3821⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),(R Z4774 u76 76),(R u20 (R u4 Z160 4) 20),(R u20 (R u4 Z160 4) 20)⟩,⟨(R u7 Z1145 7),Z7051,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2159,(R Z7763 u28 28),Z2159,Z2159⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z370 71),Z5006,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u90 Z1424 90),Z7223,(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2336,Z3337⟩,⟨⟨Z653,(R (R (R (R Z5595 u32 32) u96 96) u100 100) u120 120),Z653,Z653⟩,⟨Z1763,Z7427,Z1763,Z1763⟩,Z2500,Z3620⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z6409 u28 28),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1966,Z7621,Z1966,Z1966⟩,Z2671,Z3864⟩⟩,⟨⟨⟨Z270,(R (R Z4838 u76 76) u100 100),Z270,Z270⟩,⟨(R u20 Z1183 20),Z7080,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u107 Z2216 107),Z7806,(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u57 Z3020 57)⟩,⟨⟨Z453,(R (R Z5237 u32 32) u96 96),Z453,Z453⟩,⟨(R u62 Z1510 62),Z7261,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u62 Z2367 62),Z3385⟩,⟨⟨Z693,(R (R (R Z5629 u32 32) u96 96) u120 120),Z693,Z693⟩,⟨Z1823,Z7456,Z1823,Z1823⟩,(R u121 (R u117 Z2550 117) 121),Z3672⟩,⟨⟨(R u20 Z919 20),Z6899,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u7 Z1993 7),(R Z7694 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z2714 u84 84) u120 120),(R Z3974 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4002 u76 76) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z956,Z6912,Z956,Z956⟩,⟨(R u71 Z2010 71),Z7700,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u117 Z2746 117)⟩,⟨⟨Z293,(R Z4849 u76 76),Z293,Z293⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z7103,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u107 Z2222 107),Z7812,(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u90 Z472 90),(R (R Z5245 u32 32) u96 96),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1574 u32 32),Z7267,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u126 Z2384 126),Z3413⟩,⟨⟨(R Z704 u94 94),(R (R Z5638 u32 32) u96 96),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1829,Z7464,Z1829,Z1829⟩,(R Z2584 u18 18),Z3691⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4380,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1053 117),(R Z6961 u28 28),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2048,Z7727,Z2048,Z2048⟩,(R u62 Z2787 62)⟩,⟨⟨(R u71 Z322 71),Z4926,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z7149,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2242,Z7835,Z2242,Z2242⟩,Z3116⟩,⟨⟨Z547,(R (R (R Z5440 u32 32) u96 96) u120 120),Z547,Z547⟩,⟨(R u65 Z1692 65),Z7299,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u107 Z2438 107),Z3456⟩,⟨⟨(R u71 Z742 71),(R (R Z5695 u100 100) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1902,(R Z7578 u28 28),Z1902,Z1902⟩,Z2635,Z3757⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4688,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1115 82),Z7029,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u121 Z2115 121),(R Z7749 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z4984 u32 32) u96 96),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1378,Z7191,Z1378,Z1378⟩,(R u107 Z2274 107),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z631,(R Z5548 u120 120),Z631,Z631⟩,⟨Z1736,Z7375,Z1736,Z1736⟩,Z2486,Z3528⟩,⟨⟨(R Z806 u76 76),Z5762,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1952,Z7603,Z1952,Z1952⟩,Z2659,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4813 u32 32) u76 76) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),Z7060,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2166,Z7773,Z2166,Z2166⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z415 65),Z5019,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1470 u61 61),Z7241,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R Z2346 u125 125),Z3353⟩,⟨⟨Z667,(R (R Z5603 u32 32) u96 96),Z667,Z667⟩,⟨(R (R Z1787 u3 3) u43 43),Z7440,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,Z2505,Z3642⟩,⟨⟨(R u65 Z854 65),Z6888,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1973,(R Z7633 u28 28),Z1973,Z1973⟩,(R u20 Z2676 20),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4022 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z966 u84 84),Z6923,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2018 71),Z7707,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u117 Z2757 117)⟩,⟨⟨Z297,(R Z4860 u76 76),Z297,Z297⟩,⟨(R u57 Z1248 57),Z7124,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2226 107),Z7817,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u90 Z485 90),Z5258,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1601 u96 96) u127 127),Z7274,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R u126 Z2391 126),Z3422⟩,⟨⟨(R u7 Z713 7),(R (R Z5645 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u4 Z1834 4),Z7470,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u82 Z2593 82),Z3710⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4427 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1064 117),Z6983,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2058,(R Z7733 u28 28),Z2058,Z2058⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨(R u71 Z327 71),Z4958,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1352,Z7155,Z1352,Z1352⟩,⟨Z2256,Z7848,Z2256,Z2256⟩,(R Z3120 u122 122)⟩,⟨⟨Z553,(R Z5485 u120 120),Z553,Z553⟩,⟨(R u65 Z1700 65),(R Z7322 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2459,Z3472⟩,⟨⟨(R u71 Z749 71),(R (R Z5705 u100 100) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u117 Z1914 117),Z7586,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2644,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4739 u76 76) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,Z7042,Z1129,Z1129⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7753 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z2888⟩,⟨⟨(R u7 Z343 7),(R (R Z4989 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1385,Z7195,Z1385,Z1385⟩,Z2306,Z3317⟩,⟨⟨Z644,(R Z5574 u120 120),Z644,Z644⟩,⟨Z1755,Z7412,Z1755,Z1755⟩,Z2490,Z3579⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5854 u120 120),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1957,Z7609,Z1957,Z1957⟩,Z2663,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4828 u32 32) u76 76) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),Z7071,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2177,Z7789,Z2177,Z2177⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z424 65),(R Z5210 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1490,(R Z7248 u28 28),Z1490,Z1490⟩,(R u62 Z2354 62),Z3373⟩,⟨⟨Z679,(R (R Z5611 u32 32) u96 96),Z679,Z679⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z7446 u28 28),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,(R u121 Z2535 121),Z3649⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z6892,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1977,Z7680,Z1977,Z1977⟩,(R u20 Z2681 20),Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4042 u76 76),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u20 (R u4 Z976 4) 20),Z6934,(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨(R u71 Z2023 71),Z7712,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨(R u7 Z314 7),(R (R Z4886 u76 76) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z7132 u28 28),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u107 Z2233 107),Z7822,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R Z514 u3 3),(R (R Z5418 u32 32) u96 96),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R Z1605 u127 127),Z7283,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u63 Z2404 63),Z3428⟩,⟨⟨(R u7 Z720 7),(R Z5656 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u4 Z1838 4),Z7479,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u82 Z2602 82),Z3729⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4472 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,(R Z6994 u28 28),Z1079,Z1079⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z7738 u28 28),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z331 71),Z4968,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1369,Z7165,Z1369,Z1369⟩,Z2260,(R u62 Z3193 62)⟩,⟨⟨(R u4 Z561 4),(R (R Z5511 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1712,Z7329,Z1712,Z1712⟩,(R Z2475 u64 64),Z3503⟩,⟨⟨Z771,(R Z5714 u120 120),Z771,Z771⟩,⟨Z1928,(R Z7591 u28 28),Z1928,Z1928⟩,Z2648,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4749 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),Z7048,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,(R Z7760 u28 28),Z2136,Z2136⟩,(R Z2904 u64 64)⟩,⟨⟨(R u71 Z364 71),(R Z5000 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1390,(R Z7217 u28 28),Z1390,Z1390⟩,Z2323,Z3326⟩,⟨⟨Z650,(R (R (R Z5591 u32 32) u96 96) u100 100),Z650,Z650⟩,⟨(R Z1760 u100 100),Z7418,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2497,Z3606⟩,⟨⟨(R u1 Z827 1),Z6029,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1962,Z7614,Z1962,Z1962⟩,Z2667,Z3861⟩⟩,⟨⟨⟨Z267,(R (R (R Z4833 u32 32) u76 76) u96 96),Z267,Z267⟩,⟨(R u71 Z1175 71),Z7075,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2186 u122 122),Z7800,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u65 Z431 65),(R Z5232 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7254 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u62 Z2362 62),Z3380⟩,⟨⟨Z685,(R (R Z5625 u32 32) u96 96),Z685,Z685⟩,⟨Z1819,(R Z7450 u28 28),Z1819,Z1819⟩,(R u121 (R u117 Z2544 117) 121),Z3663⟩,⟨⟨(R u90 (R u82 Z910 82) 90),Z6896,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u7 Z1987 7),(R Z7690 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u20 Z2686 20),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4324 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,Z6939,Z1023,Z1023⟩,⟨Z2041,Z7716,Z2041,Z2041⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u71 Z318 71),(R (R Z4895 u76 76) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1279 121),Z7145,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2238 107),Z7827,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3106⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R (R Z5435 u32 32) u96 96),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R u1 Z1672 1),Z7294,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u107 Z2428 107),Z3445⟩,⟨⟨(R u71 Z733 71),(R Z5667 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1894 u53 53),(R Z7568 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z2619,Z3752⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4494 u100 100),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1105,Z7009,Z1105,Z1105⟩,⟨Z2083,(R Z7744 u28 28),Z2083,Z2083⟩,Z2832⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R (R Z4979 u32 32) u96 96) u100 100),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1374,(R Z7178 u28 28),Z1374,Z1374⟩,(R Z2266 u43 43),(R u126 Z3207 126)⟩,⟨⟨Z615,(R (R Z5516 u32 32) u96 96),Z615,Z615⟩,⟨Z1726,(R Z7360 u28 28),Z1726,Z1726⟩,Z2481,Z3517⟩,⟨⟨(R Z783 u32 32),Z5738,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1945,(R Z7595 u28 28),Z1945,Z1945⟩,Z2655,Z3823⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),(R Z4778 u76 76),(R u20 (R u4 Z161 4) 20),(R u20 (R u4 Z161 4) 20)⟩,⟨(R u7 Z1146 7),Z7055,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2160,(R Z7764 u28 28),Z2160,Z2160⟩,(R u57 Z2946 57)⟩,⟨⟨Z387,(R Z5009 u120 120),Z387,Z387⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z7225,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,Z2339,Z3339⟩,⟨⟨Z654,(R (R (R Z5596 u32 32) u96 96) u100 100),Z654,Z654⟩,⟨(R Z1764 u100 100),(R Z7434 u28 28),(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2501,Z3632⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z6445,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1968,Z7623,Z1968,Z1968⟩,Z2672,Z3866⟩⟩,⟨⟨⟨Z288,(R (R Z4839 u76 76) u100 100),Z288,Z288⟩,⟨(R u20 Z1189 20),Z7096,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u107 Z2217 107),Z7808,(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z461 u26 26),(R (R Z5240 u32 32) u96 96),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u62 Z1520 62),Z7262,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u62 Z2368 62),Z3386⟩,⟨⟨(R Z699 u94 94),(R (R Z5632 u32 32) u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1824,Z7457,Z1824,Z1824⟩,(R u121 (R u117 Z2551 117) 121),Z3675⟩,⟨⟨(R u20 Z922 20),Z6900,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u7 Z1995 7),(R Z7695 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z3990 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4010 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z958,Z6919,Z958,Z958⟩,⟨(R u71 Z2012 71),Z7701,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u117 Z2748 117)⟩,⟨⟨Z294,(R Z4852 u76 76),Z294,Z294⟩,⟨(R (R Z1231 u84 84) u120 120),Z7105,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 Z2223 107),Z7813,(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u90 Z476 90),(R Z5247 u100 100),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1590,Z7269,Z1590,Z1590⟩,(R u126 Z2386 126),Z3415⟩,⟨⟨Z705,(R (R (R Z5640 u32 32) u96 96) u120 120),Z705,Z705⟩,⟨(R u4 Z1831 4),Z7465,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R Z2586 u18 18),Z3692⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4422 u32 32) u96 96) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1054,Z6962,Z1054,Z1054⟩,⟨Z2052,Z7728,Z2052,Z2052⟩,(R u62 Z2789 62)⟩,⟨⟨(R u71 Z324 71),Z4927,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z7150,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2253,Z7843,Z2253,Z2253⟩,Z3117⟩,⟨⟨(R u4 Z548 4),(R (R Z5441 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1694 65),Z7300,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u107 Z2440 107),Z3469⟩,⟨⟨(R u71 Z745 71),(R Z5696 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u117 Z1903 117),Z7579,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2640,Z3759⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4724 u120 120),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1118,Z7032,Z1118,Z1118⟩,⟨(R u121 Z2117 121),(R Z7750 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u117 Z2864 117)⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z4985 u32 32) u96 96),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1379,(R Z7192 u28 28),Z1379,Z1379⟩,Z2280,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z632,Z5559,Z632,Z632⟩,⟨Z1743,Z7379,Z1743,Z1743⟩,Z2487,Z3531⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5777,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1953,Z7605,Z1953,Z1953⟩,Z2660,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4821 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),Z7061,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2171,Z7774,Z2171,Z2171⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z418 65),Z5030,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1484,Z7243,Z1484,Z1484⟩,(R Z2347 u125 125),Z3355⟩,⟨⟨Z669,(R (R (R Z5605 u32 32) u96 96) u120 120),Z669,Z669⟩,⟨(R Z1788 u3 3),Z7442,(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2506,Z3644⟩,⟨⟨(R u65 Z856 65),Z6889,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1974,Z7636,Z1974,Z1974⟩,Z2677,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4026 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z967 u84 84),Z6924,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2019 71),Z7708,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u117 Z2758 117)⟩,⟨⟨(R u7 Z304 7),(R Z4861 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z7126,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u107 Z2228 107),Z7818,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u90 Z486 90),Z5262,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1602 u96 96) u127 127),Z7275,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R u126 Z2393 126),Z3424⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5650 u32 32) u96 96) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1835,Z7471,Z1835,Z1835⟩,(R u82 Z2596 82),Z3713⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4440 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),Z6984,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2071,(R Z7734 u28 28),Z2071,Z2071⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R u71 Z328 71),Z4959,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1358,Z7156,Z1358,Z1358⟩,⟨Z2257,Z7849,Z2257,Z2257⟩,(R Z3121 u122 122)⟩,⟨⟨(R u4 Z555 4),(R Z5491 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u65 Z1701 65),Z7323,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2461,Z3475⟩,⟨⟨(R u71 Z751 71),Z5710,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1919,(R Z7588 u28 28),Z1919,Z1919⟩,Z2645,Z3776⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4741 u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u7 Z1132 7),(R Z7043 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7754 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z2897⟩,⟨⟨(R u7 Z344 7),(R Z4992 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1386,Z7197,Z1386,Z1386⟩,Z2310,Z3319⟩,⟨⟨Z646,(R (R (R Z5587 u32 32) u96 96) u100 100),Z646,Z646⟩,⟨Z1756,(R Z7413 u28 28),Z1756,Z1756⟩,Z2491,Z3589⟩,⟨⟨Z811,Z5855,Z811,Z811⟩,⟨Z1959,Z7610,Z1959,Z1959⟩,Z2664,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4830 u32 32) u76 76) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R Z7072 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2180,Z7792,Z2180,Z2180⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z427 65),(R Z5219 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7249 u28 28),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u62 Z2356 62),Z3375⟩,⟨⟨Z680,(R (R Z5612 u32 32) u96 96),Z680,Z680⟩,⟨(R u107 Z1805 107),(R Z7447 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u121 (R u117 Z2538 117) 121),Z3651⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z6893,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u7 Z1981 7),Z7683,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u20 Z2682 20),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4076 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 (R u4 Z980 4) 20),(R Z6936 u28 28),(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨Z2030,Z7713,Z2030,Z2030⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨(R u7 Z315 7),(R Z4889 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1274 121),(R Z7135 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2234 107),Z7823,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R (R (R Z5431 u32 32) u96 96) u100 100),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨Z1659,Z7285,Z1659,Z1659⟩,(R u63 Z2411 63),Z3430⟩,⟨⟨(R u7 Z722 7),(R Z5658 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1839,Z7481,Z1839,Z1839⟩,(R u82 Z2605 82),Z3735⟩⟩,⟨⟨⟨Z35,(R Z4474 u100 100),Z35,Z35⟩,⟨(R Z1098 u18 18),(R Z6996 u28 28),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R Z2080 u120 120),(R Z7739 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z332 71),Z4971,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1370,Z7168,Z1370,Z1370⟩,Z2261,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u4 Z564 4),(R (R Z5513 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1713,Z7346,Z1713,Z1713⟩,(R Z2477 u64 64),Z3505⟩,⟨⟨(R Z779 u32 32),Z5715,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1931,(R Z7592 u28 28),Z1931,Z1931⟩,Z2649,Z3787⟩⟩,⟨⟨⟨(R u20 (R u4 Z157 4) 20),(R (R (R Z4771 u32 32) u76 76) u96 96),(R u20 (R u4 Z157 4) 20),(R u20 (R u4 Z157 4) 20)⟩,⟨(R u7 Z1141 7),Z7049,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,(R Z7761 u28 28),Z2151,Z2151⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z368 71),Z5002,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1391,Z7220,Z1391,Z1391⟩,Z2325,Z3328⟩,⟨⟨Z651,(R (R (R Z5592 u32 32) u96 96) u100 100),Z651,Z651⟩,⟨(R Z1761 u100 100),Z7420,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2498,Z3611⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z6305,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1963,Z7615,Z1963,Z1963⟩,Z2668,Z3862⟩⟩,⟨⟨⟨Z268,(R (R (R (R Z4835 u32 32) u76 76) u96 96) u120 120),Z268,Z268⟩,⟨Z1177,Z7077,Z1177,Z1177⟩,⟨(R Z2187 u122 122),Z7801,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3018⟩,⟨⟨Z436,(R (R (R Z5235 u32 32) u96 96) u100 100),Z436,Z436⟩,⟨(R Z1499 u125 125),(R Z7255 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u62 Z2364 62),Z3382⟩,⟨⟨Z689,(R (R Z5626 u32 32) u96 96),Z689,Z689⟩,⟨Z1820,(R Z7451 u28 28),Z1820,Z1820⟩,(R u121 Z2547 121),Z3665⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z6897,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u7 Z1990 7),(R Z7692 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2694,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4371 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1044,Z6942,Z1044,Z1044⟩,⟨Z2042,Z7721,Z2042,Z2042⟩,Z2772⟩,⟨⟨(R u71 Z319 71),(R Z4896 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1280 121),Z7146,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2239 107),Z7828,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3107⟩,⟨⟨(R u107 Z535 107),(R (R Z5436 u32 32) u96 96),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u1 Z1674 1),Z7295,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2429,Z3446⟩,⟨⟨(R u71 Z736 71),(R (R Z5669 u100 100) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1895 u53 53),Z7571,(R Z1895 u53 53),(R Z1895 u53 53)⟩,Z2620,Z3753⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4530,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z1108 82),Z7017,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u57 Z2089 57),(R Z7745 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u63 Z2834 63)⟩,⟨⟨(R u7 Z336 7),(R (R Z4980 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1375,Z7179,Z1375,Z1375⟩,(R Z2267 u43 43),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z620,(R (R (R Z5518 u32 32) u96 96) u120 120),Z620,Z620⟩,⟨Z1729,Z7367,Z1729,Z1729⟩,Z2482,Z3519⟩,⟨⟨Z788,(R Z5740 u120 120),Z788,Z788⟩,⟨Z1949,(R Z7596 u28 28),Z1949,Z1949⟩,Z2656,Z3824⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R (R Z4781 u76 76) u120 120),(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u7 Z1148 7),Z7056,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2162,(R Z7768 u28 28),Z2162,Z2162⟩,(R u57 Z2947 57)⟩,⟨⟨(R u1 Z389 1),Z5014,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,(R Z7238 u28 28),Z1447,Z1447⟩,(R Z2342 u125 125),Z3341⟩,⟨⟨Z657,(R (R Z5598 u32 32) u96 96),Z657,Z657⟩,⟨Z1765,Z7435,Z1765,Z1765⟩,Z2502,Z3633⟩,⟨⟨(R u65 Z849 65),Z6884,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1969,Z7625,Z1969,Z1969⟩,(R u20 Z2673 20),Z3868⟩⟩,⟨⟨⟨Z289,(R (R Z4842 u76 76) u100 100),Z289,Z289⟩,⟨(R u20 Z1195 20),(R Z7097 u28 28),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u107 Z2219 107),Z7809,(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z462,(R (R Z5241 u32 32) u96 96),Z462,Z462⟩,⟨Z1553,Z7263,Z1553,Z1553⟩,(R u126 Z2377 126),Z3388⟩,⟨⟨(R Z701 u94 94),(R (R Z5633 u32 32) u96 96),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u4 Z1825 4),Z7459,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2560,Z3677⟩,⟨⟨(R u20 Z924 20),Z6901,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u7 Z1996 7),(R Z7696 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z2716 u84 84) u100 100),(R Z3994 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30814 ok30814)
