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
private def s33042 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211601) (lf 90117) (lf 90117)) (node (lf 819750800901554310) (lf 1026906483658915868) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827939109294114947084) (lf 936849886958714892) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407277777095) (lf 8560226103384309628990) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112710479093893) (lf 3359103) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719405) (lf 1026915280557473836) (lf 3288719405) (lf 3288719405)) (node (lf 123159329751184) (lf 828753600967917590) (lf 123159329751184) (lf 123159329751184)) (lf 7315497005)) (node (node (lf 1220629) (lf 102263910105146) (lf 1220629) (lf 1220629)) (node (lf 11584834534455804051498) (lf 125351842578504) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 16711950553) (lf 855785095008075808) (lf 16711950553) (lf 16711950553)) (lf 136905775456441)) (node (node (lf 2214846491) (lf 125356808634426) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 1044939575007182910) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944728738600517712) (lf 8560226092389193351210) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195163))) (node (node (node (lf 1138823) (lf 3211615) (lf 1138823) (lf 1138823)) (node (lf 11611234467) (lf 8412697168098940895260) (lf 11611234467) (lf 11611234467)) (node (lf 130305886822541) (lf 8560262104693537964044) (lf 130305886822541) (lf 130305886822541)) (node (lf 9076870068535266164902) (lf 7674755370644922777670) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961593105864873607178) (lf 1105992) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 3691405331) (lf 1026920777310076982) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726248130400632900) (lf 8560172038198548529174) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16040911023)) (node (node (lf 10671546515) (lf 981901273039798283) (lf 10671546515) (lf 10671546515)) (node (lf 499757) (lf 8486511192379956658252) (lf 499757) (lf 499757)) (node (lf 120410684874907) (lf 7969885240535582031904) (lf 120410684874907) (lf 120410684874907)) (lf 1941725)) (node (node (lf 14966579355) (lf 126457528238156) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276964839556) (lf 8781316788803793485836) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 123709890896033) (lf 7969876242132420296752) (lf 123709890896033) (lf 123709890896033)) (lf 3408169))) (node (node (node (lf 4630618117) (lf 3457383) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292621) (lf 819749697698054188) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 7969714097152671875092) (lf 7449731143) (lf 7449731143)) (node (lf 8121032805) (lf 8781695128555888640080) (lf 8121032805) (lf 8121032805))) (node (node (lf 1187857) (lf 16644104312) (lf 1187857) (lf 1187857)) (node (lf 34638307680295) (lf 9150566945342316298294) (lf 34638307680295) (lf 34638307680295)) (node (lf 990910679573102740) (lf 8191102050933888303130) (lf 990910679573102740) (lf 990910679573102740)) (lf 811059)) (node (node (lf 120409073901723) (lf 100066027552796) (lf 120409073901723) (lf 120409073901723)) (node (lf 860289795624386718) (lf 1035944470044786772) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241755165) (lf 882806693175001126) (lf 6241755165) (lf 6241755165)) (lf 3514795)) (node (node (lf 123156108116112) (lf 136354475212896) (lf 123156108116112) (lf 123156108116112)) (node (lf 5436416071) (lf 8191048000041778364428) (lf 5436416071) (lf 5436416071)) (node (lf 15369789635) (lf 936853188446388286) (lf 15369789635) (lf 15369789635)) (lf 3473719))) (node (node (node (lf 221195) (lf 3375481) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 8265060173910305767468) (lf 4228243495) (lf 4228243495)) (node (lf 53331750395977) (lf 8560172037099036901396) (lf 53331750395977) (lf 53331750395977)) (lf 15906463915)) (node (node (lf 14027202705) (lf 918828887084204043) (lf 14027202705) (lf 14027202705)) (node (lf 105015642841255) (lf 8412724206189379584058) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108007568621060294) (lf 7969903251635556663322) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 8121147447)) (node (node (lf 85837127663781805736280076) (lf 126455380754476) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13624713411) (lf 666609718516678668) (lf 13624713411) (lf 13624713411)) (node (lf 15101321435) (lf 8191237165519779430438) (lf 15101321435) (lf 15101321435)) (lf 3244303)) (node (node (lf 15369347235) (lf 774704905331245084) (lf 15369347235) (lf 15369347235)) (node (lf 12175256455500754599946) (lf 6494019602851450667020) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 130307766132933) (lf 936859785516154954) (lf 130307766132933) (lf 130307766132933)) (lf 3227973)))) (node (node (node (node (lf 155659) (lf 3391829) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 8265060165114212745244) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510062301387) (lf 7305793435686459179020) (lf 121510062301387) (lf 121510062301387)) (node (lf 128108608413863) (lf 8191246189211708604484) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7527046280383705464964) (lf 3473791) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 401453) (lf 7527109351664846848054) (lf 401453) (lf 401453)) (node (lf 5704933395) (lf 7010555464011580047382) (lf 5704933395) (lf 5704933395)) (lf 15906676941)) (node (node (lf 10537312403) (lf 981886982677020730) (lf 10537312403) (lf 10537312403)) (node (lf 105015911276715) (lf 136347495825480) (lf 105015911276715) (lf 105015911276715)) (node (lf 52233044189211) (lf 936849888300892192) (lf 52233044189211) (lf 52233044189211)) (lf 141303956054201)) (node (node (lf 2080595991) (lf 13690830920) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 6124985642184786214924) (lf 117111747289283) (lf 117111747289283)) (node (lf 12986944727638820388896) (lf 891813893100847152) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3375389))) (node (node (node (lf 1204363) (lf 3342687) (lf 1204363) (lf 1204363)) (node (lf 12550791339) (lf 8412724189696705167388) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898132620) (lf 6272586620770541846548) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66527500755045) (lf 7969930297422576746566) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433745) (lf 14227767307) (lf 1433745) (lf 1433745)) (node (lf 1466515) (lf 7822338321638029361206) (lf 1466515) (lf 1466515)) (node (lf 121510599237843) (lf 6125039693076896153626) (lf 121510599237843) (lf 121510599237843)) (lf 62129856913457)) (node (node (lf 1269787) (lf 1026940568519524363) (lf 1269787) (lf 1269787)) (node (lf 4228341815) (lf 1026932872743518284) (lf 4228341815) (lf 4228341815)) (node (lf 990912328639266970) (lf 8560289137286418513952) (lf 990912328639266970) (lf 990912328639266970)) (lf 210014640652350)) (node (node (lf 8191210140627843104918) (lf 123159530176596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1468216364308684866) (lf 7453160222693544607756) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 141302345375905) (lf 7969885249331675054128) (lf 141302345375905) (lf 141302345375905)) (lf 3195179))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (node (lf 15906250925) (lf 8264979109117012951084) (lf 15906250925) (lf 15906250925)) (node (lf 14966989007) (lf 7674593213570546450452) (lf 14966989007) (lf 14966989007)) (lf 7584161865)) (node (node (lf 5435957261) (lf 819740897712504843) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503578662) (lf 8486529194683838267446) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967054535) (lf 7969759136447480545306) (lf 14967054535) (lf 14967054535)) (lf 2023635)) (node (node (lf 8043618172539944263818) (lf 119857237147676) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4094042145) (lf 9150593986731289870426) (lf 4094042145) (lf 4094042145)) (node (lf 14832853149) (lf 972878685722574886) (lf 14832853149) (lf 14832853149)) (lf 3211529)) (node (node (lf 6644097059) (lf 15435956326) (lf 6644097059) (lf 6644097059)) (node (lf 5436416069) (lf 7010483400919983849484) (lf 5436416069) (lf 5436416069)) (node (lf 15504007331) (lf 891820490707484740) (lf 15504007331) (lf 15504007331)) (lf 3506491))) (node (node (node (lf 1269899) (lf 3473785) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 8043735273822407524396) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192777) (lf 8560181044298291658772) (lf 62128917192777) (lf 62128917192777)) (lf 15235375275)) (node (node (lf 1812127763) (lf 1008900880973791243) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322647) (lf 1008918473160097864) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568620961942) (lf 828753601639006240) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 16712130791)) (node (node (lf 121506840682651) (lf 12214403126) (lf 121506840682651) (lf 121506840682651)) (node (lf 14161600707) (lf 765696606900404250) (lf 14161600707) (lf 14161600707)) (node (lf 14967070927) (lf 7969885243834116915238) (lf 14967070927) (lf 14967070927)) (lf 3178773)) (node (node (lf 15369347205) (lf 7822239228152575868956) (lf 15369347205) (lf 15369347205)) (node (lf 14698520779) (lf 7453250294686092181516) (lf 14698520779) (lf 14698520779)) (node (lf 1062977070778040516) (lf 1044953873154637912) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3227975)))) (node (node (node (node (lf 548883) (lf 3277145) (lf 548883) (lf 548883)) (node (lf 860209) (lf 9150503880653881835548) (lf 860209) (lf 860209)) (node (lf 112713566560397) (lf 7969885229540465754124) (lf 112713566560397) (lf 112713566560397)) (node (lf 135805726941383) (lf 7969930296323065118788) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 253969) (lf 10470088732) (lf 253969) (lf 253969)) (node (lf 925745) (lf 8412553067204515938358) (lf 925745) (lf 925745)) (node (lf 14295916691) (lf 882806692101259286) (lf 14295916691) (lf 14295916691)) (lf 7584211047)) (node (node (lf 14295408773) (lf 112155286896651) (lf 14295408773) (lf 14295408773)) (node (lf 104466155454634) (lf 8486457149184428113996) (lf 104466155454634) (lf 104466155454634)) (node (lf 12765570287955625000986) (lf 7305766425083811184672) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 1153058410315055288)) (node (node (lf 6375596055) (lf 15301640264) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289221) (lf 7010429357724455305228) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025179345) (lf 1044936280431722544) (lf 123710025179345) (lf 123710025179345)) (lf 3178785))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 8486529180390187106332) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 7305604288900155785236) (lf 5436465227) (lf 5436465227)) (node (lf 7584161895) (lf 8560262136579375169606) (lf 7584161895) (lf 7584161895))) (node (node (lf 1695883) (lf 15033491552) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 8043735279319965663286) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237829) (lf 7231844337501482516506) (lf 121510599237829) (lf 121510599237829)) (lf 13577312605488510992432)) (node (node (lf 85232590957989897410068490) (lf 1026943867054456843) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228341815) (lf 981901274516242516) (lf 4228341815) (lf 4228341815)) (node (lf 6241869909) (lf 7453250308979743342630) (lf 6241869909) (lf 6241869909)) (lf 17249009888)) (node (node (lf 10625756950164884652048) (lf 136353669906516) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1468229558850871362) (lf 6493947545257412608012) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 9445746397716005126304) (lf 7969930285327948841008) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3326251))) (node (node (node (lf 1237127) (lf 3441009) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 954857684640268332) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 8560081965106489327636) (lf 16040714443) (lf 16040714443)) (lf 136355080093924)) (node (node (lf 3288604689) (lf 954848888546885643) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957927) (lf 8043735281518988918842) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564253847) (lf 999900282681540634) (lf 14564253847) (lf 14564253847)) (lf 1728691)) (node (node (lf 18143888236565) (lf 136349911810076) (lf 18143888236565) (lf 18143888236565)) (node (lf 175925887369248) (lf 1035947768579670106) (lf 175925887369248) (lf 175925887369248)) (node (lf 14832804045) (lf 7305766428382346068006) (lf 14832804045) (lf 14832804045)) (lf 3178765)) (node (node (lf 1466531) (lf 6862963500321660567580) (lf 1466531) (lf 1466531)) (node (lf 57730333810761) (lf 7969714092754625363980) (lf 57730333810761) (lf 57730333810761)) (node (lf 107598678076773038304280644) (lf 999906881764573252) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408193))) (node (node (node (lf 42334217805837) (lf 3219847) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226795) (lf 8265123224305089069100) (lf 12819226795) (lf 12819226795)) (node (lf 101553901350691461298487312) (lf 8560289130689348747284) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 129757540335786)) (node (node (lf 12013707411) (lf 837769595577647158) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1026937269984591944) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769429) (lf 8560036935707285307424) (lf 66526963769429) (lf 66526963769429)) (lf 16577781943)) (node (node (lf 88521223348365) (lf 125356540198966) (lf 88521223348365) (lf 88521223348365)) (node (lf 8338874188302428700867) (lf 792724801734443046) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690051161) (lf 7969930279830390702118) (lf 53332690051161) (lf 53332690051161)) (lf 3326229)) (node (node (lf 3691307043) (lf 7527109337371195686940) (lf 3691307043) (lf 3691307043)) (node (lf 1679437) (lf 7010555458514021908492) (lf 1679437) (lf 1679437)) (node (lf 57731273252903) (lf 7969876249829001691198) (lf 57731273252903) (lf 57731273252903)) (lf 3162443)))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 1138821) (lf 1138821)) (node (lf 10994466657705893576714) (lf 8486457122796149047324) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912724033677) (lf 8191264172823892541452) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076870068535266394310) (lf 8191327254005001420868) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 647179) (lf 12214255627) (lf 647179) (lf 647179)) (node (lf 11879694480) (lf 918834384642572342) (lf 11879694480) (lf 11879694480)) (node (lf 14698569923) (lf 8560145016600784257046) (lf 14698569923) (lf 14698569923)) (lf 7449927759)) (node (node (lf 152834129715218) (lf 981896874993221643) (lf 152834129715218) (lf 152834129715218)) (node (lf 855786745484361882) (lf 8486484170782192386124) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610379350171) (lf 7674728328156437577760) (lf 122610379350171) (lf 122610379350171)) (lf 761917)) (node (node (lf 12819112095) (lf 116561923440716) (lf 12819112095) (lf 12819112095)) (node (lf 954875284410613892) (lf 7674512144379207122956) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123710025113761) (lf 7969849220534656024624) (lf 123710025113761) (lf 123710025113761)) (lf 3326241))) (node (node (node (lf 106501) (lf 3457381) (lf 106501) (lf 106501)) (node (lf 90673421238059478307651596) (lf 7822239236948668891180) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302214727) (lf 828750302298767380) (lf 5302214727) (lf 5302214727)) (node (lf 66528037642341) (lf 8560226109981379395658) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1433759) (lf 15436144742) (lf 1433759) (lf 1433759)) (node (lf 1466517) (lf 954863184077553718) (lf 1466517) (lf 1466517)) (node (lf 990910679573217476) (lf 828753601236353050) (lf 990910679573217476) (lf 990910679573217476)) (lf 958547)) (node (node (lf 102814874558611) (lf 125353654616164) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015844192430) (lf 1008922872280514644) (lf 105015844192430) (lf 105015844192430)) (node (lf 6510321741) (lf 7305703377987562766374) (lf 6510321741) (lf 6510321741)) (lf 3318163)) (node (node (lf 1008894837821505680) (lf 136354072559706) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535120453701) (lf 7305604284502109274124) (lf 44535120453701) (lf 44535120453701)) (node (lf 6913040483) (lf 8560289146082511536176) (lf 6913040483) (lf 6913040483)) (lf 3522861))) (node (node (node (lf 598033) (lf 3539313) (lf 598033) (lf 598033)) (node (lf 7449485359) (lf 1035922479140896812) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 7305793440084505690132) (lf 1712209) (lf 1712209)) (lf 16644907236)) (node (node (lf 11879456909) (lf 85769423388683) (lf 11879456909) (lf 11879456909)) (node (lf 135802505339063) (lf 8265123232001670463546) (lf 135802505339063) (lf 135802505339063)) (node (lf 14161600663) (lf 7453367395972985421850) (lf 14161600663) (lf 14161600663)) (lf 958549)) (node (node (lf 33537319477261) (lf 116559775957036) (lf 33537319477261) (lf 33537319477261)) (node (lf 5033746499) (lf 1035953266137808996) (lf 5033746499) (lf 5033746499)) (node (lf 6510338139) (lf 8560145025396877279270) (lf 6510338139) (lf 6510338139)) (lf 3293453)) (node (node (lf 15235080355) (lf 8043555121041219354652) (lf 15235080355) (lf 15235080355)) (node (lf 99135754527527676485877828) (lf 7010510422517748121612) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108474425541) (lf 972886383511928902) (lf 128108474425541) (lf 128108474425541)) (lf 3522881))) (node (node (node (lf 95118293082253) (lf 3441021) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040583343) (lf 9150566939844758159404) (lf 16040583343) (lf 16040583343)) (node (lf 123159329751244) (lf 8191048005539336503318) (lf 123159329751244) (lf 123159329751244)) (lf 7584194637)) (node (node (lf 14161207443) (lf 981884783653765174) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 119854284357704) (lf 16711622839) (lf 16711622839)) (node (lf 1549304248486494280) (lf 7231916398394055458848) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 1693419988264583272)) (node (node (lf 990879889489084556) (lf 112162668904506) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 46734412161093) (lf 855780694075883568) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690018337) (lf 8560289140584953397286) (lf 53332690018337) (lf 53332690018337)) (lf 3277079)) (node (node (lf 10847144912193109418018) (lf 8412553052910864777244) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 51132727140421) (lf 8560081960708442816524) (lf 51132727140421) (lf 51132727140421)) (node (lf 131407277777123) (lf 7969885257028256448574) (lf 131407277777123) (lf 131407277777123)) (lf 3375437))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 1035913683047874588) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939107644646129676) (lf 1044936278015803404) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407277777063) (lf 8560262132181328658494) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112711552966797) (lf 3383707) (lf 112711552966797) (lf 112711552966797)) (node (lf 401455) (lf 1035922479812231212) (lf 401455) (lf 401455)) (node (lf 123159329734800) (lf 7305658333195195957270) (lf 123159329734800) (lf 123159329734800)) (lf 1941733)) (node (node (lf 1243008891726479364) (lf 918836583665713163) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 11584834534455804051482) (lf 1117018059967332424) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 136904298930389) (lf 882806692772347936) (lf 136904298930389) (lf 136904298930389)) (lf 136905775325369)) (node (node (lf 2214846487) (lf 126456320278586) (lf 2214846487) (lf 2214846487)) (node (lf 97926090784102505085681668) (lf 5534689831825006821388) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12986944728738600517664) (lf 8560262121186212380714) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3244315))) (node (node (node (lf 1204359) (lf 3244383) (lf 1204359) (lf 1204359)) (node (lf 12550774955) (lf 8486484144393913319452) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132676) (lf 5682272796012252938260) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9076870067985174806694) (lf 7969903275824812474438) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187979) (lf 1138760) (lf 1187979) (lf 1187979)) (node (lf 1499315) (lf 1035927976699035702) (lf 1499315) (lf 1499315)) (node (lf 102762974726248130400632852) (lf 8191246163922941165590) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 131407076245678)) (node (node (lf 12282159251) (lf 1026937269984591883) (lf 12282159251) (lf 12282159251)) (node (lf 499741) (lf 1008918474234003532) (lf 499741) (lf 499741)) (node (lf 999920078253867210) (lf 8560181050895361425440) (lf 999920078253867210) (lf 999920078253867210)) (lf 17181802716)) (node (node (lf 12819095703) (lf 13691125836) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 5682272791614206427148) (lf 1630279) (lf 1630279)) (node (lf 141302345441489) (lf 8191237171017337569328) (lf 141302345441489) (lf 141302345441489)) (lf 3424553))) (node (node (node (lf 4630683653) (lf 3539303) (lf 4630683653) (lf 4630683653)) (node (lf 11611234445) (lf 7527109346167288709164) (lf 11611234445) (lf 11611234445)) (node (lf 7449862223) (lf 6494001592850987663380) (lf 7449862223) (lf 7449862223)) (node (lf 7047258185) (lf 8560289168072744091736) (lf 7047258185) (lf 7047258185))) (node (node (lf 139277) (lf 16643981323) (lf 139277) (lf 139277)) (node (lf 34638307581975) (lf 8412724203990356328502) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967054547) (lf 7010528444612839030810) (lf 14967054547) (lf 14967054547)) (lf 679987)) (node (node (lf 120409073868947) (lf 102265050841116) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228358193) (lf 8412724223781565628506) (lf 4228358193) (lf 4228358193)) (node (lf 15101305051) (lf 891813892429758502) (lf 15101305051) (lf 15101305051)) (lf 3547567)) (node (node (lf 1335331) (lf 126459138850916) (lf 1335331) (lf 1335331)) (node (lf 5973286983) (lf 8781343810401557757964) (lf 5973286983) (lf 5973286983)) (node (lf 15369789603) (lf 972881985465417790) (lf 15369789603) (lf 15369789603)) (lf 3522871))) (node (node (node (lf 352267) (lf 3408249) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 8412634126500250615852) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418185) (lf 7674737328758622568468) (lf 62127843418185) (lf 62127843418185)) (lf 16040878283)) (node (node (lf 1204243) (lf 954857684640038923) (lf 1204243) (lf 1204243)) (node (lf 105015642841239) (lf 1008908578629353530) (lf 105015642841239) (lf 105015642841239)) (node (lf 999917878626533526) (lf 8560226083593100328986) (lf 999917878626533526) (lf 999917878626533526)) (lf 974951)) (node (node (lf 85837127663780156267462668) (lf 11543642156) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14161584323) (lf 792710508083281932) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195727) (lf 8560172046994641551398) (lf 123710025195727) (lf 123710025195727)) (lf 3260687)) (node (node (lf 1876131) (lf 6863008536317934354460) (lf 1876131) (lf 1876131)) (node (lf 13893214411) (lf 828755799320117260) (lf 13893214411) (lf 13893214411)) (node (lf 15906709733) (lf 1044946176573243466) (lf 15906709733) (lf 15906709733)) (lf 3342661)))) (node (node (node (node (lf 286731) (lf 3490133) (lf 286731) (lf 286731)) (node (lf 401447) (lf 8412634117704157593628) (lf 401447) (lf 401447)) (node (lf 130306155323595) (lf 7453367388276404027404) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407143526599) (lf 8560181070686570725444) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7527046286980976582794) (lf 3506559) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7583703085) (lf 7822257256844736544822) (lf 7583703085) (lf 7583703085)) (node (lf 1745107) (lf 7305703369191469744150) (lf 1745107) (lf 1745107)) (lf 15906676909)) (node (node (lf 14295408787) (lf 1026922976333217803) (lf 14295408787) (lf 14295408787)) (node (lf 105015911276699) (lf 8043735291414593568844) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909905995) (lf 972878685319921696) (lf 52232909905995) (lf 52232909905995)) (lf 136904835801273)) (node (node (lf 4228112411) (lf 14227767368) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 6272559594774731063308) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025212121) (lf 936849889374634032) (lf 123710025212121) (lf 123710025212121)) (lf 3473693))) (node (node (node (lf 1335435) (lf 3408225) (lf 1335435) (lf 1335435)) (node (lf 12550758563) (lf 8486511165991677591580) (lf 12550758563) (lf 12550758563)) (node (lf 8707854107422429315212) (lf 828747003763834900) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7047274597) (lf 8191291226307494019142) (lf 7047274597) (lf 7047274597))) (node (node (lf 1695889) (lf 14630838362) (lf 1695889) (lf 1695889)) (node (lf 12550856883) (lf 8043699250522946633782) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530437) (lf 6272613645666841002010) (lf 119311307530437) (lf 119311307530437)) (lf 62129856716849)) (node (node (lf 50031738724379) (lf 119854284357643) (lf 50031738724379) (lf 50031738724379)) (node (lf 516155) (lf 8265123246295321624660) (lf 516155) (lf 516155)) (node (lf 999919527894007962) (lf 828755801064947750) (lf 999919527894007962) (lf 999919527894007962)) (lf 210014640521278)) (node (node (lf 1318945) (lf 125358553464916) (lf 1318945) (lf 1318945)) (node (lf 12027736546106405347394) (lf 5903651734897633214476) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 9445746397716005191888) (lf 8191246178216592326704) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3244331))) (node (node (node (lf 1220741) (lf 3342703) (lf 1220741) (lf 1220741)) (node (lf 130304007577741) (lf 8412553061706957799468) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730831) (lf 8560036929110215540756) (lf 16040730831) (lf 16040730831)) (lf 8121032777)) (node (node (lf 270353) (lf 837755296490422283) (lf 270353) (lf 270353)) (node (lf 11437512784544503578646) (lf 7822338323837052616762) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16577716441) (lf 828759098794573850) (lf 16577716441) (lf 16577716441)) (lf 2023603)) (node (node (lf 8043618171440365453450) (lf 125354795368476) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 175926021685296) (lf 8486529214475047567450) (lf 175926021685296) (lf 175926021685296)) (node (lf 15101305045) (lf 999900283486847014) (lf 15101305045) (lf 15101305045)) (lf 3227913)) (node (node (lf 3422904355) (lf 136354877866086) (lf 3422904355) (lf 3422904355)) (node (lf 57730333745221) (lf 7231844329804901122060) (lf 57730333745221) (lf 57730333745221)) (node (lf 1859779) (lf 909834889216999492) (lf 1859779) (lf 1859779)) (lf 3522875))) (node (node (node (lf 1400971) (lf 3506553) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 8265096202707324796972) (lf 12819243183) (lf 12819243183)) (node (lf 53331750363153) (lf 7674755343157132083220) (lf 53331750363153) (lf 53331750363153)) (lf 130857723248842)) (node (node (lf 3422740499) (lf 1026915279751708683) (lf 3422740499) (lf 3422740499)) (node (lf 135801968320663) (lf 1035940071326974024) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568218308758) (lf 7231871362397781671968) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 2040055)) (node (node (lf 86322065875085) (lf 116560447045686) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 909811794976522266) (lf 15235342531) (lf 15235342531)) (node (lf 14967070879) (lf 8191246172719034187814) (lf 14967070879) (lf 14967070879)) (lf 3195157)) (node (node (lf 1876101) (lf 8043600157037493141532) (lf 1876101) (lf 1876101)) (node (lf 14698537163) (lf 7969759128750899150860) (lf 14698537163) (lf 14698537163)) (node (lf 1892455) (lf 1071984267011932264) (lf 1892455) (lf 1892455)) (lf 3260743)))) (node (node (node (node (lf 548899) (lf 3342681) (lf 548899) (lf 548899)) (node (lf 162734700625958) (lf 8043735265026314502172) (lf 162734700625958) (lf 162734700625958)) (node (lf 121509793849485) (lf 8560181039900245147660) (lf 121509793849485) (lf 121509793849485)) (node (lf 135805726941351) (lf 8191291225207982391364) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647185) (lf 10469212171) (lf 647185) (lf 647185)) (node (lf 97318457409680) (lf 8486340043499488362550) (lf 97318457409680) (lf 97318457409680)) (node (lf 1794259) (lf 999900282413105174) (lf 1794259) (lf 1794259)) (lf 62129856897071)) (node (node (lf 954848892909928580) (lf 116553870278667) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 104466155454618) (lf 954875278705459276) (lf 104466155454618) (lf 104466155454618)) (node (lf 12765570287955624935450) (lf 7674701306558673305632) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 1121531562716496056)) (node (node (lf 6375858207) (lf 15435874376) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311429) (lf 7231790286609372577804) (lf 125907840311429) (lf 125907840311429)) (node (lf 141302345490649) (lf 7231979457584931782704) (lf 141302345490649) (lf 141302345490649)) (lf 3211553))) (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (node (lf 33538393350157) (lf 1026906484464451612) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436465223) (lf 7453178241490100633620) (lf 5436465223) (lf 5436465223)) (node (lf 66527500755017) (lf 8560289158177139441734) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1302663) (lf 15033171979) (lf 1302663) (lf 1302663)) (node (lf 12550824083) (lf 8265096208204882935862) (lf 12550824083) (lf 12550824083)) (node (lf 121510599237781) (lf 7305631313796454940698) (lf 121510599237781) (lf 121510599237781)) (lf 13577312605488242360368)) (node (node (lf 87421711769747) (lf 123154362925152) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911309487) (lf 9150566961834990714964) (lf 105015911309487) (lf 105015911309487)) (node (lf 6241869901) (lf 8191120071929467584550) (lf 6241869901) (lf 6241869901)) (lf 3195139)) (node (node (lf 123705863954589) (lf 123159932829786) (lf 123705863954589) (lf 123705863954589)) (node (lf 15503777987) (lf 828747003226963980) (lf 15503777987) (lf 15503777987)) (node (lf 9445746397715736690848) (lf 8560226095687728234544) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3391789))) (node (node (node (lf 1368199) (lf 3457393) (lf 1368199) (lf 1368199)) (node (lf 3288719403) (lf 981879282807144492) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 891813891221798932) (lf 14966972615) (lf 14966972615)) (lf 15638249700)) (node (node (lf 5436088337) (lf 981870486713761803) (lf 5436088337) (lf 5436088337)) (node (lf 101717107957911) (lf 8265096210403906191418) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577667223) (lf 1044936278955327514) (lf 16577667223) (lf 16577667223)) (lf 135255098540210)) (node (node (lf 18143888236557) (lf 100067101294636) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 1117012562409291866) (lf 1597507) (lf 1597507)) (node (lf 14832803997) (lf 7674701309857208188966) (lf 14832803997) (lf 14832803997)) (lf 3195149)) (node (node (lf 1859747) (lf 774704902646890524) (lf 1859747) (lf 1859747)) (node (lf 5973352521) (lf 8560009903114404757516) (lf 5973352521) (lf 5973352521)) (node (lf 13134604257418583777378) (lf 1044942878038360132) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3440961))) (node (node (node (lf 80999653353768227677749252) (lf 3375485) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 8412697176895033917484) (lf 16040452267) (lf 16040452267)) (node (lf 101553901350691461298454544) (lf 5903651740395191353366) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 130857051963562)) (node (node (lf 14161191059) (lf 100064886849590) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 116555749425224) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865737) (lf 7305676353091263610912) (lf 66526426865737) (lf 66526426865737)) (lf 2023607)) (node (node (lf 121506840682637) (lf 126456051843126) (lf 121506840682637) (lf 121506840682637)) (node (lf 1613893) (lf 101166210785318) (lf 1613893) (lf 1613893)) (node (lf 53332690051153) (lf 8560226090190170095654) (lf 53332690051153) (lf 53332690051153)) (lf 3162391)) (node (node (lf 3691372583) (lf 7822257242551085383708) (lf 3691372583) (lf 3691372583)) (node (lf 44535388921925) (lf 7231916387398939181068) (lf 44535388921925) (lf 44535388921925)) (node (lf 61029808136231) (lf 8191237178713918963774) (lf 61029808136231) (lf 61029808136231)) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1204357) (lf 1204357)) (node (lf 10994520702000933650442) (lf 954848890426392604) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121510062301325) (lf 8560199054298754662412) (lf 121510062301325) (lf 121510062301325)) (node (lf 9076870068535266394278) (lf 8560262135479863541828) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 385055) (lf 12483354682) (lf 385055) (lf 385055)) (node (lf 11879678096) (lf 954863182198407222) (lf 11879678096) (lf 11879678096)) (node (lf 14698569875) (lf 7305793441184017317910) (lf 14698569875) (lf 14698569875)) (lf 7449927727)) (node (node (lf 152835740327954) (lf 1008918473160097803) (lf 152835740327954) (lf 152835740327954)) (node (lf 499771) (lf 981896876469731404) (lf 499771) (lf 499771)) (node (lf 122610245066955) (lf 7969876233336327274528) (lf 122610245066955) (lf 122610245066955)) (lf 1711431637323710524)) (node (node (lf 14966595743) (lf 119860458373196) (lf 14966595743) (lf 14966595743)) (node (lf 1026932878448541828) (lf 7969660049559096819724) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 141302345490593) (lf 8560145030894435418160) (lf 141302345490593) (lf 141302345490593)) (lf 3227943))) (node (node (node (lf 172037) (lf 3539301) (lf 172037) (lf 172037)) (node (lf 11068532865973856059404) (lf 8043600165833586163756) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6375989323) (lf 7010483405318030360596) (lf 6375989323) (lf 6375989323)) (node (lf 62129454227529) (lf 8191327260602071187536) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1695903) (lf 15435874315) (lf 1695903) (lf 1695903)) (node (lf 1515669) (lf 8265123229802647207990) (lf 1515669) (lf 1515669)) (node (lf 990910679573217428) (lf 7010510430214329516058) (lf 990910679573217428) (lf 990910679573217428)) (lf 974947)) (node (node (lf 120407060603027) (lf 1117018061242564708) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015844192414) (lf 9150593983432754987092) (lf 105015844192414) (lf 105015844192414)) (node (lf 6510321693) (lf 7969786164642314584102) (lf 6510321693) (lf 6510321693)) (lf 3350935)) (node (node (lf 123156108132508) (lf 125359358771296) (lf 123156108132508) (lf 123156108132508)) (node (lf 48933166964805) (lf 7453178237092054122508) (lf 48933166964805) (lf 48933166964805)) (node (lf 6778806339) (lf 8781695110963702595632) (lf 6778806339) (lf 6778806339)) (lf 3359031))) (node (node (node (lf 145140366835716) (lf 3359091) (lf 145140366835716) (lf 145140366835716)) (node (lf 3154468903) (lf 94565516771372) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412361) (lf 7674728321559367811092) (lf 53331750412361) (lf 53331750412361)) (lf 16040960227)) (node (node (lf 14026940557) (lf 837764092583575563) (lf 14026940557) (lf 14026940557)) (node (lf 101717107859607) (lf 8412697184591615311930) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577716423) (lf 7674728324857902694426) (lf 16577716423) (lf 16577716423)) (lf 2023543)) (node (node (lf 51129505521677) (lf 119858310889516) (lf 51129505521677) (lf 51129505521677)) (node (lf 5570617411) (lf 9150621013826612281444) (lf 5570617411) (lf 5570617411)) (node (lf 6510338079) (lf 7305793449980110340134) (lf 6510338079) (lf 6510338079)) (lf 3326221)) (node (node (lf 12013887651) (lf 8264916049926136627228) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 7305658327697637818380) (lf 1663051) (lf 1663051)) (node (lf 15638241507) (lf 999907981276201030) (lf 15638241507) (lf 15638241507)) (lf 3547567))) (node (node (node (lf 112710479126669) (lf 3473789) (lf 112710479126669) (lf 112710479126669)) (node (lf 8781505959783715651750) (lf 1008900882047959084) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1008921229322190992) (lf 828750302432985110) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 7584194605)) (node (node (lf 12013756563) (lf 1008906378532012043) (lf 12013756563) (lf 12013756563)) (node (lf 16644513974) (lf 1026943867054456904) (lf 16644513974) (lf 16644513974)) (node (lf 1549304248956297288) (lf 7305703374689027883040) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 1693419988264583256)) (node (node (lf 990878240020267148) (lf 116560715481146) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55530505183301) (lf 1044931878425788464) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332689952801) (lf 7305703380186586021930) (lf 53332689952801) (lf 53332689952801)) (lf 3293463)) (node (node (lf 127005338427555) (lf 837755300114546716) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535388872717) (lf 882806691430170636) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608643271) (lf 8560181067388035842110) (lf 128108608643271) (lf 128108608643271)) (lf 3391821))))) (node (node (node (node (node (lf 286725) (lf 3260753) (lf 286725) (lf 286725)) (node (lf 1035927981061849222) (lf 1116978477548503068) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114897932) (lf 7453340366678639755276) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 135805324288199) (lf 7674737355146901635140) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 6346382602072256233604) (lf 3408255) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7583703087) (lf 1116987273641852972) (lf 7583703087) (lf 7583703087)) (node (lf 1728595) (lf 7674593214670058078230) (lf 1728595) (lf 1728595)) (lf 1941709)) (node (node (lf 10182981046450943836164) (lf 954865381221548043) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11584834534455803985946) (lf 126451354222664) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 136354476007636) (lf 891813892027105312) (lf 136354476007636) (lf 136354476007636)) (lf 141303956185305)) (node (node (lf 4228128799) (lf 12483166266) (lf 4228128799) (lf 4228128799)) (node (lf 97926681079912863791333380) (lf 5682263784414951669772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600452128) (lf 855785096081817648) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3277083))) (node (node (node (lf 1335431) (lf 3277151) (lf 1335431) (lf 1335431)) (node (lf 102816082649251) (lf 981870488190664732) (lf 102816082649251) (lf 102816082649251)) (node (lf 8117504253868195217548) (lf 7231799298206673846292) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1908841) (lf 8191264204709729747014) (lf 1908841) (lf 1908841))) (node (node (lf 1187975) (lf 13690830859) (lf 1187975) (lf 1187975)) (node (lf 1532083) (lf 100063074910262) (lf 1532083) (lf 1532083)) (node (lf 102762974708232082422267924) (lf 7969930271034297679894) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 62129856946257)) (node (node (lf 12282224791) (lf 116555749425163) (lf 12282224791) (lf 12282224791)) (node (lf 4094009373) (lf 9150593979034708475980) (lf 4094009373) (lf 4094009373)) (node (lf 999920078253867162) (lf 8560199065293870940192) (lf 999920078253867162) (lf 999920078253867162)) (lf 7449862207)) (node (node (lf 14966579351) (lf 136353133035596) (lf 14966579351) (lf 14966579351)) (node (lf 56629748359235) (lf 6272568601973985820684) (lf 56629748359235) (lf 56629748359235)) (node (lf 123709622460577) (lf 7453376415266868084784) (lf 123709622460577) (lf 123709622460577)) (lf 3457321))) (node (node (node (lf 10000375941) (lf 3244399) (lf 10000375941) (lf 10000375941)) (node (lf 15906218155) (lf 7822257251347178405932) (lf 15906218155) (lf 15906218155)) (node (lf 14027448523) (lf 828753600833699860) (lf 14027448523) (lf 14027448523)) (node (lf 66528037642313) (lf 8781695132953935151192) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2214731789) (lf 16644137080) (lf 2214731789) (lf 2214731789)) (node (lf 65425170161703) (lf 8486511180285328752694) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564352199) (lf 7231889373497756303386) (lf 14564352199) (lf 14564352199)) (lf 13651122103079349665842)) (node (node (lf 6862900449933387776138) (lf 10469572636) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228358177) (lf 8486511200076538052698) (lf 4228358177) (lf 4228358177)) (node (lf 14832853205) (lf 909828290939273254) (lf 14832853205) (lf 14832853205)) (lf 3383707)) (node (node (lf 2886000675) (lf 15301738596) (lf 2886000675) (lf 2886000675)) (node (lf 7047028807) (lf 6272613637970259607564) (lf 7047028807) (lf 7047028807)) (node (lf 1892579) (lf 999903583229689918) (lf 1892579) (lf 1892579)) (lf 3359035))) (node (node (node (lf 614411) (lf 3424633) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 8486421102795223040044) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192781) (lf 7969885233938512265236) (lf 62128917192781) (lf 62128917192781)) (lf 16040878251)) (node (node (lf 1543675923) (lf 981879282806915083) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 1026922977138868282) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568621060246) (lf 8560262112390119358490) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 974903)) (node (node (lf 88521223397525) (lf 136350985551916) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 909808496441638932) (lf 15235326147) (lf 15235326147)) (node (lf 15101321423) (lf 7453376409769309945894) (lf 15101321423) (lf 15101321423)) (lf 3293455)) (node (node (lf 1417349) (lf 819740898920677404) (lf 1417349) (lf 1417349)) (node (lf 120410282221763) (lf 7010528436916257636364) (lf 120410282221763) (lf 120410282221763)) (node (lf 15638241477) (lf 972891881070067792) (lf 15638241477) (lf 15638241477)) (lf 3162439)))) (node (node (node (node (lf 548875) (lf 3178841) (lf 548875) (lf 548875)) (node (lf 7046832167) (lf 8486421093999130017820) (lf 7046832167) (lf 7046832167)) (node (lf 114912724082829) (lf 7453376395475658784780) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407143526567) (lf 7674755369545411149892) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7527046286980775231620) (lf 3539327) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7583703085) (lf 8043618185729653817398) (lf 7583703085) (lf 7583703085)) (node (lf 14698586323) (lf 7674638250666331865110) (lf 14698586323) (lf 14698586323)) (lf 15906480301)) (node (node (lf 10537312389) (lf 1035930178205564986) (lf 10537312389) (lf 10537312389)) (node (lf 105015911211163) (lf 8265096220299510841420) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909840411) (lf 999900283084193824) (lf 52232909840411) (lf 52232909840411)) (lf 1153058410315186392)) (node (node (lf 6375596059) (lf 14630469704) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 6493920523659648335884) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025212113) (lf 972878686393663536) (lf 123710025212113) (lf 123710025212113)) (lf 3490077))) (node (node (node (lf 1597579) (lf 3440993) (lf 1597579) (lf 1597579)) (node (lf 6862972516324592599178) (lf 1008892085954936860) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898083468) (lf 7010456383720266088468) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66528037642343) (lf 8560226107782356140102) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1302667) (lf 14630469643) (lf 1302667) (lf 1302667)) (node (lf 12282388643) (lf 8265060179407863906358) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530389) (lf 828750302701420570) (lf 119311307530389) (lf 119311307530389)) (lf 62129454063665)) (node (node (lf 85231410240267290920763402) (lf 119856096477274) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228309039) (lf 8412697198885266473044) (lf 4228309039) (lf 4228309039)) (node (lf 1810525) (lf 7010528451209908797478) (lf 1810525) (lf 1810525)) (lf 210014103650366)) (node (node (lf 2214846493) (lf 126458065109076) (lf 2214846493) (lf 2214846493)) (node (lf 1468229558448218178) (lf 6125012663782550487052) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 8302034753247350751392) (lf 8560181059691454447664) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3260715))) (node (node (node (lf 13221666949) (lf 3375473) (lf 13221666949) (lf 13221666949)) (node (lf 15906218125) (lf 837764096207568940) (lf 15906218125) (lf 15906218125)) (node (lf 13893198023) (lf 7010555462912068419604) (lf 13893198023) (lf 13893198023)) (lf 136904835916005)) (node (node (lf 401425) (lf 85771235688476) (lf 401425) (lf 401425)) (node (lf 11437512784544503480342) (lf 8043699252721969889338) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14967054487) (lf 7305703371390492999706) (lf 14967054487) (lf 14967054487)) (lf 1859795)) (node (node (lf 8043618172539877081226) (lf 126454307012636) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926021685280) (lf 1026940569324912730) (lf 175926021685280) (lf 175926021685280)) (node (lf 15101305037) (lf 1044936279760633894) (lf 15101305037) (lf 15101305037)) (lf 3260681)) (node (node (lf 1368227) (lf 16643981424) (lf 1368227) (lf 1368227)) (node (lf 5973286981) (lf 7305631306099873546252) (lf 5973286981) (lf 5973286981)) (node (lf 1859747) (lf 936856486981271620) (lf 1859747) (lf 1859747)) (lf 3350935))) (node (node (node (lf 1663115) (lf 3539321) (lf 1663115) (lf 1663115)) (node (lf 16040468655) (lf 954857686519414828) (lf 16040468655) (lf 16040468655)) (node (lf 101553310987325458780586000) (lf 8560226080294565445652) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 130857723248810)) (node (node (lf 10134659219) (lf 94565516541963) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1117004865827602504) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 7305658338692754096160) (lf 1777753) (lf 1777753)) (lf 16712130743)) (node (node (lf 121506572230805) (lf 119858981978166) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161633475) (lf 101165808132128) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926708908190) (lf 8560181054193896308774) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3227925)) (node (node (lf 125355869618308) (lf 8264961085922410414108) (lf 125355869618308) (lf 125355869618308)) (node (lf 14698504387) (lf 8191120057635816423436) (lf 14698504387) (lf 14698504387)) (node (lf 61029942616135) (lf 7305793463174249873470) (lf 61029942616135) (lf 61029942616135)) (lf 3342663)))) (node (node (node (node (lf 9518817198302440800260) (lf 3359067) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 1400875) (lf 8265096193911231774748) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 7674755338759085572108) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407143297191) (lf 8560226106682844512324) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 253963) (lf 11543085067) (lf 253963) (lf 253963)) (node (lf 11879694508) (lf 837769593765707830) (lf 11879694508) (lf 11879694508)) (node (lf 1728707) (lf 1044936278686892054) (lf 1728707) (lf 1728707)) (lf 7584211023)) (node (node (lf 1237015) (lf 123151745351691) (lf 1237015) (lf 1237015)) (node (lf 104466155389082) (lf 9150539935839179931724) (lf 104466155389082) (lf 104466155389082)) (node (lf 12765561280206010400794) (lf 8560145022098342395936) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 893021)) (node (node (lf 10805829787) (lf 917576) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182341) (lf 7305577262904345001996) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025179297) (lf 7305766433879904206896) (lf 123710025179297) (lf 123710025179297)) (lf 3244321))) (node (node (node (lf 7158066364012550996100) (lf 3391845) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068316686594672508940) (lf 819749695013699628) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 6376005711) (lf 7969687075554907602964) (lf 6376005711) (lf 6376005711)) (node (lf 8121032807) (lf 8781650087062056714310) (lf 8121032807) (lf 8121032807))) (node (node (lf 1433735) (lf 15301927012) (lf 1433735) (lf 1433735)) (node (lf 1515699) (lf 8412670160794827784246) (lf 1515699) (lf 1515699)) (node (lf 119311307415701) (lf 7969714100451206758426) (lf 119311307415701) (lf 119311307415701)) (lf 13577312604388730732592)) (node (node (lf 102815008792731) (lf 123152819290123) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911309471) (lf 8412724220483030745172) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241869853) (lf 828759099599880230) (lf 6241869853) (lf 6241869853)) (lf 3227907)) (node (node (lf 123705863938193) (lf 125358956118106) (lf 123705863938193) (lf 123705863938193)) (node (lf 15503843527) (lf 7010456379322219577356) (lf 15503843527) (lf 15503843527)) (node (lf 9445746396616225063072) (lf 8191327243009885143088) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3457325))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (node (lf 3288719399) (lf 1008900880974020652) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 936849887495585812) (lf 16040714439) (lf 16040714439)) (lf 136355080093924)) (node (node (lf 5436219409) (lf 1008892084880637963) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091751) (lf 8412670162993851039802) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967005383) (lf 8191210137324945391642) (lf 14967005383) (lf 14967005383)) (lf 991349)) (node (node (lf 15944730714125) (lf 102266124582956) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 8486529217773582450784) (lf 4765294659) (lf 4765294659)) (node (lf 14832738461) (lf 7969849215037097885734) (lf 14832738461) (lf 14832738461)) (lf 3244301)) (node (node (lf 11476983971) (lf 7527046286976412385308) (lf 11476983971) (lf 11476983971)) (node (lf 7047094345) (lf 6494001588452941152268) (lf 7047094345) (lf 7047094345)) (node (lf 13134604255219359170628) (lf 1071964475802632260) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3473729))) (node (node (node (lf 81000833945388945089052676) (lf 3391869) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226791) (lf 8486484153190006341676) (lf 12819226791) (lf 12819226791)) (node (lf 123709085573325) (lf 828747003898052630) (lf 123709085573325) (lf 123709085573325)) (lf 1941613)) (node (node (lf 10403111059) (lf 954863182198259723) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 1026940568519524424) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769417) (lf 828759099197227040) (lf 66526963769417) (lf 66526963769417)) (lf 2039929)) (node (node (lf 720662262378037388) (lf 12214730806) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 42336097181763) (lf 1071947978631921702) (lf 42336097181763) (lf 42336097181763)) (node (lf 53332690051105) (lf 8191327237512327004198) (lf 53332690051105) (lf 53332690051105)) (lf 3211543)) (node (node (lf 6912598055) (lf 8043618171436002656284) (lf 6912598055) (lf 6912598055)) (node (lf 44535388921869) (lf 7305703363693911605260) (lf 44535388921869) (lf 44535388921869)) (node (lf 108203214782563847118798886) (lf 8560172060188781084734) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 9150539909450900865052) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323533) (lf 8781559983183671934988) (lf 130306155323533) (lf 130306155323533)) (node (lf 8781695141208057757862) (lf 8560289157077627813956) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 647199) (lf 12482723851) (lf 647199) (lf 647199)) (node (lf 3959873587) (lf 981884780365283382) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 7674728322658879438870) (lf 1744981) (lf 1744981)) (lf 13503521126143398363182)) (node (node (lf 152835740385303) (lf 1026932871938015243) (lf 152835740385303) (lf 152835740385303)) (node (lf 4094124077) (lf 9150566957436944203852) (lf 4094124077) (lf 4094124077)) (node (lf 122610245066907) (lf 8191237162221244547104) (lf 122610245066907) (lf 122610245066907)) (lf 2105581)) (node (node (lf 10671579287) (lf 123158993305676) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276495052932) (lf 8191020978444014092300) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 123709890961617) (lf 7305793455477668479024) (lf 123709890961617) (lf 123709890961617)) (lf 3260711))) (node (node (node (lf 565253) (lf 3359079) (lf 565253) (lf 565253)) (node (lf 11068532865974057410572) (lf 8264961094718503436332) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 7449731147) (lf 7231844334202947633172) (lf 7449731147) (lf 7449731147)) (node (lf 7584161893) (lf 8560262142076933308496) (lf 7584161893) (lf 7584161893))) (node (node (lf 1695919) (lf 1106032) (lf 1695919) (lf 1695919)) (node (lf 12349489300) (lf 8412697182392592056374) (lf 12349489300) (lf 12349489300)) (node (lf 972894631594852500) (lf 7305658335394219212826) (lf 972894631594852500) (lf 972894631594852500)) (lf 974899)) (node (node (lf 120409073885339) (lf 136348770959472) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015844126878) (lf 8486529211176512684116) (lf 105015844126878) (lf 105015844126878)) (node (lf 6241820749) (lf 8560081975002093977638) (lf 6241820749) (lf 6241820749)) (lf 3449251)) (node (node (lf 1008894837821505680) (lf 126458870415456) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4899528773) (lf 7674539165976971395084) (lf 4899528773) (lf 4899528773)) (node (lf 15504023779) (lf 882809992917844030) (lf 15504023779) (lf 15504023779)) (lf 3408183))) (node (node (node (lf 1138699) (lf 3391859) (lf 1138699) (lf 1138699)) (node (lf 4228243499) (lf 7822338316140471222316) (lf 4228243499) (lf 4228243499)) (node (lf 62127843434569) (lf 7969876226739257507860) (lf 62127843434569) (lf 62127843434569)) (lf 16040960203)) (node (node (lf 11879587985) (lf 837764098019508268) (lf 11879587985) (lf 11879587985)) (node (lf 135802102669479) (lf 981886980865081402) (lf 135802102669479) (lf 135802102669479)) (node (lf 14966907031) (lf 8560172040397571784730) (lf 14966907031) (lf 14966907031)) (lf 991351)) (node (node (lf 33537050976269) (lf 123156845821996) (lf 33537050976269) (lf 33537050976269)) (node (lf 6644359235) (lf 1117018059967430756) (lf 6644359235) (lf 6644359235)) (node (lf 6376087631) (lf 7674728331454972461094) (lf 6376087631) (lf 6376087631)) (lf 3162383)) (node (node (lf 15235113123) (lf 8412490002516081475612) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 7453232280287582666764) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676963) (lf 1044943977549987910) (lf 15906676963) (lf 15906676963)) (lf 3178821))) (node (node (node (lf 112711552868493) (lf 3506557) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 9150593961442522431532) (lf 1450033) (lf 1450033)) (node (lf 114912791199888) (lf 7231844335302459260950) (lf 114912791199888) (lf 114912791199888)) (lf 7315693645)) (node (node (lf 14161240211) (lf 1035927979182309430) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 123152819290184) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 7969786161343779700768) (lf 15101272277) (lf 15101272277)) (lf 1693419988130267224)) (node (node (lf 990879889489035404) (lf 119859250413626) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042054213) (lf 104465953628222) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332555800609) (lf 1044936280029069354) (lf 53332555800609) (lf 53332555800609)) (lf 3326231)) (node (node (lf 127005875298467) (lf 918820090991411228) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132458639373) (lf 891813890684928012) (lf 51132458639373) (lf 51132458639373)) (node (lf 128108608643239) (lf 7969930293024530235454) (lf 128108608643239) (lf 128108608643239)) (lf 3457357))))) (node (node (node (node (node (lf 548869) (lf 3342673) (lf 548869) (lf 548869)) (node (lf 1035927981531652230) (lf 7822338307344378200092) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724082885) (lf 8560145011103226118156) (lf 114912724082885) (lf 114912724082885)) (node (lf 135805324288167) (lf 7969885260326791331908) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7526974222789667537028) (lf 3441023) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7583703087) (lf 837769591081353270) (lf 7583703087) (lf 7583703087)) (node (lf 6107603027) (lf 8560036930209727168534) (lf 6107603027) (lf 6107603027)) (lf 1941677)) (node (node (lf 1243039678052057092) (lf 981886979388424203) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11584834533905444192282) (lf 1117019159478976584) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1794139) (lf 909828290536620064) (lf 1794139) (lf 1794139)) (lf 141303956185273)) (node (node (lf 6375612447) (lf 136351925076026) (lf 6375612447) (lf 6375612447)) (node (lf 97926681115941660810297348) (lf 5903624713299868942348) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738332016672) (lf 882806693846089776) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3326235))) (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 11745452195) (lf 9150566931048665137180) (lf 11745452195) (lf 11745452195)) (node (lf 8707800064226900869260) (lf 6125012668180596998164) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129454243941) (lf 8781560015069509140550) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1302673) (lf 14228185172) (lf 1302673) (lf 1302673)) (node (lf 1466531) (lf 1116992771199664182) (lf 1466531) (lf 1466531)) (node (lf 102762974726248130400518164) (lf 8560226081394077073430) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 62129856913489)) (node (node (lf 819742003734659206) (lf 1008926169741606923) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564735) (lf 8486529206778466173004) (lf 1564735) (lf 1564735)) (node (lf 999920078253801626) (lf 8560226086891635212320) (lf 999920078253801626) (lf 999920078253801626)) (lf 210014640652382)) (node (node (lf 14966841503) (lf 119860995244116) (lf 14966841503) (lf 14966841503)) (node (lf 56630151028807) (lf 7231799293808627335180) (lf 56630151028807) (lf 56630151028807)) (node (lf 141302345441441) (lf 7674737344151785357360) (lf 141302345441441) (lf 141302345441441)) (lf 3162411))) (node (node (node (lf 1155205) (lf 3285391) (lf 1155205) (lf 1155205)) (node (lf 11879686285) (lf 8043618180232095678508) (lf 11879686285) (lf 11879686285)) (node (lf 14027448519) (lf 7305658332095684329492) (lf 14027448519) (lf 14027448519)) (node (lf 8121098345) (lf 8781695136252470034526) (lf 8121098345) (lf 8121098345))) (node (node (lf 3288473613) (lf 774704900767711243) (lf 3288473613) (lf 3288473613)) (node (lf 11437260579116744491030) (lf 1008906379606097974) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14564352151) (lf 7674611231267590848538) (lf 14564352151) (lf 14564352151)) (lf 2023651)) (node (node (lf 8043492070650799079562) (lf 116558702215196) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228259873) (lf 1008926170815397978) (lf 4228259873) (lf 4228259873)) (node (lf 14832853197) (lf 936849888703545382) (lf 14832853197) (lf 14832853197)) (lf 3178761)) (node (node (lf 3422871587) (lf 136354743648356) (lf 3422871587) (lf 3422871587)) (node (lf 48933703852101) (lf 828750301761896460) (lf 48933703852101) (lf 48933703852101)) (node (lf 15504007363) (lf 1044939579503476798) (lf 15504007363) (lf 15504007363)) (lf 3391803))) (node (node (node (lf 1155211) (lf 3449251) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 918828889500385324) (lf 11879702699) (lf 11879702699)) (node (lf 62127843418129) (lf 8191246162823429537812) (lf 62127843418129) (lf 62127843418129)) (lf 16040681643)) (node (node (lf 1812111379) (lf 981879286095626284) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322663) (lf 954875276826345544) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108004269683425430) (lf 6494001599448057430048) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 7986798647)) (node (node (lf 88521223397517) (lf 102266795671606) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 909809595953266710) (lf 13624729795) (lf 13624729795)) (node (lf 15101321375) (lf 7674737338654227218470) (lf 15101321375) (lf 15101321375)) (lf 3326223)) (node (node (lf 1876141) (lf 7527091322972686172188) (lf 1876141) (lf 1876141)) (node (lf 13758980291) (lf 7231889365801174908940) (lf 13758980291) (lf 13758980291)) (node (lf 15906676933) (lf 1044949475108126800) (lf 15906676933) (lf 15906676933)) (lf 3211591)))) (node (node (node (node (lf 286739) (lf 3227993) (lf 286739) (lf 286739)) (node (lf 860199) (lf 918820093407363100) (lf 860199) (lf 860199)) (node (lf 121509793849541) (lf 7674737324360576057356) (lf 121509793849541) (lf 121509793849541)) (node (lf 127008828350631) (lf 8560199085085080240196) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 139275) (lf 1105931) (lf 139275) (lf 139275)) (node (lf 401425) (lf 8264979114614571089974) (lf 401425) (lf 401425)) (node (lf 14295916739) (lf 8560081966206000955414) (lf 14295916739) (lf 14295916739)) (lf 1957999)) (node (node (lf 14295474325) (lf 102262098051083) (lf 14295474325) (lf 14295474325)) (node (lf 102816351084699) (lf 8412670172889455689804) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765570287955625001034) (lf 1044936279357980704) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 1153058410315186360)) (node (node (lf 4228112407) (lf 15033172040) (lf 4228112407) (lf 4228112407)) (node (lf 125908377247941) (lf 828743704692031500) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025212065) (lf 999900284157935664) (lf 123710025212065) (lf 123710025212065)) (lf 3522845))) (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 9150593952646429409308) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 7231817312605183361044) (lf 1695823) (lf 1695823)) (node (lf 62129454243913) (lf 8191327255104513048646) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1433739) (lf 14630871130) (lf 1433739) (lf 1433739)) (node (lf 12282388627) (lf 918834387058524214) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 7010483408616565243930) (lf 117112149942421) (lf 117112149942421)) (lf 13577312605488510992464)) (node (node (lf 85232590831888008332066826) (lf 1117012563684425818) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 516151) (lf 8486484175180238897236) (lf 516151) (lf 516151)) (node (lf 6510321755) (lf 7305676356389798494246) (lf 6510321755) (lf 6510321755)) (lf 17249018081)) (node (node (lf 6509830173) (lf 14227996756) (lf 6509830173) (lf 6509830173)) (node (lf 1468229558850879559) (lf 6272586616372495335436) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 9445746397716005191840) (lf 8560199074089963962416) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3309867))) (node (node (node (lf 1613957) (lf 3408241) (lf 1613957) (lf 1613957)) (node (lf 1062946280693907596) (lf 918828887084433452) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972619) (lf 7674638249566820237332) (lf 14966972619) (lf 14966972619)) (lf 136355080093924)) (node (node (lf 663569) (lf 918820090991050763) (lf 663569) (lf 663569)) (node (lf 105015777091763) (lf 8265060181606887161914) (lf 105015777091763) (lf 105015777091763)) (node (lf 16577667271) (lf 909828290133966874) (lf 16577667271) (lf 16577667271)) (lf 1859763)) (node (node (lf 1286173) (lf 10469900316) (lf 1286173) (lf 1286173)) (node (lf 175926021586976) (lf 9150612001129799385178) (lf 175926021586976) (lf 175926021586976)) (node (lf 15101304989) (lf 1071957877524906022) (lf 15101304989) (lf 15101304989)) (lf 3326217)) (node (node (lf 1400995) (lf 6715389547731715719196) (lf 1400995) (lf 1400995)) (node (lf 7047028805) (lf 7453205258689818394636) (lf 7047028805) (lf 7047028805)) (node (lf 1876069) (lf 972885284000301124) (lf 1876069) (lf 1876069)) (lf 3375425))) (node (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 9150539918246993887276) (lf 11745452199) (lf 11745452199)) (node (lf 101553901283135817486237712) (lf 8560262109091584475156) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 130857723052202)) (node (node (lf 10403094675) (lf 837769590141796363) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 1008922871206674504) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 7674593220167616217120) (lf 53332287332425) (lf 53332287332425)) (lf 2023655)) (node (node (lf 121506572230797) (lf 123157516910646) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235375299) (lf 909815093511405600) (lf 15235375299) (lf 15235375299)) (node (lf 1843297) (lf 8560199068592405823526) (lf 1843297) (lf 1843297)) (lf 3277077)) (node (node (lf 1368103) (lf 819740901605031964) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 8781415867995595816972) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61029942616103) (lf 7674728344649111994430) (lf 61029942616103) (lf 61029942616103)) (lf 3457353)))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 90067113590792198824411146) (lf 8412670146501176623132) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323589) (lf 7969903243938975268876) (lf 130306155323589) (lf 130306155323589)) (node (lf 135805189808295) (lf 8781587035567761784900) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385035) (lf 12214919222) (lf 385035) (lf 385035)) (node (lf 97318457409680) (lf 9150422830154240180278) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728659) (lf 8191210135125922136086) (lf 1728659) (lf 1728659)) (lf 7584210991)) (node (node (lf 1252030385236402194) (lf 954875276826345483) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 102816283967642) (lf 8265123241897275113548) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610379350219) (lf 7305793446681575456800) (lf 122610379350219) (lf 122610379350219)) (lf 892989)) (node (node (lf 10805829783) (lf 16643981384) (lf 10805829783) (lf 10805829783)) (node (lf 1026937276964839618) (lf 7453151215494289850380) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 141302345490641) (lf 7674701315354766327856) (lf 141302345490641) (lf 141302345490641)) (lf 3277089))) (node (node (node (lf 1089541) (lf 3424613) (lf 1089541) (lf 1089541)) (node (lf 11068532865974057410602) (lf 7527091331768779194412) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 7449747535) (lf 6272613642368306118676) (lf 7449747535) (lf 7449747535)) (node (lf 7047274569) (lf 8191291228506517274698) (lf 7047274569) (lf 7047274569))) (node (node (lf 1695879) (lf 15301640203) (lf 1695879) (lf 1695879)) (node (lf 12416606357) (lf 8486457137089800208438) (lf 12416606357) (lf 12416606357)) (node (lf 121510330671253) (lf 6272640667264605274138) (lf 121510330671253) (lf 121510330671253)) (lf 974965)) (node (node (lf 120407194837147) (lf 125351842578443) (lf 120407194837147) (lf 120407194837147)) (node (lf 860289795624386718) (lf 8486511196778003169364) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510321749) (lf 7010555472807673069606) (lf 6510321749) (lf 6510321749)) (lf 3252619)) (node (node (lf 88521290514576) (lf 14630649946) (lf 88521290514576) (lf 88521290514576)) (node (lf 1035941177349128326) (lf 7231817308207136849932) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859683) (lf 8560262124484747264048) (lf 1859683) (lf 1859683)) (lf 3506477))) (node (node (node (lf 598021) (lf 3506545) (lf 598021) (lf 598021)) (node (lf 4228259887) (lf 1026915279751938092) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 8560145015501272629268) (lf 16040845519) (lf 16040845519)) (lf 16644907238)) (node (node (lf 10805715085) (lf 1035913685531148316) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091735) (lf 954865383100809274) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967005335) (lf 7305793443383040573466) (lf 14967005335) (lf 14967005335)) (lf 958565)) (node (node (lf 18143888187405) (lf 11543314476) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 1035951067114553440) (lf 5033730115) (lf 5033730115)) (node (lf 1826911) (lf 8191210143922015158310) (lf 1826911) (lf 1826911)) (lf 3260685)) (node (node (lf 12013854883) (lf 7822194192156302082076) (lf 12013854883) (lf 12013854883)) (node (lf 7047159881) (lf 828753600296828940) (lf 7047159881) (lf 7047159881)) (node (lf 13134604257418583777348) (lf 936857586492899398) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3506497))) (node (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 981879284283686956) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556881) (lf 7010456384819777716246) (lf 123709085556881) (lf 123709085556881)) (lf 7584194661)) (node (node (lf 12013723795) (lf 981884780365135883) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1035947767908483144) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549291054346960968) (lf 7010555469509138186272) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 13872496543863466164312)) (node (node (lf 990879889489084564) (lf 12482838586) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55530236715075) (lf 101166881873968) (lf 55530236715075) (lf 55530236715075)) (node (lf 53332690018385) (lf 8560262118987189125158) (lf 53332690018385) (lf 53332690018385)) (lf 3227927)) (node (node (lf 6912663591) (lf 8264979100320919928860) (lf 6912663591) (lf 6912663591)) (node (lf 42336231399437) (lf 7453277316283856453644) (lf 42336231399437) (lf 42336231399437)) (node (lf 108203214755541699262988326) (lf 7674737351848366751806) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3342667)))) (node (node (node (node (lf 1597573) (lf 3162463) (lf 1597573) (lf 1597573)) (node (lf 102815948431523) (lf 8265123215508996046876) (lf 102815948431523) (lf 102815948431523)) (node (lf 121509793800333) (lf 8560226075896518934540) (lf 121509793800333) (lf 121509793800333)) (node (lf 9076843046387410583718) (lf 8781695121958818873412) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 647215) (lf 12483387450) (lf 647215) (lf 647215)) (node (lf 3691405347) (lf 1008906378532159542) (lf 3691405347) (lf 3691405347)) (node (lf 48933972254741) (lf 8191237156723686408214) (lf 48933972254741) (lf 48933972254741)) (lf 16040911055)) (node (node (lf 1252030385236402194) (lf 112157702848523) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 4094124061) (lf 8412724216084984234060) (lf 4094124061) (lf 4094124061)) (node (lf 122610245001371) (lf 7674737335355692335136) (lf 122610245001371) (lf 122610245001371)) (lf 2105565)) (node (node (lf 12819095707) (lf 125358016593996) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 8559955859918876213260) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709890961569) (lf 7674728336952530599984) (lf 123709890961569) (lf 123709890961569)) (lf 3309863))) (node (node (node (lf 1409392645) (lf 3424615) (lf 1409392645) (lf 1409392645)) (node (lf 11879686315) (lf 8486322023603420708908) (lf 11879686315) (lf 11879686315)) (node (lf 6375989319) (lf 7305631310497920057364) (lf 6375989319) (lf 6375989319)) (node (lf 66527500738633) (lf 8560289163674697580624) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7600842271574581133446) (lf 917515) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1499191) (lf 981884781841825846) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 7453232287984164061210) (lf 990909030104334484) (lf 990909030104334484)) (lf 811091)) (node (node (lf 102815008776339) (lf 94568469331996) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015575691422) (lf 1026937270790029396) (lf 105015575691422) (lf 105015575691422)) (node (lf 6241820701) (lf 855785095410728998) (lf 6241820701) (lf 6241820701)) (lf 3482023)) (node (node (lf 123156108132496) (lf 15033303136) (lf 123156108132496) (lf 123156108132496)) (node (lf 48933703852103) (lf 7969687071156861091852) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876195) (lf 891817192172601406) (lf 1876195) (lf 1876195)) (lf 3424567))) (node (node (node (lf 106507) (lf 3252619) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 8043699245025388494892) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192783) (lf 8191237155624174780436) (lf 62128917192783) (lf 62128917192783)) (lf 16040960171)) (node (node (lf 14027071633) (lf 94562832187403) (lf 14027071633) (lf 14027071633)) (node (lf 135802102669463) (lf 9150566947541339553850) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577716375) (lf 7969885237237047148570) (lf 16577716375) (lf 16577716375)) (lf 8121147495)) (node (node (lf 51129237020685) (lf 125355869110316) (lf 51129237020685) (lf 51129237020685)) (node (lf 13356277955) (lf 1117019159479058534) (lf 13356277955) (lf 13356277955)) (node (lf 12913153249393756454942) (lf 7969876236634862157862) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211535)) (node (node (lf 1417379) (lf 8486276978811053899804) (lf 1417379) (lf 1417379)) (node (lf 12175202411205714526218) (lf 8560036924712169029644) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15369789637) (lf 1071965575314260038) (lf 15369789637) (lf 15369789637)) (lf 3195205))) (node (node (node (lf 95118293049477) (lf 3539325) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719405) (lf 8486529189186280128556) (lf 3288719405) (lf 3288719405)) (node (lf 1008921229322190992) (lf 7305631311597431685142) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 7315693613)) (node (node (lf 7748434236364146507923) (lf 100063074762763) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 1035953265466703944) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885013) (lf 8560081971703559094304) (lf 16711885013) (lf 16711885013)) (lf 136905775456473)) (node (node (lf 1302559) (lf 123157785346106) (lf 1302559) (lf 1302559)) (node (lf 55530236715013) (lf 936853183950094398) (lf 55530236715013) (lf 55530236715013)) (node (lf 53332287299617) (lf 8560145027595900534826) (lf 53332287299617) (lf 53332287299617)) (lf 3162395)) (node (node (lf 127005875364007) (lf 1008892084880998428) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827939109294114947140) (lf 909828289194442764) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 135805726957799) (lf 8191291221909447508030) (lf 135805726957799) (lf 135805726957799)) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p33042 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8b2739c06b1ce50ede02a83b6824f0144093408780ce021a042c0670109022e033808a9cbb01a472e414780d2051a0a2c0690289052e034814a9fbb1a243914fdb832e1e76028879c9fb30184073815102593f5e2e580349fab106423e47b590aa1ed27e9c41d1d153f4606b81b69f9f01440cb81269f9b17941cd4fcb8b4a06ea7e4c56d1f8f124c2944f618d0e093a3c2cf610f093f1606f847c9f870cac54647f78f9a1fda3bfc86f0efd3f0607281169f7f01a40d08fb89f7b065c05f4ed5839a07b23b1c62f1da902863b180a09f77038422380be9f7303847dbc449017d3ed619789e29f6709b414c476f908e1dba7d8c6ab08dd3ebe03187369f5b1f943a34fab80ca1cec7c74fa98f021f9a7d3c3f108f93e961ac83e09f471b5419d4fa181c21d823f9c7e70fd321c43f9476180d6099c05f475d81421d743b0886f10be1d1c3f48f9f80b6001c1d44f9d80a609a405f4f9b879211b27cbc18b00c23e5a7ccc0ab017a0a5a7cbc0e91f2b0b0c39b4f9381560a627c8c03900ed3e3e21883591f1b0f041d54f8b8ffe11ba7c4c5a509011d9e3b380a09f0f029c05c82969d2315ec7484f858e96200a7c1c75d01413e0608784be90bb21dc42e86c49eff00f41e7805a9e0f02e40598f069efb15ec2394f7b814e02e414c4f798eee1e0a78fc01501423c7c39947af904e1eba7bbc0bd09011f8642f87e08fdb1f343f6475f8ebe0282748c0a108e63a443ae4f758ed6040a793c1cd1e4d3dce061807300b63dc63a587549ea7014c7a94f6f833e3db6135833c842f018c10b4f6b84261e944344f6981ba3d6a7a8c6d51ea13d9e18d832b06953d9644287c790ee1f1a7b1c7770f293d8642387ac9ebf201c3e6875a9ebb1ebc41387589eb709a414c4f5981b2091c1494f3980ce03641238f389eaf21943e94f5584d20802405c6f90e36218c43b88748f4b21543d247418e82202a7a9c2691e0d160e24185829ea31b7437c4f4f910a205e43b88169e9b0a441a5486590ce21923b2c76501413d2e08082bc901321dc4044ef189fa12ea3e2c34b1de21f127a4c19f06813d1e3148e709e8b0a7419883029e17035c7854f43805e006c0f6476b8ed621c43a44f41889602fa79fc4570ad93c4602881a31e211ea610c80a11e3e1ea23d3c86f0f4d1e6e42f879a9e7b1e543a5c85f0e953cee44187c49ceb037c2d281be8ea721c43a948818e561c6c73a88809e73011c0424f3790e21ea239dc7ed01421cec3b34f358ec20282799c0a107561d84798c85f0fd13cbe1ac83b09e5b01b4795c445017d3ca679480a08eef217c3bb4f298eee217c3b0473781421d8439b8777023d3c2e03381711e151dce43787729e1b028478687469e4f09d402982d504013c9642387849e47062408b478190e21e023f2c86f0fc93c8639b87e907513c7e438875e9e3b1e440d8414980d2052278dc0e91e3302843b08f178e6e1ddc08c479d81da049a3bcc779108e1e7278ac77310de1d1a789c7930f3f21c43b547398e721e7a788c2d7024d3c3e06c8296829b01a407a814c9e1b21bc3ae4f0b808a0212784c05304ea3c1e0e682009e0b014c13a81cd0405214e358873f8e7e214a730c06902990cee36e8e6086730cec05c83389e0702ec19e47c38aa212e23a1c7430f853c0627f87109dff075c0ec86d28e831d044354efd80f610b277dc6df0c661bda3a2c8610e8a220477cc6dd0e553b6e76d87c48e7b219439e87d306953bde15182bc9deb1bb417c87109de73ac401a4ef18e8a1f3a777c7cf1ddb1d144408ee69dd7073c02381ec9dd3122c27f8ee49dcf1b943954ee5821e12ea771c7cf0f77220c3dd46fb8daa1bea770c5470e453b7e07d86d29dbb206c41887c8902b220c40a4edb9106218276cc5030e5e1c3276bc6850a8e0fa42114ed58e4e1abc44088831099120e4328867105911e623c80ab09053b4e372832f05913b4600d803107313b3e0e881cf062d3b3626e84d501fd3a361b38e8c9d9717ec3694ec98e5e1962763c0a7015615b2762c0ab017606e2761c0550dde0eda760c7eb1d7f211c3bc4ebd80aa113475dc3b70c0b17ec30286d29d73066c2b64eb7816202dc01a4eb58dae175c759c71b106e219c43c4eb183a2074c36944e38dde138c02a844d076d3abe375870c9d5b1c2c2824eab832e06da754c457017d3a9e2a684289d4b1b1c36684e49d471ba43894ea1886211c274fc2b90da5207e437881e9d3b03b408941c18a9a10b20ddc1c1014e06ea74dc68d0e453a662cc8e978892120274ac6590ca61ba43694e9381ba0a62748c86f0ffd3a3e13686a29d1b01b422683ee89d313a436484e29d1716a42d087229d13165c2c687229d0f139427186ef1d0939fe03683611cfd3a162238e8380aa0d7c1db4e81888e120273fc407088a0fba73ec495092e39e273dc71b069621d443b87d09cf307ac0f180349cef15543914e75910621ca739c1d5045939c636a86f90ba639be431883590ee20d2736c2371cd71c6c3da885510f539a63468e678a9a1c8a732c6d1021a0af2731c52f0a21398637c872910c2397e44188809cbb03f40a34e5b8d9a1b2430f861904ee080272cc6d50dc21bea72bc31b064627ea72ac32113c1394e24784910069394633d828d0d69393e14e83291c9b0c6c1804e4b851a19ec11b4e4983ee084a37bc6d50ded) (ReplayFast.packedGroup 6 0x88c5d7510f83324436138833ea217123425c51098a0643c286ac31b21a9441e1b383b6a20b1bac38851038d161c8a880c6870e450e860ca80df037d0e5e1cb801f074143fe2068478a1fb216c87dc73f0d6943e606d8088a1ef01242088361073143d63838722a1e71cbc39150f18a8a123425d50ef87d2423a876c13d1fed43ae40488350ba21afc25050e98a7a0e042014ef189163bc2873c48d097d439637984eaa1c71bcc17850e1891612f286fc6471ea1437624584baa1b70a9486cc223062d435e2df866aa1ab0cac18250d38a8e0fa429150d18a92433e09e85248a27156428950cd8dba1bea865c2710679432614886b48803119433c8400a18f0dcc2e841618a760582862c48d0a4542d629890b4836b3d5c1a641b3836a06cc05f50c3851a08e2860c327069942fe111866c8a2b206c28a50bd84460c4285dc22321730a94188416180c2017c19181af02c142de43286faa16b121c28a4f4984e20c347a44cd580ce035c05f4c978a8e14a263cc049010d31de63b8189192d31de63c8c770322335263cc18f0316064c63c504b81be412a64bc18d0316325a7dbc19b01be3eda859c8751d82047a858c03f018a42b443790af8ee61d42856c15700e542ae2e2866aa153031c1fb804100ed429e2a7817ca14b00f41de83ab21473eb402d50a1a13e36a41e68d9ca13f0ef41e18da0a13b30742f98c0c8ad315a42498522a137067407a8144a1331a3421550978a3a39722d9c0ab0b8a3fe22d6c5b30e3e16b2818c073206206c284ac0fb054a0512849c19d024d42460c782c3022d423e24985430ac2148a846c0ef032a05940a2508b83da0a9c15e4f5d84b607147ae5089819201041fd8076a04f1a0c8135087828a052407e8522a10b168c3915083833206fa840c0e1052d3f5e34382969c6f17347eb4e219c6e10d421f8e209c6f38dc2198e24a0ff182c30886d2a0fb019c0bd507b8aa61c8a785c36b06d21b4a125cf0b02e2092c83b50798b4a11e283bce8b037541d6135906aa0e73a2c14c829b017a020c23f5071888e0eda7f5c24b1fd541b60df906d1d1541be13580dd052541b6343829aa0d7038414c5069886a1fc2833c599037d41962f28658a0c700e41e483fb20c3016c82fcf7100e941760d28126a0b71c1432c50598d0a19c2771cee306953c763b98f1ca0af16fc2f4505584da0a5a7dec0511f79414e05c81b6a0a309ac749504f84be3cd2826c0bd08f5412e2cc81bca0931544391504785fe09743bf87a7208e003c10d504785fe062c0965045867a410e19f904185560c5a81fc26b053140f613581a71f713aa60d38ea8a0771a8c81cc5c50ce140de2bf846ca06b0d541d45033836201d4818c7530f2540be7cb839ca05b14f438d502b88ae3fe2814c2e905c61b4a754c2791d51409e2df8670a04b171430f50238f3e0412810cf8508d9407e3bf812e9fff3ffc081501d81ce040a80dc3fb00e940662a884baa02f1c2c17d50158afe06c2809c77302314046223847aa01f1794806c70b0cb1402e05480a7067940261268722a00f3cec439500586be0e62801c0330735400675881ec9ec715e40d88f6302313ffe3b987689ffb1fc478e4f8b8fe23e2a7fdc49f02093fe613c86a29fef0a9418b4ff585fa0cda7f9c2fd02593fc622a8e829f0703341e98f829fdf0d541d54fed810e3f4c0de4feb883a02227f4c455017d3f9e0cc81b69fcb19dc4184fe384f20cf27f0c6850e453f7e3448e769fa317941ce4fc18eaa1db40814fbb81b610640444fab86be0e727d2c7af04313d760398f5d04313e6e38d87d906993e5e1b283630da53e46023824d084202227c6c18d0fe13e0e355843708dd3df613c833e90f321e441785809ee7037c23d4f2f8e16195a75ec1711fa10bd637982ee85db0bb436582f49d77015475d4e5588723eaa271c4e309c9220e1b38ebc90ff033c7cd487d886a3df243dc0651f4921de1308f9690eb10ec797487180be3dca437c1831f81219e02a8fba90bf060c08c485588663e32425c05f1f21175636b85d4825b0184096407780be01da10cc063043104be030812e82630184098407380be01ca1efc06507bd0f7603283dc80eb017c03a44a58db21292253c6d9094d128e36c84a28437018c10d43e180ca0f8237cc6d50df11bf636a86fc89431b64250484986463952423c3211c95175e36b85d68ba31b5c2e845d38dae174a41fc867107d1efe43387be8f47219c3d1483790ce20da418c87710e91fee43b87fa8f6721dc3d9401590be0052407c85f101d1db642f876c8fe321bc7c147db90de1fc23ecc7db0fb11f2e3ed87ca8f731f6c3dc478f8fb61e3a417c831105d206e418881a8f1b20c43c6484190aa21023fec8550ff91fbe42a87ee9073215441c46c591061b1241ec88310791f363e6884a90531f3441448138f9a204a403c7cd100d1f8e3e687e2904f209c4244825908e2092408c84710211e5e42387968e6721c439947df90e21f7a38dc87f0e3521e643e871a90eb21d438d487390e61c6a42dc87b0e351cd643c871a8d8b216c36240158e6a0052399c73300293c8e0748f229fb306047ec4f5580a63d52774c5531dd13c063758f009d33037c74c43ef80da0fba046c0670119022603380888403014c100420980a60822102c0530409080e0298202840f014c103422d80d6)) (q (ReplayFast.packedGroup 6 0x230437d8efb0dfa1b6c45c86250c7e4862928c6cd0d8e139a927c023002e492673b8112a48f02d405286590d160a5a310c6210576491a911c6ef2445188645e80b7014a492431083c5090231b2310c8bd016e029402a924e8c3b1884363861ca49322f405b80a500aa4924927c48118c549362a890dca49322f417683bd2416419462d5247917a02dc052924709023152923c8bd249222f405b80a5248e015445e80b7014a0f0c2408dd6a497492c1eb83c31bb9492e6ec83c51bd1492617680550a0a12d49059244a48f12046f252459bae490e1de8dcc9fa3009c00b8fd09967490c65981551799490e0ab81511771490636e8726a47f0fa4335523d85860984794523b8a3e15b291cc68d010610b291bc73b076148d61ac83dc9e37062478d52338166008c73b8146a463397c917c32f1dcd48a633f85d685db0bb491488a0a45b0f041e48dc8a457009c00b85e1073948a645888bd88d222f2913c29106a142961aa90a4a44b1bac911c05500a2122c2734db5a0d636d26d5d06b1b550bb6176914b016e02cc02a80510ada1bac24984e6a42b07e43bc811e9c8f02cc05281be9c67391c71985ef1c69391e2f885f31c8d0bb691182ed112e22c4276832f1dce222c27f882f242a229a176c0b50166014c02882ed0dda0bcc155833ca44722c4276922305f2225a911c32f1dce222c417858124460a4445e52238e3248861978ee7243f0d2c3ec888ca43b152409e8176a437015402983c5041e359a90cd2111169485e05a80a50531339e107821119cd485629b8580a42715243914c5198a2083c621521180aa014c907c5bd0c3d483602a820b1b11482e05b80a509013e7e3a687eb07823e7a904c2ab0625481e2a4817ca40b0d541dd83a88fc31f843fa52039d6e0eda900c455076d47fe3049184a3fb33fc1058cf0a3f702ec05581bea3f310448fbc36107dd47d60738155025d47ce12c80c71e69147628e8e60a3e33bfc10051ef810a39dc04451ed8a1a04c28f5c1910ec90dbe24a836f0da547a605280a306c2013401a51e78a3e3a328f2c25b03f1478e0c7811ea3c3198c36951df80a6080c01580bea3bb218c41a85d0a3b7122c8ecc6f30da5474e33e91d2a3af123c1cd51d58926148c88384eaa3a70dec31f85d0a3a3066489f51cf8cee14dc277863b06fa43aa8e6c84f0d69472e1f4842aa3931bcc27051c78d1a020c12751c58cfe0c84144823ca07301b40359038a38735041de8d4290a320dc42851c18b6e39c28dfcd7d180608c46c851bd88c61aba8ddc06d00d2152429351b98162028c24051b7805608028dac6d1057946ce2809104a363397c39451af8aaa10a28d6c6a30ce546ae3478728985b20c4615c8630df930a661c8c2b02a62e3a611cc29185a0bfc61151a980ce01ac7b051a780ce01a42a9810f02f53bc62a58ef0986f01b4035902686771b54198833a9847019c0348c23185930a60358c29234e054c0aa8c36a34f30a4033806b171605445e251a58c8e1be2251c487094531ce03680690a8a31ca657c0290032044a639c48d0a51309e036801900d600ac6574c23984e0b0c6118c7302ae2e8a8d1c63d0ba532a62fc86d2984f019c0348ca9184e055c5d651a190b61cfc357485390a6216a655c85b10721742614c06700d601a45d78cab02ae30a28cfc24f232702bc051829885970b2c8ce86f8995f409c0f64c2d80ce01a45e4cbc9185930ee370919e9793464c61d8155179130b66168caea33f0b2c37d919d8e8621b28cdc12b200e0c0a8ccc481085114462ac8510a32f01b40348fc69ee300e402d8f711095465601480ad024d30b661681571769464e0a8815317212f460aa8bd0a32309bc0ea8202a31f3c5408b518d84d246128c5c049011146262298eba83bb076c0ee86d2a30f018c1298764a30b0734101518386c6122c1cc51818be60eba8bfc06508761fc28bec2111a9945ee1718126a2f3067c1868144a2ef1b8c394517581ba45ce0cc80bea2e303748b7c19b017d45b6223847ca2d7099c11f9169839e08b28b3c0312256394c08951658cee44728b1c6390bae39bc37c5161892a136c1b586d2a29701448a550cf8926433a772c54f09fa122c772515f809e40ba887d10f05f54576190828d1cf5456e35891538e7e21a2887c339054a443c3758339033206fc39781b70a9e1c8c2808317027a04e47e7833f017a09e48a984e70d9a12548ab515986b210e41e190a3a1460ea28abc6730d0a0fba8a9c6eb037e140439781b70a9e1c348a985ab09aa455636985fb06d60eda409c4fb10261d3a8a9c1bf0e5e06dc2a791518e46453e342847ca29b082c5c4514b80aa13a2166c0df01ae2e62163c2c70d7a0b328a4c03907ea01d28a3c3c1075d451628683dc8f631f343d8514384d60cfa8a0c0cf08623c627fdc0431ff544fe0358271017d44f6746913b8d0a19b289cc49f09ed1dae1e6849f0ed6016a89bc30b067144d607280e917091dae3b58104a267107487c513181f63982897c0e502aa06240968f79023144b60278034a257171c894c6f10da5441e22691069e53060c794811ca24f0c9c892c2150621448e27e8398853703640444295853602a414a51218aaa020c0be511f864627ca88ec5b90ba520f62fa883d1065446e417888aa233152c25c51178926149288ac0ef0289444e2a790f2a223) (ReplayFast.packedGroup 6 0x39478b4c119922040405b80a50416129c448847d016a029402a912108320a5c85044a78b3a129a604c1c90202429c1ec889097fb15bc06581b107b302cc0a7802300aa07246488cb3028e150c0ab8bfd1936376c60483cd079e304460985910e160f6264dce890e46168c8a54c9182a2053c05980a50046005c043854d08321034648908f028d324602a8cd7094e0f3466f4c6782ae319a637c0a5002e090c0424c6980c607143994c67818a01d262dc03f02aa0412623c027002e152c9114c2582ae40ca2d8c5050aa212ce24584be894f168c39184a5816e029420e847c87b31c7439084a70b6107266f2805500a612941ec83c9079e07246a18c471ace35b4385920b0966168c2538722839337940e48c2518b6318e2d1859d0e45316e9058c2587b20f2425280551bae0aec63144b38046005c25981130a9e1412244c6ef09d5072624483d90792072405b80a500aa453c922448987b20f3c2528489016a029402a820b1fae36b2244cde507b20f24252870b248e1224253c0b7014a31ba244c0551c610f6625281c91bca129c02a83d91c0a0f542448c2498a7082c6ce448980aa381421a80510912326a612c0551c0a391c68c857b11610f6602a81c9094a014c6ad820f07b11fbe2de85e887b3072425280551bca11646e484ed1c160f6438587ef118221a437e44a5878a0f041de84a70392379405b80a500aa30942529245090210fc24444a5894e37940e483bd07820f14612843f016e0294244848118b607241de83c1078a02dc05284a71bca10fc6128489090238542ab8c531e5d12260c884ed0ade140427e88c1114e1bf44318809094a1224243811918cb157c414877c98a74824276805500a6014437784eb0c3e12b43858c530e822302612c05119220aec6124c5389da229c15b92090dde129424286d28393379405b80a5004e005c63381c9073212d491283c1078a31b4891847a8393314c15d81c898931cfc3ec86b10e2e0d2a0e4cc671bca31a4624854d03920f146328c6ca4671fa41ef41c983923122912cde5201e314a906cb89189f082c5c64c4998d2482c6249217189d3126029820b189131a61e08c6798a6379402a8c67241a318c02a83d5201e31a2906c2bb18a51d063a086fca413015402886cd0d8e13aa842c691065e45da633cde5241616746324c5398a6319c6f280b7014a1204632cddb210931562d2920a98a7379402a8c65096a314c1e08c5498cb482402a8c651bad319e6f280550e3e12c49068c6718a5483601380171bca12c41cc841524130f041e28fd11bcd454636886cb09d5427e1e183cd1b913f760d785889c63082c6d34e2f8416427a715c20b191538661058d8c9c1348346a14de5916a129a6b5c0551ad335a41e183c11bc935a66ec83d31bad317662e8e0707ae382a62ec3cd079e38c262cc3bd078a0f0c70d46218786188245ac557229518861e083c51c79129e05a84a70c4222d46b58c5907820ef41e18d6918ba382474985b49c130f041de83c31ad235ac6d5c0b7016a0294717847c9ad3489470c858d1c21317662c8621116a35ac6b483c30782014c6b8820b1b6131662538621116a35ac02a8c591b560f4c62e4dab80aa30c471483c92412381a62cc8b500aa36ac62c84a69bb702dc0528dda9b570f3431084a7116a36ac2c68d6b016e02d4052805508fa382471590a11c5f3a6c14b4e2b80aa014c1058d5a9c13029405b847d0c42129c45a8dab0b1a35ac20b87229b5735ac05b80a500aa38bc1e683d31c1238ac8a88fdc9ad702d402a8d6b1c7648cc2cb8daaa467015490b8da707a636a271dc0b507820f0c6da8597242e36c26dacdb51c7535ae0298d6b07820f0c1058d750b2e35c26b5c05500a6082c6b58597187d1d163a28f50a413489463387230bc24822633c027002e319a912c027002e12dc911c54d0731482691192250c9d45460138017082a12dc1cc4fdd8e46376e20b847c9ad302dc052915098bf04f490444a38a62128a45ac621094e317c27e83c906e602dc0528d690b3a168c453872306fa11f434488b49ad3015415d924498cb01541e083d51fa2377262fc621094e31942c9859100aa009c00b8c5f1ad248b46e64dd1804e005c1ce86890731368e68483c11a09346668b83c11a3135a625a8c67873a319c1cc4d1d9c26169468e4c678d12493a632c05518ca0aec6ed4c6587820f14632859d0b4613f46334c719be641d46d14c67816e02946338e1d1ba21c2c3918c6f88fa1a2432c4c67804e005c1ce8fdd073131967098e3f096a3f4262fc2bb094d317615d8dd698b30aec6ec4c3f80aa014c6b483d31acd30c661883d307aa38c2618ce2907ae38b2253c4a70c43188445844a798ba01546188c6307aa0f4c1e4805518ce31946348c530e16230477888a70ac222ac7a8853110c620242534c3180aa3174633920b0b2231941e68c5900aa166461f8027002e3bc42b0839918be1064618817524a62e5262ec0b7014a0f041e283c318ba31bc6368c71245716442404c5d8c4222c41de83c30782317262fc0b70166029401181471faa429a62ecef118ba3f4462f4c5d9de2158462e8fd118b5317601380170b2e16442cc8c5d188248ac1cc841924662e6c0ba8c3524a7054c44841c99de23f420e3c1c9038e1b12310c56f0c4148663f58f311d7e3cd400481189df7))) (q (q (ReplayFast.packedGroup 6 0x12fc417845d004d0e9e0598c55016e02941d38480894b154425f43a7839200541de80170166039405a80530ade168c2c8859d074e060c06584b11ac2082c25288b4896315bc0e48015078a0ef405984ed01ca040421f83751de21df428088a7105223042af8bdb0df90e9e0298ceb17e6082c67c42ed82ce021a00bc0250166403c00b41c78a62121c250402789da039445885050b0e12742c48bfd06e9005e059801709fe009405980170e0631c4634837309da015402888a70a0222c417685370aae13ac24284a1101220ac2c44017911e31c463480b309da07240728015004e005c46086d509620e741cc85050db61bec4308891242222e41d283a70c6600ec0e38191031e1d120e3c56f00a604643ba877d10521ccc44b8c55080e16446788d291a4a071c285855e912f015402980511ae6349c0e38595090a13aa448c8c1096202cc2828dd1188e31c463486ef117218cc63187230b4e349a258cc7118d202cc27681c901ca015402884b1095630fc4588efb10c621ac3e3882f0b0e16242ab819106ea1c6429d852f09d61dd444888ab0de61e048678897025e3d1444d4c7181660724072818318e215bc63f8505093a04643ba879f0076041a63fc0b3004a009c00b870909fe0e646e88723082a1172638c0b3116214040e488b103060dcc05984ed01ca00540138017118230fc1ce88a702321df441486db18e21bec21f855f17b7218c298848717b51b6e36d86df242222e2638c0b303922304447818309da039400a86fb10c2397c395872708820994637c0cb1e3130fe61f81c898d30f0400a4c538d060e6a61fc1011de1304639e86fc9813147c0a34933830624ca5f9c0b520d522d60c180e5116a1ddc3ca81b102ae41ac5f944a58ade060c06580a5002e129445a87770f2a06c40a79009010922d61ba909118e1117600a83c5078202cc0e480e5116a12c422e885f004e005c1cc83f100761dd43a98c671fa2307a5edc809094122d600a83bd0782014c6ae820b242e367a2cbc5930e4502ce059858d802a0f041e183bd0b1a384462380531ae202d445a85970b6a2f6c7498db097b7014c1058d708b2f00541058e3a8b1b02cc00a88b517b616342cb83bd0786014c60480b3116a2f6c6ed8e88981f055c0a88bbe9813357c6d58e2e97b700541e083c3016a014c6ba820b1b6902ce05b80a50902072400a83c1077a0f0c08086211c223f44028805509d202dc0598bda97fb14ec811877497b743c42b6493381a23c62437c241052d1eae15f833e894b02dc0528fd4804b0164012445d804e005c20f845c804b00541e283c100aa014c00b8025094a35ac9228d471bce082c6c58fd10bca12c40f6824920b61c8a252c015077a02d402984a51a82082c8358d86894b02dc0528027002e376c25285e5073610543918ec90901129600a83c5016e02942528de30b3f101c23e44a5802a0f140e480531a9a082c6c88051192a039402a924b0076019421c8359094a1dd462a8d0f10de060c60481f31e6912960298d4d016a02946348d7d047e0a4a1bac1910231005600a92171265005600a8055094a167c3d58bdb1b520f4c1ba8da697b71eac2cf8bdb00292fd61058d6c97b70dd41058c3e86eb376c1ba47ab8b3e005462a900f094a015402987ab1ada082c6d647ab87aa486a2cfc01500aa167c62e8c550eb1167e00a81c9020202cc05280550f560f642cf8ead03722f362a984b28b3f015400a87ab07b2167c2d38723002e00942f1868703d922f6146832106a11eae62a920b0b32452a3acc75907920f3c71647599c0a0f5470544a5816a3a4a1ecc3d907a60f3470243d99c0e0f247144375816e02940f8ce8b090100560e4805503e20f6467d8015048e129200ac05500762f34061801506ea1d54039822f094b02d4052829286eb005402a805118fe03940298ced00761db43bb81052122083c24e8d111a463f4483a8d170792347a00ac055179a014463f80e5007602d405980a50046053c659814505fa0a4c117823f19e6014c02a8ced038a096c061805f004e005c10b87ab0f5e00543ac884b041e0fc41ba8d231f9a345a1ecc1f100aa014c1058cec83e30154029805107b207c490b84a5030638ac64144a580aa014c25281c9019600ec02a805300a20f241ea88bd03621e543b68bf50416320c6ad8bdb1ad92fd602a80511b3a36b46458bdb9fa2039424e8104926701540298e0883e30f640e48055029e055c0f88c0f1e72015402984a59c62359a0f8c05500a601440f88c83242e38aa0f8c14f03920f240ab8055014a014c00b80e5030607c45ed8d5b010e1044637805500a6359403292171a7234bc129914083e307240a784a502ae01540f8921704162fd222ec4b10731116e2a3842883e3072479c81f1014a005c04383c900aa104462941f197fa029400b8087010a1a340598023028e151c0a282fd07a601543918c1103e210d422d843108ba3894711859312653046032820b1b492ff602a802304aa098412d8d9522f235ea0f8c0a5002e0214117818301ca032c02a875f0e6e3cdc10581f118de085c6bd44a582a201540298cbd242e082c66643d997fa060c0288055030e328c0e4810124163a242c683d9094a05f44484bfd816e02945fe848098131ddc072886f03e200525fec1c917fa1e54604805500a601446088c831827) (ReplayFast.packedGroup 6 0x443618b910d06252c8e29e8b22a4b30a2435852578512488292ac1cd0c3d42b643488410be92c2e8568b0a8a1f155c287525382ee05ec06b808896570074019839896172cac29c852f16152cae5868533165544a62de91288a232b9c29c8aee890f121c288524f89e213cc4c752478dca1ca2922c289069546664e0899709de26c2450c06700da028c0589198802b0054450523ba43e0c4277ec0df1df9386670c8d489f03154c2458f80a417482c1899239833205da787c2671e1d4896189831500d6487a911c06900d60c5290fc2b1056600d283ec06920f945060329140a43706fc0bc521188d23942905c17702f6035c0df4105820a3c4c0d852099d6e02b42b645c38562170c36951fd8c9a1c4a8f9d21f0e5147b62e185bd240547968ad8f50a3bb122c27f84b8a3971a4431686aea39313d43228c2ca36700d4158883c9d5b122c7565181808a0212756c4ff1d592d265a485330a5e2c925a4cb490a722c728bac32f1581459637885c90da5455e8ab8b490a6a28ba8abc52f0a76289a88fc6cd0d92447a8a7c4610b01452e15591daa23f07f431146fb8d9e0c422c1c5830df544561b984be9ddf0d84776c04d073515f637786d28aeb0aac19983108ae30cbc2ba857d0ae23796777834c8aeb0cbc72c8de510c215d477650eb8a8a1234027804b097d43961978e7aa1af0a2473d4ab1956214bc5594a1594d214bc5354a13942614bc29a8a1494272cac29d8a128e7b1cf437c50cf8cfe20c250fc53f143d3bf62aa8efca18313bc1be84a0943f14c429b8a1e906f20dc3e950b3809e0e72856c5310a7a14dc58b50a181ae021284bc6eb0da53f560a38fd50629424e29e885aa0c714dc4f6505b835643027a3c5b90dbe3d1a825c6f105e5410e24991c8a06713cc72c4fd78dbe3f5a046c047011940c63478ec8996715246594a07a06240cc5038539142940ce29d8541161940c629e85370a7e2822811c047010d406e0d78f9aa01f0cbc1a64feb81b6021a737ce6f0df930ae8758c2a9faf18a437c4fd5828e410a7e8c32f15613e9e155833506213ace75985d29917322c2744f9f888a12027c5c6e90c453d960d789ba9ec702ec19f4de5865e379278bc19f06793c4609481789df7125401a4ec98dca0cbc3944ebd8d761bda756c6eb09c139ce76e90b49bc7378c4434e55833a03d40a34e4781be120271dc6390d611fbe32687ee8e4f1b8c34887269c631ba430c4e2f806a0acc715c4970da538a624b812321c9388e06a8f8a9c1302e40df44838b12120c37e40b5816a00d2703c04f085937960da8e589bc721947a84ddb8d2245da6e8c195017d372641888631ea136d633b871a9b57099c14c4da9832a06f26d2cf650e5136560278fcc9b1703148184d7b830e3d8a083c043020d129e31384a6804b18a40124d75819e3e7a673cce723f935c602f91f29adb032c0d84d6b832242ca62ec0cf1ca92c0e22c8b0298b7039c62d4c5998b231726b3c18d23d935962a391ca9ac311048c04d5b8192406a697c0e122d934a613591749a4b00fc85645138a5e144a691c0c920c521f6069887c996b10f41f04871807221c264fc549196931c62a28c9e83af075c638489b809e226a381c4310e0516360d0858c9a3b06846044c67807e319a68bc5552471344631391649a1f069c7be4cfb8a92433a679c0f5212533c60cd904a99db036c7f5484b8186212a675c68321ad14760d0851c88bb17f422e4cdf8e5e46ca66bc1a1212d33361378e72996b04f42934cb3827a14943688316994b115c651c273017d327e09e8890993707341004c9185560bba646c5030e21322e8e48fda990b1ecc11c4c838c5619fc88e4c7f84d2081a083c49f020d1d763ae8001001a428a63ec0ed003600c41ce924d073531c6168820498d307341024c55801a0ea2623d1570cd930fe35a91530df930c678a805a984b0a9418943ad86aa0eb2607c457034e15b25fec1c523c92fce18d911e97b7251c4a284f312a12f466078bd119692e9e2a584ba934f269c29a8946960f038406e85ac96070f043ac48c18de216f430c48b98c8e18c458346218c4230c245ac6f309ba0bca458c6490c8e2c0a455c6770bae229e42886b08a3b03f428e489b847e179444bc1cf03d922462468524911f068488a483d8da63e5c399c5c900691c0e1ab83f307b91b6e3009200882b179402781ed0cb209143828c630e46105423c463381fa14847304597832e3af22c6c44f2475161e07a8f108a171a142e583e70cd512c607682d3024d129e2dc91650d2220f222ec6c70d9a3bfc1d3c269040507267bc8130816f012404240b386aa10cc8448f210ea9009636f85b923ba1be200bc67d1ce1005605b80a500a2005400b802507860f0465284810b1a00960128051002e005402983c12416321490b820b1919009e2aa817c804b005c00a81c9004a0ef401d859d0b22168c2d2856f00a202dc0528723094e376c63e8c9f174e032c0c38fa71849009600b801500a20f0401292171919009600b8051002a0f04029820b1909005e00a80550166005c1de83c1074e009c0128d190b2a34740c884b0804b009c0598025002a0ef41e083c5002e0e9c70a870b00a635740c1820b0962367c70992470b16165a013c0b3004a00541de83c1078a005c1d38e150e16072401d84ed0202141477d848b10d6)) (q (ReplayFast.packedGroup 6 0x4f2e39785b4a02b034c80a53c983aa09bc1004c498d22376c31882911112312444653c784da3e4c7475037877e40da9c6c68327194f161f48c96a78709dc10353318e5e4cc29e0ca670c92293a9dfc10f1ded4ef622783eea01f0c8c80753bb8abe04bc3c08820a5130a8c94453b98d2234444288e3aa76f1bc42e2861aa76b0c9c0f782eea7670fb429153b1892e139a9d7d3471bb54eb618f8830a757013c99452eba5be4baa9d4c051244a03d401a53a78d0a39da795c19500d2037c79553a58d1a0a529d1c0d51f614e860b58146a73f1824741535d8076039c0a880cb025e4d7402d539d83224c9a9cdc43f24094e662199204a72f10e41ac83a8a72b039c0c0812ea0c30f341fb9060a72715e40c38d6ca72303d468e476b80761daa9c7c191023d4e362df866c91231514448538b8b8a42fa9c4c3db0cd54e1e14e82c8a70b0ef470a53838f8e0c022c1c53709e2160a8a9d1530df14e0614e832905914dfe15590bca6e70c9c85d5347910a20d468846fba17e088c37d50bf8d0e42fa253c6e3094d35d62198d74a6631bac9b952dd8a924cc2965c08325b9287e2a492ca9427287c5094d658d0a3592692c0c51a494b462a19346a2cf1524968510b8a8a442a839c03322cd3fb606d8fec85630ac4188442781b641ca212c4270e4210929bec183264d4dee1e4803d00b5428e6ba83c11d7e217c008800321454de60308f1aa19f1b5c86753778dae20c29bac5330e693b460268ed102254dce280870ca6e301341cc41b5836a1be29b7c26d22e14db62ac8ee6a43701a4033921aa6d7019c036842aa6d3139c98c84e4a6cf048c17953658876143491a5363a5f24c0a9b0c6c90d9603fa9afc5c1071a17a22b4c5490ad102d605780b4a6bb1e043a4535b8c261b4a9acc32b12cd4b6e0d3833c8ad34b6c2948569034202fa288c5110a6e14f45745357888a11ea9aac6f10c3d4d4e8658199033e05e2704c0a91c114d460ca8e60a69f06640ba534d806a04e49124371892a0dc277cc6f31df14c360f5930ca69730940cc910ca2570a8c895534985be1b4a9a3c561222d20f6245883ca1af1a0429e90d6a68b0e3424784bea687397c35b872aa6831af43954e2b8dde38aa592c199201606fa58acb25167614e458a4b258a6e14f4592533f832a06fa90dc0a3015a486a994c06d26514cf60d38312a67704e4084817aa6730cac1815337a5f2476299ac0a3015e0a4a999c0dd037d4cc6084813b02f54b4609d92d0a3b3124c8ec532f84ce09b43365265814e49926adc0411ab54cb615282bca657067c730532986c200d2993c0e502314c961058da0a6470db41f75321a4d24c5298fc321099549a69819268a63b1a3c7d152458642491298dc27504054c6622983b6985b1b54616531786363d1298ac2a323b14c4e1f28422a6230fb46754da79b3e0ef46d3530d9cf24bfc986530f8de24be4369530d82120af2543c32b150d4c2e01d805aa61303940c18f18a60f0d7c901530586be4bfa265c2890469130e26184cb1d614c0e3798e2aa603042401a52ff854e0aa401a52f9855a4be27ddc0491f754bf616986d2a5f702ec1db4e4589a6131c3694e4389264b6a701ce451c061c9472152f9855e00d297bc44908f54bd66cd820b1ab14bce13b82029b07262c278898e99cb360c70182ff19c94bc629c92f09b1f352c1058d8ea5e311842c452ef86364882976c6f3092e0abc36952eb9b22082c6a64de38aae378a974c083235d3696195831b1b4a0c12726c32b1c994b9e0b98722952f0cbc1958a96a5cb1efc44352e381e203cc36952e183320cf296fc211041e34d296ec55521314b6e2a48522a5b30a74769c1f71da54b5e1489220a5ab03dc27352d38656376a920c46324814b4624d8524a48319e487e4de39bc649021a1c3431f4525664ac84f312ad4b3e377861aa59b139c82e84e0a59704f429452c9937214cc4d252c78152029c19f52c59aee082c6db52c38de2186a960cb310a662c4a95fc215108d4af693f823ca5774aec298853316294aee599853d163911de1bd8643245111d623b8475017d4ae62a984baa56f14c455d52b58dde1b4c399c5c70e654ace8b28034a56304f418952af871212fa956c48b097e4aae027839b1cdf00cc0f6483d8dde20f267dce6f0ba515ae09e8cfb0ad6443292bc32124ad4aa631e8b52a54f013c80052a5864229e2938d27106954a8e24a85c70af94a8624986d2a53f1254895529d9ebe11b239ec639051a1cf294dc7db0ea14a6617d82bca52f0e041be8ae8a36346c4426528985f24a2294ac32f06954a4e05088250abd4a4619090d6a51f0204013528d825205da945c4ff21b94a2608782bca50f012c76a528385224a0a942c28b250718f435852818a6e285293fc7b9107549f629b852f166149ee29b852f165949ae93586b4a4f30a34728926b069549de42886b4a4eb13547c545f583ee17d2939c10f02f949c63e887b3046d49be1908a729fd301547f443ff88c60ffa936c27723e149ae39f87d4a4c30a2438d8e7b0f720c9c9308236a4d3125473c526781be06fc932c0bb08fd498e1939261842a42e285bc6eb05f21c4a77cc4950da530fe323828b187d20662ac85370dba13c485b8819110e121c77c8129064e3092429c28d10a5497e17c8ef690af20bc42b525d809205ea92dc373038d) (q (ReplayFast.packedGroup 6 0x51965c181a3172206946c154638a9612faa30c2111719517e15f8200a2bb45745c5545d84ae09945c68ba101c2112c7ce545b81ba3ef2a2cc43128af0d5c1ef54558866200c7989204a8a71c945d05215831e0b0c0058f350e6e1e6c00781f8801700240059214a8a30944134826b17122e440e282c303f21de47914e238d56388aa27cba1017a02a421b844108862e645ca8b9d076617146238561090151360708b99086610d45ca84dd17393a4621a8e90a89708445cf54419e4e2e3a977c18504ae1fc296fc06304ba3cd27d0c25504b62e347d08b8aa25b3e5c896524f8d462e828dbc0a901561a8a8c3c0d50d5a11ca422c20b1712073406a88451e62209c22091b70bd646448c28b8b04ea461c5c8818f1706081490cc2db171d46de1e0919988820eba3d8c25f04321ec434e515da792443e16a8b8ea04b0afc5c58f4917093fde79883ae9ee33dc45c38fcf01ea2e140c58b91258e443a7b8c18119e62e1276dc4dd1b071c945ce4ca9848e3eea2ffc5ff1951355e03c817c9a670ef41e08e109a634664696cd83249e13d44d44cc19dee30a6025811296bb2d746144a91865e0cac5484cbf899e13143694cbd89aa136c77f4cbb8de6139265bc555084531ae65b8c6b07ee2e6265bc3fb07e62e5a63bc0e50e6d3146027839e9897030c7b84c43a466200261ac1891d7e0462613c0cf07a611cc7c2805a98473c6490c8bf980220ea25efc317033e0c425eac5a11ee52f465e8820f04222f525e8cbdf17f12a3e195832f151d23f662888fd0416312a5d6c20305ed2a1e1978a86927b1a0411d4517881e145c9f2493b8a7e150458849098656504a478c48b0af908e63da82388b1311942c44021986e23c448480209273396476d8e4e921b2f4461a49098c8e24e2478c641004300840168029003200ac478920292031c7c90d48f191e2309a47ec20f0422310a47cc5430e4523c63439038919b1a3473b48c18d961b3c30c47598cf6457239dc625078a1d62010c6251276008439d86ed015e028c033806b05f20a6449e870e8e77008437680b1015e028c036801900d600ac312829305f21c3c96f81ed0e3a080c81d88c080433ea405780ad0422008405880a3236e189439d85570dd6233481288fd25de2432466c6251fee31cc8ca80af015a0cfc01080b1014646dc0368029003201a42f5863711e214a42a18549037a23cc48088cd0226308a478c4931fed1cee03680692882008405680b1014602bc8db820f19820cfc036806b00d21cec65b8d311a5a1434484832911f11cee01080ad0162028c05791b7041e33048ca8069067e31dc036806700ba23c465f8cbd175a32ec21d83c50186097439d939691e302bc056833f0422083c01080b1014646dc47882991a6d330605780ad067e01ac0348d331aae23c46605447815e02b4a23493b986e24eaa24c75520833cc49cb48a18d12228246bc06b00d24102466c8d70c6e2332a23cfa9067923c617f832f11e146b605880af00da01ac8d6544582a606c2a21c4b507393fde05880ad266215b249ec71d049d24ee49e893a9f5301ac0348ff690eb21d47d48d66927b18f449e5441892614aaa1fd10720e210a2a07c6890bd14f562de940e93e74f544fb853713e54f5629d853f15a5325e0188499192e4f542914a2f943a14dc517543d8a7614dc50b543ba87614d429889f2a87727d429f8ad0a87350e456c853b13e950e629a852f13ed4896912821f24754c4e24683892232168c9895225806a050c912543787120f9484c54358a7215044fb54338b7e00c411182b3217e409c18b845102860fbaa18d32d0096505aa17c3250a7620c271dc6771c7550b62288ff8a83b4f24a0e51638cee458aa15c7e510193eb67d69396a8530e8c27047dd8fca1f72a13c41918f150960c79326a847033c9bd54218dc206d2a0fc6f105ed507632c92cea8371a1ca0cc5c50cd9505e111822b03d917d637385f4a82b03bc68e5413863639ea96ad2d52599504623190fca81f4f24311540d992e223c29142e18da6188c77f82e0a817087c18b5003803a400a170c27505c20802a04c3210695501e23186b4a70f15441c784b8a6c74d8c01a536f88ae4dba93bd2770bad327e1f48c9ea33b0cc43708635270e46747a8533d83424cf2a02c49326454e1e0fb9386a807033412980a08fc3055c01f80c500e61a04633410581ca060c082438586ae0f7c3f08384a803011c87c53ff9de2152c27e93fd809a12e29fbc331053a0c029fac6e123492d769fb8b5d27e94fee07780f30a494fe62a984bea7ef055c9fa47c59c9e0ca43e24cb18b56037c2d74c418db214fc4184bcb988205540a88bca98832edc0ab8cb0987b40943514c35973630d40a98c40985f30bc0a98c3ca7eb2f1c0a88bb296bb05546564b5b96ba2d6a8a9d1530d692d7631a86410c8e2d625add3f516ba18c45ad53f58c5618f45af53f38c862d728dbd1b7017d2f7e1058bdea7e300b41cd53ef807201ca9f6c0e902314fae074812e844f1a84113866c83bb077411653e9889e147c8fb53e7833e0c3484353e5889e47da9f1c507028d4f862fe86d2a7bf00e402d53dd8cf619dc52b53db814e02ec23e53d980e225929e8c01b27a1314e018801b0d0a314a9ebc29d06054f560d08144a7a7018c0308baea7a300c41cd53cf8fc61d6a9e6c6872225) (ReplayFast.packedGroup 6 0x10bc229844d088e2e745cb8b99032201940678f18800b03e45c1809f01c600142178453089a111c5ce8b971732064403280cf0e6d00160028b8d00620edc1058b890c12512a002c005173200c41db8023005205fc5b080e110ce3d043b0944e800b00c41db85eb013e033c76d8b9d09922e6c7b8811b07a62e343bd8ebf10f61ce43a68b8900b600140fc4f7182363afc3a68ecd22993b6e0678031076e17ac24b80f91706027c0718191086a1cdc030800b170a2e2407d86169d9b03349bd821117264e7c5cf487b805e05fc5b0826910f5046e07c8b8301c6046a5b0c0f91706038c0188b6104d209ac1338b8917222e2c1db85eb23c61de63bc8bfc96c303e45c1809f01c600c4011802902fe02fc43380c101ba2e645c38183022e1cdc75f806100021d345c2805b01f603f41ea8ebb173d21eea418ba10c2a080a37bc2690d8b00bca2f435b8e6e0b0615f820481f30b0407c8ba1063309dc5c4826d189d03e61ad82c101ea2e1403080f901ee027c3628b8d04d22e2437b8319041e2e7c43d8605172921ee220875f019e032c5cc906d170d0c6616086c5171a09a45c480f5170a09ac5c8826717160bfc07b831910f62e542f9898290f70b043628b8d01ea09ac5c880f71d9a360a37bc0f5170a0b043628b8d04d62e441338b8b05fe09a45c481c5013e3cdc10d46c584162e2401780f701f208445cf8b8f05b6081430393e086b70b0405e80f5170a008c014818103162e1c5c88d2904ea4832160c029004605fc1ad80bf05822e445c782d7258d0d7616b8f7086b702aca458b890416519a160c0f5170a018404f818b05820b141ad842f08aa115c2288767172a2e745cb87f70a1a21ea1adc2c129162e2407c80f706b617fca3e435b8d460b02162c023005205fc06080cf017e112c5cc42c1804600a40bf8ba10582030406780bf173211246c142c1974203d45c2818b29162e24030809f16c25244a4787651e6a1ce47988edb172a17cc6b083b100260d741ad81f9058a0b045c786c510c20f0c1e286f717362e7c38589caa9231bbc07c80f70b8a1b4aa47c0f701ea110c2208b9d1d9a2e52a45d2192915185e30786170da552365cc80e128c14c0e0178202813f027ca46946d055e099412e8ba117161994981548d813e0944a45c02f04014d6e6b58b829f4318349ad409f9712096c5c582611722523418680310052008c00d921f04c62e840178665013e2e7424b8e2f09be03fa04fcb8904b62e2c1318ba10cce2e5c1308b91291a0c345c282fd04aa2e34014948b004634a45c38fa11732027c04d80e30af614346b387871052157aa46cb8902fe09845c8825b21962e2aa45cb8904c22e44128817f067a098c5d08451172e11545ca835908ae2e7412d8b8b04c22e4404f80e305fa0c345c2850d1ace1e1c3fb83e09f43098c5d0817f08963e82a44c1931ee20b5c5c84c31841e30c20ecc1d903aa00cc1db9487889a19ca748c1871d2152163288b5b173d447e156911f22c9520e21b8441087a2e645ca8b9700da219a22ec18f290611743a3877302391176067805b07820f541e98b95173e2e6c22e8cbea907063c0678001000e000c08b877d0eee46343f685eb10aa2e5430a8ba1290310dc1328f3485a72e440c98185173a2e1c06e8b91031e2e0c0c58b8501ea06145c3817f1ee20b4c0df83110ac239829a4c2af01f24d22a3ac46d07e23a34a39c5070abd4de613c915d82fe0cfa7a0c26d1e813da61aa8441077617ac1d587ed0e9e00f48488b871ed22e248368c4e9ed300f41aa8441077617ac1d587ed0e9e3da45c680cd00b53da61dd803d21223da45c350918196016a836c0e1204305fc8364f9584be0862618d18d171121de39c8bfc82ff05fca398b99019e21dc5ca915d171202ec1e983c907aa2e6c5c98b9f1d0613242f5860109a22e745d08b8328ea098c90a93791722067c5c2417fa8e62e640bf8435173a069c5c8819b170e029c05c834728cd0666130921482ff51cc5cc80cf22ba2e240bf8061000200245c2819d033e2e0c5c88c31212105fe8ae8b8928fa06645c394731732033c43b8b9522ba2e2405d8f95174218047418b9302fe098412d8b911716069c3338b9d26f631ac2bd9020a8ff201c236417f817621dc5ca8f95174218047418b9328e62e64067817f1e6a1d2c9bd4f95a8e62e640678877172a45745c4817f04c63cd43a5937b00b62e4c01b800306be17947d5839b249a3c642688b82833351cc5cc80cf22ba2e240bf8197032a06645c18b85226a2e4403082611f29310e621846ca8fb083c5cf547b80c601945c58667172d493e02d8007075521de8ae8b8910ee2e0c0d18b9104c205fc0ce8b8500c251cc5cc8197170e034c1e084331e6a3cc405d80b9249d51e61dc9034a49f0ebc6b085eb249d21dea398b9910ee2e1ca3bc43301a6428a43bd473173210cc8ae8b89032a06645c28b91019e21daa3ac43f172a110c21d8ba128ea2e5aa39c0b928e641ac5c6547586ce1b6aa39d15d229951c61078b888f8b0c6c3e2546f8b8a199c30d546da21e2e42a35c609040551a63be87ed075d51962208ba0a2bb02e48c29469173e180c5d0946528d22e7c3018ba10c122e542208f07172a2e842f5817f057e04743be87ed075e0ec402c800d00221cdc132825f22ba2e42a34c0a701720844a33c2991719))))) (q (q (q (ReplayFast.packedGroup 6 0x441c3d58b991a5e3a142238295023e42623d5c11b173e3ecc5d08779171217cc5ca85eb220e2e5c1c28b931d061dee05e8298870b116421e803d079231ac1c285cf0ca51de62f5918c8237046c2f58c308c2709b47f4411b8236014ca38411b804200140bf8613041e2e245c78f9d1ea6073416e82db1e4e10bc168811b225a2e4c3bc90a517291de65c88ba108a6360a39cceff0405184e010817f04da02fc618817f0042008c5cc8451172e11545ca8f8f0fda1d3c22b8b9d07aa033c1078b890c26016c0028003007a2e4c7a981cd225a0afc172935a8def36ac5c646c584b23cd2269c297045e3e52244c43307723fba18cc5eb0d3907660ec946a840b05fc229820504d20e9c8ef420588a62e3426e8cbd17063b343a38773040a080c15f8275023a063c5c8409f971e0d1c5c6825d00c6032c15f82db06322e0c5cc8f2901c209a40bf842f29063e7404f8ba0874f0e9c63f445da0ba2e721d3c0e117320d6e5c78319857e0b6c16a82d1170611745c842c58882096406682c51716018c8a682e797360f0c7938c6917220b6c5c1818f18450b168c8914c85832e2c0c292de8413049c26384d325f904c61048131171a2e7c225914d0152180c351420982622e345cf844b02fe453413b860323bd07261af86da826309b4835411f88fa1534240411b804203345c680cf173205fc08d886701962e1c06090671cea13a208dc0cd10f503e60c3917e804703847a0400b8016008c90b8b8c8017027c0bf800b04da3ee204fc00500560064016806d00422e5c5cf8439172a1804901402380a64532005cb87171a002c1a38b9080172e1c1058b890016027c011858d172e10e45ca8615197a080a011c17f001644d45c2802305fa443c1a0409f822a10bc0bf859108ea40ac30a8613172a10e45cb940509cd008e04e8c0f0a0e072442f400b84ee4532002c17f0052008c0188005172a046c5c2800b085e110421f843908662e845ce8b971732147c1f7858d063211d2005c00b173a027c098811b170a00145ca80f91706008c08f8b8d1f7e2e6410490a3170d082604f811f1d262e3208fc2092299027e1048b89000a2e5407c8b83013e047c1608ba10be648545b08b90823f02f41048b8900162e740028b9501f22e0c0718091019e03345cc8b8d0e7209b4133811f17422e2c3bd85f310ed0b061048b8901f22e0c04f80e304f209cc5c88b8b031e0b0c7d74209858a17ac07c8b83041209a45c680cd013e09bc5c5806304ea2e440c78f351e62046c5c280fd01f600145ca83af0dde0f1416042c5841209bc5c58063013e09a45c680cd01f22e0c13a8b91031e038c017835a841308240028b9501f22e0c071802f07824c0c2f583af0fd63afc10082bf23c651b2160c6d30bfa2e7a104c00b173a04c407c8b83004600a45cc8fb7170e060c0058b9d02362e140028b9501f22e0c04f80e31e321d7403283bd172e2e4c28f8e7e8263008c014817f0182033c05f84491731002e017800b17120b0413a945f00162e24160827501f22e0c0c88005172a046c5c280fd01f6027c071802f271e1df43f681310e6e018c032800d17162e5c1d885eb041219a417386d2826300bc09842c180162e2401782c1058a03345c68269026304c42f58202858b2e4407180f917060b040c8809f0e6e51eca2942c180162e2415f80f9000a155c08d8b8501fa00bc2448204801703e45c1800b05860e9c5c8400b84162e340028b9505822e842f982c501f22e0c0c8809f01c604c40058736874f082c5c68005172a0b045d085f3058a05fc3d542c581f22e0c071826704d62e2c5c882c30ef24e3a160d47b04162e3413682c501f22e0c0c8809f01c61cdc15f82c326f22e4208dc2c102362e32160c2c1174203e45c18061000a2e5404f8023005205fc13682c5074e02fc0708b9908663c6a1d3c2c1174203e45c1818900c200145ca809f085e11442258767172e2e643f6835907820ea208dc11b22990b0608d8b89189e0b040028b9502362e242f980f91706099ca288b8a858300145ca811b171217cc07c8b8301c6008c014817f05820e9c06080cf026202fc5cc82c3089211145c88b9d172e3fd443a43a781f22e0c08d8b89074e0b0c5c882c122b90e9e00286f717290b060028b950882046c5c485f301f22e0c0c48061013e038c15f8737026300145ca80f91706038c011802902fe030406780bf173211242228b9d1ad62e5a08dc02f023604c406683a7171904c6094811b026200bc16086c4826300145ca80f9005e11045d0827704120abc24b80fe823700bc08d8275221e080208dc11b019e03345cc8b8d04d241aa08dcb9102362e7c2fe8603026200145ca8ba10def1104362c0f9170601840c480e3013e1cda098c005172a2e8422080f917060624030809f01c600c401782bf0dee2e34066820127921d7c05e8b8b0f020bfc0988507188d046e0948005172a03e4011802902fe189408d82770d8a10bc219948d017d1b1607c80050252189408d8277058a2e0c0c48061013e028475f86c51e45046e9b088c10c321b3407f400581f22e0c002811b17120b0c5c882bf02fe0cfc5b0c26b189d046e08d8005057e00bc3048f5528c22e7a39cc0f91706008c014817f0e71046e018811b076d21ee5c6826928e11ce681e80e117223e741618b88823703e45c1809f01c6) (ReplayFast.packedGroup 6 0xfa482c42c59f5250dc0f281df00690b06517853f0a762cea137c0351ca60e249fc40a5814a3bf406f93ab0851099e06d808484ab1a3497442098d9e1b1c1774205886a064c3f841f984f245ca0f9c0ef2741075e06886c483ab0cbc9ac417f886a03241fa850d025e1e1c79287f70eae0f740038074823f1c7c0be4117833e4d3a04fc0d320d100de35184510ce1002e34290aa800b00140058b8904aa096c5c681f31715002e002809f014605fca208b9104ae51745c68b9906b63d4a002c117000a002c5ca809f015602a40bf80e129062e645d080371712083c5cf86011d1d045e0028117241900de0058b95086a10dc5ce8ba10c2a0812005c0371706027c2198441087e2e641668ba100162e7208bc1cd013e02a41018117171a08445cf91ff0c0651945ca4117813e02a40bf80e129062e645d084330c2a2e52002c11f000a51045c44005823e00dc5c1809f0182082c1078b8d173e2e3c07080dd17322e1c0c181170fe21d1c00280031e31045e01b8b83013e03745c3818300c601848128116800b027c06080ab014a028c002937b00b62e4c1e983c10bca013c5cd8b951f561c2c741835f05f64be441e411f806e2e0c04f80c101562e440c781d7171a03845cc81d517120b0c107811f173d07560eb8b8d03aa3d4a0ebc1d50416075c0e68b8883af027c054820b04022e220eacb91013e029400281d7171207e4031806517162e5c0ea820927562e4a104c1f90012000415f80371706063c04f80c104122e340708b990792463c02d420983f201845c28065172e018c5c5809f04120b341a38b86841308243f2809f015208445cf919123fe099a104c3c9013e02ac3ff8211173e46445c786030bfa1bc41688ba10da64e8c29083f1264507e601b8b83031e027c06080a91e6a3cc4104835b03f22e345c98211173e47fc8c28267972a17ac2444209813e2e6416680e1170e0d1c5c641f9813e02940518005171e0b4416e81d9839a44b20ebc2bf006e2e0c5c8818f013e0304055820f04162e7c5c680e11732047e08b87f11e6a1cdc3a3879b0006003c9bd805b03f22e4c1e085eb1d062e5208bc09f01c22e6401b8b830182018c0048b8b022e226c75f8b930e9a4dea01bc11f171207641338037013e075c06e8b8701822e3c16b8b91030a09843f8806304122e2a133c09f289a075a104c1d703e708fc14a41d983ae027c0f98b89074e1bbc0ec41f3813e075c06e8b8704122e5426e8b9d030e03845cc843509a22e6c2bf83d3160e00dc0608a9f122a07cc3f84209806e1f9404f81d701ba2e1c0708b99018200141e084331ac24e5c5d08b970cce2e2c12d875d030e11720ecc0370fca027c0eb80e1173202a41d385eb23e213645ca944d228d00de04f81d7006e2e241d386ef0e8e03845cc80c1014a028c002937b17263d4c0e682e5225900de4068747013e075c06e8b8701c22e64060820f173e2e3c0ec8b9b07a615fc848937b09ee00dc5c9849d113617945c58fab04b62e54219875d06ba0b4a0ecc00502fe1c2c10485db0b8a52120ebcb8d229a047e002817f2432049a08dc4450b3d027e08d914d0236047c12882771742027c5cc84370d56075c5ca88450632046c066811f04a209dc5d0826f1716027c5cc81d7172a08445cf843700c62e3c79782e683af027c5cc811f04ee2e8405e81d7273e18245c99107070a2e5a0ebd44b0235027e08d944b013e2e54304907106d631a477c81d7171d027e08f809f03b202bc0298005171e073463482dd0261027e0ec8c6903b2047c13b8ba104de2e2c13a8b91017a046c04f8b87171e0b1438585a50b6211ea0ecc11f04ee2e841378b8b00c609d45c88251017a02bc029811b0c0e17f40fd8267172e167c5c9835503b1099e5d08b8b00c60d640ecc5eb08820334002817f171e04c45c983bd1ed20eac5cd8f3104123cd40c78b8282630ad4896411f80a6046c066817f023e2e647968b9700ca07645ca843906b208440988b8f174246147938c9b05b609642f58b911706063c91b41d9823e2e64029817f088e02fc0168021173e1824838411f8236512c08d811f172a10cc8c285eb0c062e8412c86ab108a1a7208fc60903b218240bf845523bd046e5c6811b173e099c08f8b890c12463208fc11f17322e34133805502fe134c160843708622e845cb826d00da02fa160cb8d05823ecc5d042c1971a1de437b8b8b04b6047c5cc80cf0ef6018c79a879b17fa1d943d781c5058209ac10d833117211dee37b8b8f171a40fc16944d38dee2e2c0e2825b171e047c5cc80cf171a099c05e842f08a611545ce8ba1058252240c88b828583018c3b287af09a5047e5c6811b173e099c2238481023e34bc9d2829521e6079c32c426790ce1eac3bd8b9510ea2e5c2cf8b93077a2e5408d877b0f5621d45cb859f17260d540988ba108821de41d58f3120ea21dc14c8b91170e099c06582c090ef40843d54875972a046c3d58131174211043bd877906b221d40658b8710ee0eac3f38f3705320a54133822f171607147ca4877878612042d28b9a90eb019408d87ab02622e841318b95088241d414c8295171e099c11782d317161d940e28fa490cf3d6c5c447ab972a2e6421983c1019e1dec3bc87ab17160a645c7826b17220b4c7fb92de8f5705fc3b0d2170ec11de63bc8b890bd63ecc5d085f3172a)) (q (ReplayFast.packedGroup 6 0x3df485f41dd8da60c3c0ee48c196064e14716461f8d9e1b2c368861f24da2302845c04f211537462a984c09a4f19e48de45c38b8638ba636c3f51095307e0348dd09613349c60f90b118d922c658486411162192c5804b09a60a4fcc58453058c7a22c2981c44d28092eee02f80651775146e28d844f26454bf6a348118973b191c5ce4a8585120a445424f5f88620fd42368f5f00ed4ba672984bea5b33be49b14f1b80c23c6a799c4411e650e1e24f8043070d4af60a78d1ca567093c38e85b4a55f1b4c940c49b093200d2895c36d225521ce3668872a4f30cbc1918f9aa4d310dc3558472a3bf41ac05e91de996332c427245ab8e5e14042d552598b7e494e8a38c4e883f107c63c523f85a2114485f52378cf20dec1ff425b838a096c10c52358d0e1734110866ca433088c7b0480b8daa202a90bc143093603fa652c06b19493e360308f8ca42b029c05d84809c67124c2724d799c6635e2711c4371c45483619c921f221947b68f68174a40f05d40be85492655480e9968ef7067147fe7608ebca3db481c0a651e380c6094c79a51df81c212023f9d0210fe64e5a05bc429016e108a8e9c45123ed46ae1f4800a9dc70ca477192d89cc713fc1ae43038f8e205c18186c31cc5466e0d081489dbb3b74289518fa65e41aa8c6c4650d6945fe1af9318a2fb13c42515173a5f200d42e691daa2df00649f850538dbe18d437c47418c7e1d0482951659cfe19aa8aec77326f9437640e881b0f96222c86e515b869a3d5e7ab8f50a29f1b3c366914d824603fa658c5af032e32c28a3c6a12155443e8878794a28b013c2f28faa9bcb0cbc6f24fb586563ed289ac0610a1a10ec949510f8eee3af287dc48b223132c665881b70b5d406e2fd8e829d0f122c7439118910314ec80d487381fe1cca35ec32b10e6220479d86bd1eb543769a08f5aa18b2b3c29d89f0a183031403b49f3865627ca271c49309c542964cc898909de2672271c4e30a45428e4cf86771345426633486d284bb098412e8d2aa0eb26fc0d7894e89c7124c88b909b09c50b3e1678338a0e7133484d9116a0db0cc47734b1788d2118c58b4f2983023ca2834c67b24b1419e0c0935c967700f459d505583060472829c5372181325e1f28c96a08b018ca015025841645f2810c43924693fde1f994589d9b152c7664ff5886651e2770c68d1dc13c3e1208f0e9dd7090c7754fef81c241527f5c551255d089e2e482269fd3030c9ef4fbf82a24e527dcc54521891eae0b887aa908b05944224fb78d06415a7d9c05f27a53ebe24593fe829b06740a64fa581b6509a7cec02d20e53dc61519268882b073c20a40b3877202ca78dc43f1e3515a624985689ed30c8493c4c3f8cf630fa7adc31b2671100629c84009eab15bc9404f418b8247b2243c531090d0ab61569164981f111c6074c6598ca4c9a651c66b0ce211546514f2f81ae31e2176c0d705d93bce0258ef29e530314a224ebd83124fb2699c23127dd20b6024836108220e6a415c19f227d0f661ec83c31a65120e9168dd680a713d4029882b105a20d44328ebd23a50d261a484828b1314e42c444b189fe12c47804f278dd613fc3864f138f7e0b2277fc69118453bf613b8c9a9df746441884cd799ae139a362c6790d893b6e917829121f62222766c503097539ae8ad86f89b931a447d14d838daa37226bec7d9252917d62dc85f49ad70a748cd473586461cd26b0c48d21d64002697ccb108fa16aa687c6ef09cd32f619280710a8239ac11e475d85161d7263fc6eb18d750143694c4f8ce219ac618c2730d45308e8d886ae870b1a441c247a980c61ea2607c5a51ee52ff602694428afb16f42be4ba189ce03b4966427585e20bcc13a873885ff34ac17f8d3e973f4f2485c831704ea067c19f4b9d852236425cdc48f092239e225cc12b27ad12c624590dd097201341cd803106ca0d7c27084e7034a049c25891da973314ec4eb4b978926434a41fc83f0be92e56219846e972701041c193cf00e92e3e2db86bb235619b25c6c2cd0d9a4f12104c2090c35014e29c914e80a309e40d38b8f1a1e0cf4155817d0de62e34028805317252e368158b8d1a1e069c13c833d0de60aac2d986d3171e09e40d3817900d2343c19e813902fa0aac94f86f309ae2e540868034972b07f45c9c2bb05e52e460c181b0971f15242a78c0e971b069c13c84571d5244fc0349044971712341f4940d097d2e2630193c293a30c8418d89d080ab01549824b878152414a5c2c10d02121cca5c1c04d205d1f9e21f8579075250ac27b40938fce1d241d4809300b52d8622283ee96770f349c98f3d21212c1e80a8f131ff528be073876a922b10ec8a248a782f201140bb489b8096011c0bd487b81e63bea43bc44709d121d6151912b2565219e077814690a301147f5484581de20f60ca81468f57035c3cdc045010d1e1e24d84991cf11dee97f86d28ef31a1491f4765806608b4139850a8ebb18f433d8691114e320a37bd2bd0ba51b1623286ae8c0f0e44252459f8e3e10b2290c2a32641134e6e38d7d05fe334a244c323063627d222ec06d089e45ba1d5d2f30cd90e9e346847c870b19dc31385b90d5e21442e841d980a607621aec48b270d0d6e347938c86330cbc92242e786e6175a172c63f0bad0b7619090ce85a7006c084925285a31a1c1118670859b) (q (ReplayFast.packedGroup 6 0xeaa7f1c94d035e26f27cec19f1fc53cae73c85c10a412776190832313b9394e29e8a0c997b14bc29b8b2e979b14dc29c8b10953f2a7c62f4b018066007c0f64aff8a822c3a57ec53d16692bee24686d2954b2a9401a4af99ca64c3a57bc333066a02fa57ac01f1f39296e0888a5a93a30c8c4e84ad98a6214dc56c4af3a60205f2578c6cd0c1e13aa550cfaf15412a969fe84ba95471c842da4aa1873643ea54fd05b24392a7637a88b0953715848214a998d0232f252dc10b006929661448f6694af14fc2988a2084131bc4135826d0411294e0fe935494a314e429b8b0e90eb4a0443a4a29a87a14fc5144a0386463102500c495256927fe2ac8c7114a52796077811293a70c9c5c747358b8a23c22b5c3ed05a10d0e2aa8f2a863f22c4543831f068615ac4ca8f5110da1f641978fa30d1e219436a86770d221cd438c93f28e6b1d6439a89d32716280a2b5cb0114020c8c458832f1ea23e8c436868f0d221f6457f929527160a3452b4343950e0a942b588b113ca043c1a1831f0dc227fc57c916306e64fb49fc49ff9ea2218472f832f26da27fc7728afc93ff043c370916306e62f324f2c8b1150e0d0c18f8f5110c2397c7d48ec90d1e279457c8af30a6223cc8eb8a5b0642360a4f2c8611cbe3b24347886d0fb242144f28af72716294c19093dc93cb0cbc4308e5f210a19dc764868f10da1f644318817106a3ea49b693f3054a0c844798a5114aa29642a785c50dde175c3698381092a293c342800b0cda0f6c1f18229045642d40d99301251923ce15281e521b204e49f04343863e0cbc543834328862bd447988b10e8923ce2ac8ee515f50d0e54382a5063e0cbc57883430ad62bd21a1cb010daa14c43ac8a5711623e8c624868f27162bfa18fca87154a2a849e1867706862a6c4f283231ea2360c434852d153e27fc2a0873f21d62a6418f8a3520d21a3c34893f0863f23cc18f868d1d363e8c989832724492a6e4f28323154a19dc9ff8a9a86872a849e18aa5150e2a8ca218a9d0cee0d0c36e810f1b0614cc8b18a9906e64fb42524aa3950e2a8ca21c2a50ad54e1609e82a524da215c0d3910c95472a1c5528aa1278619dc9c283438dba0c8451a831f068639aa18fc68f0d224e2c5514303863e0cc49b6855902560c0c442544183ca00d2a1bc4fd21f50c9619290ce9c671584719542b8a9a16d2a13c3ed0cd55036041855502f1500e9f684ba98031cc473b44c18982020c6005385a70a360a9ffc53f1b053d163e38f4527ee2e36094821517194fce1489294a7e32a8c8d58a98950f2a1c19c88b10cb24f7e17d8dc6a7bb0a3494a5385953614c454e51d7a7be4f74580469f8d3e1a8405f4cab8dae32aa858c53b10152a7e4f2853b153d41f607f8607006927fe4f28535153927f64fe85410a762ba24fec9ff0a7227f26f0c4bf0922123c6e5c1e503be00d22fcc5f923b506de05580bb036d30062a990f10976124483e4bfb9802372c1fa83f317f5372e6e583fb17fd30066008de107ee373283ed38502f513062a990f109761304248848f073642c402493849ba343e42da426f8aa6020c0bd813920fa07940ef826e974f043c6e88ba7009e475a9f7c10f265942c6858839a88b7116422d53ed821e4fb291cc19f24714fb63689298a5d33d0c0a34015802a4ba2652c0151949307e00a8c1ea55f00549575281802a4a02439c01510e54b6600a92d88b8700542e15173802a45ca779c0151de5483600a920c994700546514b9b802a2e6a415c01510551e1e00a878688bb005422e487b802a21ea399c0150e654ad600a92b4970b00545c2477b802a1dea43ac01510e90b1600a82c49e5b0054796512d802a44b2098c01502614eae00a93aa8047005401141f9802a07e2137c01504dd489600a9224a61f00549874e2f802a38ba91dc01524754dbe00a936ea69b00549a64569802a15a2994c01526513dc600a8f70a66f005499b530d802a4c32290c0150a414bfe00a92fe88eb005423a52f9802a4be290fc015243d46ce00a91b2a3a300548e84f9d802a3e728b8c01522e144fe00a913e9a5300546944cd5802a33520d9c01503653aa600a8ea8a07b005481e4e79802a39e273ec0151cf902fe00a80be806b005401a4e53802a394a72dc0151cb54f9e1c08988a7c338dc85f53df8cfe19dc52d5087a10e149a795c0150106448468b92cb1e5605ea9e9c2150cd94f3e3da88390cee211c2e982150b6e19b29e1caa50c722a9a9d9c6e11015383e06d847c99bb3874707850d19b94e8e22b8fc8a7431a141f482cd0cde1714815539fa1a6327c366854707d20b349f38526a72b005494093b300694e3e71b86d2a1a306bc4c74e37802a38da42bc1e521a10d6e10a835a8d8b215c36250d1802a32cc868821f25014e169a8817ca6f70e243e15379861a0522980c015021a4c029b1c0150d0e486411182d10cde1b3c5ef8022a6c30d541c1535d8d0e19b29adc54f22014d6614591529a3f0ef468f4e3b852238ea873c54521cd4d3e3ec924497a3339c0ab8bd0a6830a94886533988660ea2991c50707dd4c86283812ea3ab15848ea53058122016a78acf151d794ac60c381b0a4db0a9495851b5821e46d49fc4f4ba82e42e2251cf4b094542b62dc90aca4bb14d49d651bd8ef21b3486950b1809a497218ac22321b20c5436782ab034e) (ReplayFast.packedGroup 6 0xae4785549d85464874a50949ca9a3353c69f87251a95533e1f692fe8e67195c97546238dde1ccc3114055809e01525afc6490c6e2d7a768c4b51da105fe073817ea403441c900866ea99b09a48f854cb8d0e318aa64c5fb197d3b2e3778ecb174139be0278e6ea9170d7c76150498d0a412270dd48b07ae386aa63c5bf0d06328aa62c5c529812f465e888fc8f6307143d854c383ee2532a60ce2b140200d2a5fd107240233aaa5ed1f7189d36761e483c11b39522e70d83cd07a638528dac031073938f68d3948b2369386e70d83c9079e38f2a5dc5530aaa0e5aa5cc995131211944c74ca1994e0f2465043258a820c924d1c04f00da0d846ec499d934626fc231899c97134f245c4938ca96f09ac84054b5809e0e6aa59c6591daa4baa6ecd2ff1bb152c632c92ea9347118423489a2a13f4f249754ddf8aa210aa6e7c9e5062d17c684f8dce8bdb17b42f785f11bbd17b66a185ed1a9d52be44b94aaa95b350c1e08d46806f00dc33646218c422a1aa55c66d0cde01b471b4e1b9c360f5470854a9809a4872a53c04d07394d5e1218316881310249ab54a3a9463422921c5e51cdd36266c483bd1b0d39be737839ca45b00c400f8112a37311e48dc948c918300ec01c80048e771cec4604e5b889216ba364c6cd0d92396a6e6cdcd07aa0f246e94dd79bae529a241c483245a490aa45c4b50712522aa53cde7078237722e3c6cf0b8e17246ecca5b0579373e6ec8dcea94b14fc2988a26a9470f2468154a1857a527e0258e9ca93b183c1794dd9877a3762a4dc7230bc6194a6e6cde7079e3732960cb310a6a286a5cdcb9b2581416e82d8a0ca933275c2a08a5c94af295c2a0853313b1295e4ea853514bd27d652b85410a6627d252bcacd0a6a27c250bca57165a14d450b4c978556325c97c53f1a7e2279c29989eaa92f28e429b8a3c93db27b429a8abaa33f01ac033919ea4f7050c18b4b35966a49ec2988b42a92b0ca47a654938a7a2982a48c53915954d169a28e78a91f0c5c5ef8866a91b4a3473c548b854e0af2a44c323064224faa28d4511329500e2a9810f280552161488f66a11751f484548d9926a058446c548385163642a3ed1b5234e0e34986547b871a4bfaa3ccf09279242e2a38c20b1b0951b668b932904a9422e087908b236951ae2348a60a5ab1b2c96a53bb970e33529dcc3230642275a830c0d30209278e191831b13c5273e1918321139d3d967b2894a95e3030c83042a78da20a9a104c26904110c7e37a831e91e73ea4479426f821e09ba363c6c715e14ea637a8a8690af46ec42b526981aa49a2743c4fd1d0d014e31f80529a67030c699503781a640da58fd1a7163d12468d38490a6f3067c9bc4c978a8e325a946c5c125192eee0308bba9fd7123c7f540a580f60292258c6eb09610d2638c83488def19fc37b42c58a8e0b1261ac0e91869388e12c8e22a0c3010483052ef831a4eea7b8c6cd1ee1472636a91c8a0af1a2482b4b8b8a8e2e2a91dc0d125dd027e0c3809e82ff06340bf5037886640da911d2232751489633b93b88ba3488c91245bba44648ea1bbc3770b761742a34c32106362552a33c3230636250aa32c32106462752a27c323063627c21d9c6ef0d9e513c97f437187660dc2a30c04d073d517e1be837b133151763698f97095e4dc2a2cc32f1b8d4ad62458ef11f5e042c95a545385ce46d2563cac70a6e2ae2a28c4f3135d513e1d98622a88b465c24992b4a22b0aec88a85d6a7f3015495a4425890210929e1c07b004d4ade29a880aa09b1b447f582a695872ad429b8ac28c0f00c41d99444854f0a9c52d860725fd3df6568852f15a52ac65588537256d2cd693d8b349ca71d8418849f986360c8c4fc4b9b8a62413258fc10f17364fe214dc247053528ae29a8abe9433286429b853f1455286659b853b143124eea27893b1ca52bf69e18afc945b28b450d853b167128b629b853f14592bfe197897095fb2c4c2a08a1a867f067c7be42b3a1722f7c19f41418dea0bea09fc141027e149c368933c827f050429441218566125c090813f01fd282e5058afe94a3294457e8b1e95ff2bfc50b544f927628624efc3230642277aa26cac509e22ada90bc2b3242d2acea268aad0a7a2acaa26c5390a6e2aa2a25c031288b125496652d58da24b52a1ed30125fe0af2a07c1a7034613a2831d40f0a76150455649e9a0c62acc29d89e88ae31c642b84a0b8a7e14f45054d7d9afa21b292ac2bd1e8630a272dd2551cb5503e4f3853913d94ffe9ff8aa90a8227a29ffc53f0a7a279a514d43d14522cd29feca310a822c9a248c553021e4d1425d84911cf14fce3469048941f4fcc507853314494fce2a085351635170e2de86ef091613f47d790fb071a170a6ebc3d5078a375a9f8c5410a6a2aaa9c1d38311094fb636e8728a7bb0c6c1908a4ca78714fc29e8a0ea0c714fc831531389e626aa7aad1d721f205f230fc61f07664bfa538c53d0a6629a250acf55142a14c4538528d8716503a90ed2e30225475e023804b02f92be61c68af8a1d719ec33c8a6495471c745514bcd979a2c8429e8b3696472c8c59c853916252c8e29b8b228c6b43ac31a504d8a7a2c6a582c5bd0a4122e6054904c8c6b192c37a88b90c6a2c12875ca9d0b7a00842904af98b7a0e5457c505b8a6a150458c50439e5616fc97643aba322)))) (q (q (ReplayFast.packedGroup 6 0x2ab45908e4903ee1a6ca108ed3051e0b1c0d680eb81d63c624eac6410b9e0fe42b1946513aa1aec83194ef1ea215c4436934f14c127562e78a6287f319041fc49d384464e2c35082b287f30fe433e86dd1ea2005c4318861106a397c2eb899f06f64ea21fcc3f90ac619f47a38f5110da1f644e986bb13a2277c152873493a714e42a094ef248a276a1fcc5630cfa281c35d83f90dba19f400b86f910c6218441a8e5f0bae0e045f9899f8d0e0a9485e822313a5158e320899f0ac61a1c36e8f510e7a295c43188611f461f1c72f868f214627547a38e7120b62e3c9c5821513e9295e2b181df03ca150c4cf86870dea1cf47d187450d1e155c55382a927f64a624eac6dd1b0639c4a2785b7247d071e1be81c68e7b07941938f4b1511158e531899f28ca1aec29686dd1ea2218c41a89d50ac6295c50793f1065e1cf22b1c5d706e62c0437a8563091a358488a8ec3063e1964a7b49d593aa2bf49ff873c933f190433e8f5110c620d42eb837b063d0fe633e86dd1ea2218c41a85d707024ee44cf83f926b148fe152822321b248fc5ef8031028d4d6657e935913a928060188a00a98f4cb4a1882a5291d52664468ec89d6750dc75991daa8bf544c77853e78d1e506a9cac5c5261d17d634885f49c9b141c74649ab842a39324cfc67d1b050de64cf89ab06f226429c2d45f27cd2a6e847910715352756a4c853d0a7e27527a5c1e71e9517d631585f48a4b1524292537b986e531a96ac2a325a9496634192589653172c594448f891e4dea83ecfeb20f91af618d86bc940300b450051359f524e12748c18d22692e9e0698e90814b1554052449189222e9a7dccfb92729496605e92588e8313c43a055278ab2297aa92c28b153148fe168923f07dd1aee35d880aaa471a4469353898702175a7dcc06900da149a13ac12304e93d7e0648f5e8ac7158c1f58fb89cb7396c2da43ff9a4e0ffc3479388a2cb1a0458d5073836e15942d6844b22c92a6e379854323aa41cc54d54db836e536a781c0bd1e05548626c941ea3ab150c8ea4aaf955e19ec33c8a36a10f0fa43bc854705a2313c22b80bb210d547e6df83c11b8154762a0840293eb27d49f840b787d21de462791b7089602daa1ac6011d1a33aa0e3c4f3038d31960c88c64a18b50d4862551ba71a33ac11680bd23ed34ee1078d3aaa3329ec29b8a6c98230a2460855178d0e535aa8ac5fb24a1544e15191db0b9a296a8d4c0a3015e0a648d452f3986e39e2610cc4b184131467cb8c509f433e8497955119cba3954272488186462202938c32124e14ba6152831717be4ba2169c54902760b4aa26c5390a6e297214dc0470535500ea268c2c9c7b0bec71e9402a89b513440542cb8dc20a741654aaf94821a045574a11aa22289c2998a10aa23150429a8b1c90e71b3c439550f8cfa2c4aa57c1e503be3762362cf43295d16263628588aa0b397c9694da78cf654126cecd9d1b4d542e111948ea9ef37741de8dd2a5c33c5c9708178985f53dc4e644bf8d9a172c1cd84be97972f2c6178004a8bb0adca2e54e78cda19bc2e583eea9734b8c01a54278766535a4cec99d29714b061c68a5a93eb393c4fa50c7808a044a759c5b7218d2e3671b92d8954f52ac0358e37284e00d2253d3af276a129a515cc73154d1aee35d8eb28847115c627426784ce108a4ebc9d113ae542c960853f0a6228924ebc9d70a7e14d453449ef945627ba525ca4b0cee19fc5264ae5a62e2e347274a4b949619ec572544d8dbe1b84a264c3b853a0ca461d4785830203a4097878504b5275e4eb853113b15396571853715ad2b4e29e8ad2997b32f459bcb450a622cdaa3dd27d168e14c459c51bba37606bca724d1fa8f6539a57dc67d0e352a9e71b8afa940b2a9c93c8a049a3334641e48d1eaa1b254429d89c095270c8414690691ece4a543488a92aa1719ec14688311ece50ea620cc410fa15426195832f1529541e2ab91bd8d1e46f2189ccf3221a068c18955058642214aa7cc4b529f1540e8838ff10cd554062318f689f873ed429a832f1f8553fe63185910816148aa7ec54309c553ee3ac89cca9db53b44a853e793164f9c4c854f9a45a529aa72c67f0cee29ea32dc5cd0cb551eea72867712bd0e561ca947aa28f17148a391690ce12a26197832b151146ee33b867f13c13e7e7cf842a8cb738dc32d806b295514968dd92810a4953aea758d02a9ef1a444e554f58636261aa52c13d0a9212641f685289ec702f47b14eb7892a425a3b2c5cb0eca2ca232dce370cca196c0578eb69e271b943948f13110d2876a528b330a6a2872271c56109c52a2e195832f151553ce4e689cb275e271aa78c6d70db226aaa77c32f20c553b60d789c0a147428c33c867d13894ffe19793fea9d70ef468254e9854a4bfc3b294e89d671b5c75954e98d9e2ca497f548788aa521a668c19119a1269e4d3853f0a62252277fc6e31dfd46b68d692d89d6f172ca558eb70d452ca61f3905895031b5c36c8b3e94c72a0433d86790cee298a540d4e915021a0459454e98cfa19fc53354e792c6539633d867f1389538e78584e6a9c3131c17954df83be0794a1e4ecf9d9e21ea577d29715dd53761bd837d14b92c361bd837d1619536e2b285aca9b30aa40934aa189fa50dc1af8aa0a9af40e4a62442580ce01b405180b1084953560f38faaa9a7) (ReplayFast.packedGroup 6 0x10fe3b987e5087e2fe41ba4cef807a016ca1180cb19dd46a6148828912c529b6148828914d945f6197896e8493092414a515b883a16d27c9c28924e1348605e8f929a37346c1de8d20a29b530c4a0512b8af6263a747c17d1d1e05ea88dd33301723a4a88ac72f1cd1437600d91b4a13f0dbc1f75095862209ac15950638c9218dc3218b58a0b715347f0502992ae495c4b4501ba3f6391a80cc0a72129399e3448e6694cf299c230846314f5299ea358a668d47112c3514ff99a8610fc6a54fc38c6a3e8a13acef70096078c13a85209f7309d496c4fb5a1963db41274f9f8ca61c3a7a5c5bd0de20a8c7a5871d25da44b43f74f4b8c9a1c3a756c44f0ad9329e8c8931b0621170697c92d884eb1b342e086f325f209d401a4b099612329a747c19526652b5e3798ad68bfb0abc2fe4e8b8dda1cbc3874e3d89fa0d725f9c6ed17e5381e34485bf016d37ee9c187288c5f18bca914de3842a39b26efcb7b21f933460278034943f11a450f47798b7e1de2429c67b0c621a444294c938ab21602393c28d142916062c0911b0e4d323692d8fb68ec71a443b143ab839a0eaa50fc62f143d31d62f4804f25b10e4e1c5839325f115ae2e5856b2a1531ce34383ed0846160a0d6c541282104ae1958559035a04ac86e4b998dda2e645f9c72f19192e6663982a3016202b437684ff1e02122c2b687130e3e1b4c756901b23b929ae5c281df255d27de22c927693b727dc535853f13b52b8e7cf8478898f131c8144ad7855e4d9a54ac12322e52a4e80c839b0979292e2319276947f46c48344a1f8d224682504d44d292629aa133c55104ce377a4fbc537173127c66b28eeb059927be34f913a8fbb1f749b045fd892e4532158c06b00ce093a10fc21f05610b8637882a319825284079904b05e2180c30485fd05c127b6343912b2155278e78282f293bf0424a3649d5894e2f324e7c39d294e4a3a4acc68501d6155437a85cf139e256404191a913aa1964745912102f2475c0778e37231e471c15d909e93ab46a412a83e705f6537a4acc95901d61bd471e4959852a275437a85cf05f619644ac8641290651424ebc5550102381a4eac0eb0dea38f437a82fb13aa1bd42e786590c8237a24eac9cf0d0a03ac4eb89d50b4e39da4ebc9cf0d0a275c07549d58dea0bec4e780eb0b9e0c7c32c89d51bae37340408faa93af168c73b49d58d0a1554753842d214e0f9ca53407b8d0a3a9c335905900f63292211c4230cd5273e34280eb0dea3002467c3e70069194609c94aa86030cec36683008beb1a142aa936b25960f9ca6f45838a92459c7dc45638aa6043c9564487890e334463a44878312063464944138a1644ec115803487f33e64747433b87d2287a180c55507d21de464f813d027e4e8a153c9f1269906b6095848681d7190437a80eb0b9e104c0d682a513a62b5c37a85c5152a0b320d6c4130b8a1bd407586851ea2218472f8301054e1cc419d872327e614b446789f71ea2218c40b88091b0606b433b85830ac50cee15383010826171407585cf13a20fe40d694391496360a153c2a71ea2218472f84130b8a1bd42e7833b13da3b2219dc2a706021bd420985c50b9e273c4f68fa2854f0c047a8886d0fb2218c20985c501d61a1481c86d70b9e27443b2833b035a292c6c189d7054e4ad219dc9d106023d4443687d90676273c7a689ee8603104c2e2830101d5104e37a80eb0d0a17d432887311d36275415290bb044627d47b18ff90cde09ac209921893ab17d407586f50ca21cc474d852d27e63b8436e86f910c2397c43188171012233c4fb93b30cee158c4ea8582919f278c46746518bea1bd40758651054a1cf4571465194121bd419c85cf0ca2277a504c0eb21de1bd419c85cf0ca24f7c4e7c9e31f6a0cac50445f58dea1b7437c8869108203ac51f87311fc214b419d85f501d61bd451f87311fc214b419d904928060cbc8dd94208677273c19d43f987f20cea51fc6f50b9e2fcc56b86f50b9e194419c89df13a22fcc36e86f910da1f644308e5f10d21cfc19d89ef1f862a4c6ed8a3e93bf0beca2c45f5909217d44ef4bf3a1de03aa5abc2a70e6927de4f1832306361224197936d13ed2b8ea85929895af4ba454ac2fb2861295e6fd85f31ab1283657287790f961a3ca4c4a09952a2a3433b86dd256d27ee7649507245d27d611182b293e308ac2dd49ed8d1e5074a0d49e78d1e4e2a1fcc9ed0a760fe24eacf5110c21eec72f86dd06620a740d6936d059217140fb8b508b071b7456e89fb15ae15648be848702a2160a467cd830cee25d22b1c56315c51cf611190bb27424e7a2b1c1ad233a17145ab430189260c021fcc52f13d50cee7a88863219e360c33b8a4086031de4869868f1bc506b67a888630f8e0cec9fb868f042a44ea075c64113aa1a1c2e7856307f21b7439e8f5110c621843e38e5f01d639c43608b8f133e0854a278301218a1aea075cf5110da1f642e783f913aa1cf47d1868f0e8a110c2b187170cee03ac2f5938b283608548ad834b030e034412c869d0f9a06b4467857913ce24e44f841ad92361d9a075c7170b9e0fe44ea873d035a03ac467c1af22b503ae3a2855b1ea221843dd88690f4a3e8c22189e7119e283472481f70d363b4c14780eb058d06b67a888610f7621a43d285cf07f2275439e8fa30e8a110c2b1891b1412)) (q (ReplayFast.packedGroup 6 0xcbc34891f28f0b317c4f4472b87d2409a36fc3e9228d15c63428b0a85971a3c94242c1804a0b0436f85710e562c5458582cb0f0a317c19387450aae215a3c2c2c10dbe1cac4f4857106562c2c58a80250e8a3e8c2ab868f246a07942c142cb8e562c2c28382c1162a1b7c2b88025029e1c6455986e10df2218c43087c70f7622ac4f483290596393c98b93810f0a5082455c13d044632ca395c2c10dbe1a3460080248ae300942b88b150d1a30022b8c6350ae22c2c0f38959166915c62b8864113a915c631a81e712b200941808ac30ae227ec57089f711091b7e16088ab004a285450483010dbe0cac3958557140e525c8de8fc2940f434c3668a0c8e570b0445586dd004a285450483010dbe0cac39588850f8e27cc572949693e718d43a248ab94de14dc53e42c1858227cca4b95190e3200944558a0906021b7c1948f4d0fa227de3e38ae493e70b0445580250a5a1bb490d925f05f20434084851104ea124c8004511854651121f2c13b09364f12160c8ab0a5a0094288919703ce0f9489a89f713e6281c29b82c115a9281e0f382c115c127ce4fb89f3004a1444296919707ca44d4a7282c181064b7434682c103ca077c3478aa693ef0094288852d232e0f940f38ac7158627ce01285110e2a0a4431e808307d2359412a837313ed0f9604192dd0dda0a8c17c81df225a537c1f292ca93b70094193832924da27a2288c51113ab079c528451196461444376852d232e009415182f913b627524f4c9e915a62b3a4f4c5372921276e376925f0546012c535451196461c6455985110aae4b5a288cab3004a2c8c89a832f0672173c4ed851108f20e5c6ff8df308d22c324edcb231566009419789db179a1ba4372852d232e1a1c88085c513d22224394868f283619ac4f8d3c907da51bc38394de93d318f438a88390e7e175c4f48b0d15dd27a638a85732191276e9a390849157285445589db064e0cbc9bf8ab093b751ec0128b0b03ce2cd4041868d0e2a1c64111921904fa0d2c3e887cf106a397c5c785d303ce18f459a48ab8a5a009450a8b0b0d1a1c8c0f38b3501061c5438c875d065622ac93e85370a5e0a4431e8f4d18921f544ed8b2e915728543ae802516160cac296868d0e46079c59a80830e2a1c644558b39052218f47a68c490faa2cdc4edc73f0d621a3c4ed941a915728543ae802516160cac296868d0e46079c59a80830a622d1c148863d1892276c59b93e71155276e10e92e122d636143838d9a915728542988b47004a2c2c3ae832b03ce2cd434691c7275e2cdc2e2932f04fa009458581e7166a41ac31e8d1706e622aa3aecad91ef91b7e522853714910b06372871906621ca47a28884804b00944f4832f1426281c38c8a2d1e9a08263e78e5f13f500963ae802513e628a2012ca070eba2864516871504120b0431a86df0df221a439f91cb08b2284c01283731dad1d7610482c10c6a28b45038a130e2a1d7451486dd22c639c41b985b713e11d7610482c10c6a28b45038a130a5a1a2445085bd0eba0a2c4ed81e9192e47624f9ca07142616fc05b475d940e284c38a91e50d1e0fa48554209945a27cc1488c91145218f43768a07142614b417c875d0e1e364438e820920d63d641f4842893e70be46488a2d14521d74170925e8ebb28643ae89db1df627cc624475d8eba286277dca070e7a284a648c52d1426281c4508a2d19220e4c17c8efa87271a2437687ef0b7a0e4c9504efb945a0a4450c86910c6237ac9e38d90992314b450386890e461bb432687050e0e2864624832713e60aac77d8c909f3f1bb417c8f9e970f06dc5c38c1f1f7a03fa9abcc372635498e33d875924c639b2659c315196537862a9810f1bc14cee152813926ae4cea9eacb7928254ece36b9524a747050ca4651e989264e3a4fac9f5217a09e44794a9589162a5465d5109880e39fc08d847920060e5c9e891e922114e860658ffca73f2a5c4ac8a90a70717941cb4fcf89c213a424b8fcea5370a941595095854a4252856c51f277924561ab83f7122a4a6c03a4ca18d9a1b3c07f4c9d99420f541e78c9ca09f12ac1ce4fd78dbe42b47eb4dd580c6413a2f9d035075e37542f98d40a5df039c28692eea6d74e346758e8d27a9187e7db804f0d06078c30f94d68967154c08782e709654b969e4938ca3fb0dbca6f4efba3fa3bea7dcc1e705293d2e15181e303d63d2c7dc4ee78dca0b249728ee6a6cf0be466f5359867234fa9a7c7d91e994a1633f928493db0be42e286f11dee48d44f6804b297140fe963903ea69b0a2453b533784463f5298dc1e903c200d2460c8c100b536b61078dc69a734cdc0934bf59a7208445fa4d399b5a083c69c52f58da63ac407d93aaa56f4bd4108820f1a6d4ad603284391e6949667cb8ef28b3f1c742cf4c9f89ce13a42498ec69357135475d407b80f60c0205bc5470d0a421c05b433b83d6078ca6b413f8d8226ac5c7407b8a921a141f4833b193e04fc3668e8900f5409e813925922d1424e324940690631b6484943fd8dae1a0441a87b3106248a41fe823ca55f0c6c42d49ef8b8a27ba956c62b0b7217da94cc4d709be3ac293bc4db09aa3ac2126d401049a3a22938d43122d5496e023900903d91c4e3758712a47f02e483551bb818e478a8dad2e31cf20ae475b51b188620fcc43f4b9587722e525fcc30b2261) (q (ReplayFast.packedGroup 6 0x351c06080ab014610546a584751a823a0c1af85eb299213446408191068234d406c80dd17ae33a42bd8571188a01341d9457182ae3c749be43419a96353c05380a9014615c45eb8049243e4be41a087251a7d15c60288d471a9e1aac12c8d4b086e030402f91eb104e1a7223ac0510792351a20ac4c906a70144a56423386c23f320acc0e51f81014606080e101b6037c69a8bd719d2017c01c84751a9e014402d81590502409470c82331a86470c2b885e5082a1d4c32c8d2b2212094c6a284390ebd08ce23a8d4f01c234d406d8bd700a2409401c80c100b60a0470c80df19d2056405186df0392180436d8d4b1a82134426791070cae194c1a9836b190235141fb843b236a0f7c6228c130fe9014623a8d4f01be33a406d8bd701c234d422c80c101461d1c3a4874b0fb61d4c0288159050235241198c450e56352c3c286111a820f3c6a686010db6441c1a98d4507ee10ec1ef46119d0a0d7c308860b098a188a3c2c0391a86470c7fc83c5096a01348dd8d4d1a564e0c2f283f1112e08bc03b472b8502352401c85910dbe350c8e183c5009a353423c83f100ee08bc11885e50def225c69546df850213246a44281879a0f5c1e18d411a9a07246a14159830e060c36f8d4b190235241e1828080a31d243a984751a9e036c5eb803901be33a40708d35018205640c381850302060c6a58d3f1972320402880f527221c646a283f70dee3502140c4dd1a85056e0a78153197203bc604415981c234d406d8bd708ea353c14085e90e9a1e5c06f8ce916e64bac1f884590c4a265423c86790ade35b40ac815b234117a662585378462146e3338d2a850335147d68d431a8a1d243a984751a9e036c5eb80e11a6a40940e48d410e562652119c74d0f2e1d243a9874716e6055c6928c670fc206c469982330a720a04695866710f203e46a2447581b62f5c01c80c10a6e146c8e1805b0a36350c22085e91a96038469a825901b62f5c02f80df19d203043a384750fe2060465c451b8a3635242f4875d8992352a395c28b215117a60708d3504b2036c5eb805f01be33a40608443030e1d7c3a985e9188a0a2469245e981be33a40c380db17ae017c22180e11a6a096428d8d490a6e35c43a58fe92386028c02584d11902131426789331d62038ca6980348a3714dc6a080e11a6a096406d8bd70072017c06f8ce901820f3484887470a36352c22181870fe1146e06080e101b62f5c06f8ce90a6e350401c83cd21221d243a9874b1a6a02ac05484751972054c0c08af11a6601d40398a2f1ae2351469583f1045e0d1c62284410a3645a469f804b1a860c243348661112e0d9c75d85e888eb1d243a987470a6e35040708d3504b2036c5eb803900be037c67480c108ea48ec3f88d3f0306320407a871907ee351428f9391029a053c6998727861a34aa38cc07700ea08c40a791791a5511d605380a90146110421e8d431a8a479c28f84751d8d188e9718ef28a6f038469a825901b62f5c01c805f01be33a406085371a8611043118d49078642443a3923b0fe234fc0c381810306352c65c8c810def03d4051905d0de60b8c94c912c8ae3013c01c90250bca15c4580822f00ee34941f88c45096a4e0a311c0df19d2188c36fc1870306352c313c4cd1901188e29b8d430882038469a82590d1e036c5eb805f01821d7c3a980db17ae037c67480e11a6a028c81285e5009e15c401886230ca515c61cd8bfd07e2319c622453781c234d412c80db17ae017c06f8ce90156028c1af8ec30a6e132426884c51a963204221893301c63ac4668453781560d7c76180e11a6a096406d8bd700be037c674853709ba32042b8843d1a8a101c73f856108f115c61af80a31266038c93b8cd08a6f037c6748d4901c234d412c80db17ae017c06080a71a9615e422181871ffa4a4c0a781530a0e544465c44139a8e52b41e48e831a810c060a38c24858326a40d78946841310cc067846d10063cc43a5924e827f44d462f8857064e155c4f940258f0a1a1409f82c1045e009438c820906020cbc372947b0e4e27541a591f3197a1f4434785c50f664afc33642098412104c09f82c10e321d7459a83290dca0a243e2845b86b647ca209c13f04121d741948413262e04a409f87850dca173c34282c1045e00942968719051247cc347889b0d89104e09f82c10f8e1f4418c4209827e1e141608209063104fe3c282c1045e009409f8ab1060214dc561845b08261a1436f4537804a04fc3c282c1045e2ac4180872a88b70b0409f8ac7051a1e1455887150e32344431385b9106a1bdc427806f0d0a0fa422d86b4882704fc55b8537158904fe3c2802513b615c4600813f0eba51ec01288d70f0a0be492f810d021238dc209868f1e960b0438c8b3528624a1485c8859064e4d3a09fc57128f61e14160822f004a14b438a82fd14b20cac3b287d10f9e20d43e38e5f027e486c60082f9261a468c59a49db8a5a00943c2919707cb0f9434289f7180120de41b8c828f0b276c58a82c105122c2c01289e9156618d47a8886d0fb250247b383270f0927a64ed8b150dba0b041448719252a1f4c43291a51645276e1608289161608bc012852d0e2a1c64169921b13ee2acc4ed834b1f261f4410a87b30f8e08f403790ed13d24c5c094817b052a0ce415d8d8493ef1bb417c82a31dee012c8f449d58dce) (ReplayFast.packedGroup 6 0x40ac1f891830bfd000e20a8d4108262f5c06b8ce9043201446a380a3007631140018d4f09be350ca3b846f1901137e20a8d4108262f5c06c81c925d5000e0018007000211d46a4841317ae035c67480511a8e15fc06c8d3504320d0412c92691266200c6408f3109ba0ea46a1441588262f5c06b8ce901b234d410c872b068e34fc45a92c68827137c6a08415014602ac10c80a9082633a48b88d3508ea35241a080511a8e3fa462587470e9e08c43ed88071a563e0c6a786671fee351226fc415014602ac10c80a9082633a48b88d350682312c11782311a56013c44b85e52049135e2188d4488df03b426f84d724b110561f8821900a2351c1fa8d4507f635041b080a3015602a42098ce922e211bc69a4413807211d46a48219068201446a3857f21221d243a6874f0ea61e5c4038f29197210546a0841307e20fd43fa4413868201446a380c1014e319c03a846d188a10c4209441588ea352401c834121221d3c40387490ea601446a3857f0432029c1fd8d5b2362319c20a415b82b63112267c4dd1901130e4338cb888eb1ebc5eb84cf1a8608641a080ab014e02a4051882719d216548b88d3508ea40944258d41098635142b685070fe5212e67480511a8e212c42b87549097028c05580a922e234d40288d470182212c1458b951006215e7988ff489870d842ca804f0bca42cc5fe904f0736163426684c320f911d605180ab043202a42678d430f5e209c67491711a6a2f5c0288d4707e20fd41fd84751a89209e028881f1a8d208e65c87f5a7d235123d7c4cf0682030406c8d350e56350402487af00b6084401d8d4d188a12d49c1807d24851ebe3a387af0fe9207e266947719011fd61a089948f5f1f9410c84cf01ae1cac6a08ce901b234d40288d471a861aac3568d4f1a9a0d1c69f902b0bd617fc7c784ab21ee3512395cd430682030401e805b0e8e01446a387e51fe9198e06c92ea899f132410cc0511a8e02ac6a582190af615dc6748d4901ba34d41198d43204a133c2629154875f13144414233814e02a405580511a8e352c2bd8ce919aa2f5c06e8d35046635141d783f107f611d66a0836108df365481243af8466351405380a9015601446a3857b19d233545eb805f01ba34d41a083af046234ac3338d4f0ab6388a1d7c0a7015202ac0288d470af633a466a8bd701ba34d421a834110961d5479890251fea0ebc6a085eb0bca194a119c0511a8e15ec67480dd1a6a029c05480ab19aa2f5c21a834106b208cca248c6c846701446a383f5068203041ef87db0ffe0a2c237421980a2351c6a5834108ea350c1198bd70e5633a406e8d350072027c6a2861104fe3d7a04fc0dd1a6a027c0288d47086a0d04060821908da20043a985371095086606e8d3500be01446a384350682030405580a701460fc41fd86670cc63504695836123ee094c10c8f370f5e1d7c8f5818d1902013c65c80f51a71086611882530432070c00993ab1e4246ec0c68191197203d4640472b830e01446a384350682030405587191006208c23683f107ea0fec6a28d4128e647da38cc3410e963fa2174c35907ea310a04fcd4f05d234d406e8ce9068201446a3809f0d2e21f4401869b06823cc48cc409f99d2017c0288d470682027c28dc7471fd10ba602f80511a8e10d41a080c10156029c13e825924d220043ff87530fe208147c681911a7e32e43088c810072351407a871907e20fec0938d4105d2501475893aa846711d46a18d4b068201446a380d901ae34d467482331a8a019428d8d4f04b21aac5d3451b9a8a01446a38d4b0c46146c6a04623a36220043f48ff68a37351406b8ce9030e036469a80511a8e146c69582530c46317228dc04901b2090c44b85e525d508ce06b8ce9030e036469a80511a8e10d41a080c10a3611b48c3926907e235346a786671a56478c1198f310e5508ce1aa8d41009208ca395c34100a2351c06c8d3524d2353c42a86238bd646da28dc0d719d201446a384350682200c3ff8f310a36315404f44759a9611d43118d450e562f5c28dc0d90a351cae6a5872b08e9146e69a825904a6146c6a7472b8c46351404d80511a8e10d41a080c10e561d1c3a7881f100e51d2395c3411fd1188e0288d47086a0d04311880310021d2c3f4872b1a6a03643c2cfe917ad1cae12c827d25d6353c0288d4703923fdc6a04623868201446a380c108da0fd41f98bd71a82036469a82590e5511d60288d471a9610d41a98bd701b2035c69a847519d201446a383410182188a36fc4d11a91188e40187ff0e96027c000805a88eb0d040288d4724d2461c6a78d4d0c0246da1a9c0511a8e352c21a83410182017c23a8c8103220d4a23ac05f00a2351c6a58435018202ac05480a308ea33a4a2d8d350dbe3e341028cb90c4634fa395d1871a9e07246a6462381ea00e469a834100a2351c06090251fd21d243a78753100e1c6493486228dbf0d040288d4701821ffc2369269204a188e1fd8d4f03923502308c0391a6a017c0288d47086a0d0406080a907ea3d7c236822f04621ffc6958f8d040a45a465c830d1a7d11d66a5818700be01446a38435068203041a9c7f125261ffc283846d07e20fd41a9434180a2351c1a083d31a911056622841382b635121a0c0511a8e0d041ea8d4c86a73a346a2434186a6014405583410c02104a1a0c35300a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e121a0c3531a86000c6a483c30a560fc428d8ebf0b2a351c2198611019e33a42098f310fda200c3a7846d1fd215dc5eb8d4b02e20d02209c3f106a6350c026823300064e5c1d48d45000e43dc02d8bd70e92104c3a98cb900ea3af40a786639d3a3202308c433078640dc4018f310e960ea400390908b2b10642038bd70abf0c246a2452b86a6350c1e1823300064dc41b08d4506124e5c5eb87eb0f5631e40b5879719d2053c65c93930302352c80a92f71a8d11d61a9823301e603b423a8d4909ce1bac698451b8e9a0f0c6ba8fe91a8e10645eb44758466437428286eb0bbe4b8a1a9c04d04663eac1a9832d01e211d426dc5bd1c5511d61af94be865b32bc026832d1f550d4e119804d06be0e647d58555114208cc0268fab06be4c32196c35f1cf108ce1198d47065a35241e9898f06a6350c23a835f095e08cc6a3832d1a92136c64083d3000615fc2bb8ce91a96114c0cd93191d86146c65c8ebd1d7e1d347f48bd702e206e228dc04d00d2059407791b3111d11d61198d47065a352426d8c8107a612746a0910b28461d1c3b9851b0afe11d228dd42309bf1d3440884f689b70cb46a482331a8e0f4c1968d490466351c1a98d4309ba130e6a58577131d11d66748ebd108a32e220accb9082705946d44353865a35241198d4700060d4c2bf857719d2352c0cd81be86a70cb46a482331a8e0efc4c74341833606e219bcff500820fec3ee432d8466351c19b83f106590cde1198d47096a35041e4849d131e00f4a1187470e921dcc3ef93610706350c00884c909a2352c2ad811919010cb625a8d4100060fec5eb810f0f3508ce119847886173af465c43098786094e7d68fe884973fa402d8bd7019a092c69a423387e21274001901b19d208cc6a48253080e35141848e811a850c2600183c306b21f9c74b8d4a84a7122c3e14233893a000c25a8d4104663a048e14233819600f402d87470e921dcc3ef93610706350c00884d110be3202116cd2925d5077613684511f79076e1b18365262904766408ff5013f13446a1409b886e10d46a7936f1a9501461fd8b928007026c5eb80d91a6a04746a5809f19d201446a3834101ae34ac121800281af018c1298291174d000e04d8bd701b234d404f8ce9000602a40ed822d061211ba04dc11d1a96027c67480511a8e15ec21a83410182035c23688010ea6026c01c807481370774622809f19d2026c053814f02a6130a06bc0511a8e0fec06b8d4083bb01446a3811d1a96027c674857b086a0d04060803f02ae0c3c6a080d7253a01d206bc09b00a2351c05583f107ea47dc6a2409f823a352c00180ab014e02a466a80dd17ae34d404f8c4501ae1e0c119822f046207746958cb9031a076c116815501ce3fca119c0d70eaa029c05480ab19aa2f5c01c809b00a2351c060908918da01dc6a08d4507e247da06bc0a7015202ac66a871917ad027e15c80028137141c04d809f1972035c5eb8155188a012c00185070136027c65c80d717ae0554622811d1122053c36786cb2439035e08e80030da2141c04f852b1972026c05180d719d205446228045299d027e001809b029e406204dc0511a8e04746a5843501820c2c5eb832d19d2037469a809b0aee08cc6a48d43013e1344640835327d60cdc65c43538072017c7928757014209fc039433781ba34d41a081dd10e1027e08e82331a86352c0288d470aee35240c884d11901026e1968ce901ba0c2c5eb811d1a960cdc04d83530c22350c04f8d44866f03040288d47068204746a5843506162f5c1968ce901ba34d42af8039104220943a9880500e60a2c239432d80a2351c08e8d4b086a03042bd81870abe20a43cc81b0861f0fec94e8d5a8617000c05380d901ae34d4674830b08de03dc8bd430b80a2351c08e8d4b01ae33a42bd80d91a6a0d0406080ab19022e443ca87910f321d2c21f880719de0c2c6a192691a823a0c3008d4e82b7055c0ad42e3a0ce32e20eec0030d9e1b2c36880a9045e08c40ee411d800601446a3811d1a82508c3a3874d0e9e1f943b987db0f2e201c7fa8d43099213746a48c8105c63af469f8cb9284a063c07d8c45061e33a442285070a3e1c0c6a2430f8afe35b48d8814f1a3a351208ec0511a8e047404e8437086610c46a78d431a8a072426484dd1a92320405580a901460c3c674917125d507760ee8d2a861f01446a3857f06161d1c3a687730f2e217c75e8d6d01c64af465c430b86823fa43318bd6823b047400180a701520a94151833685c70b8c674800320aa3af415f913719710b8e00183410156029c0548cd517ae3fa43a3877305c6320475e8cb906163c5a171c00305c603dc82e411d80061b3c36586d1068202ac05480a31a7e104c5eb811d19d245c469a8257061e062c0c78cb9190213746a18fe90e8e1f949cb92f51a890c3e02f834101821fc428d411d9a7e06142098bd700be000c1a080511a8e030401c82191a9215fc84887470e9a1dcc3f8879704ba0cb47948d6d023a32e40a78c81061e426a209c0d901ae34d41a38ce88433132440f8d42800701446a3821908262f5c06c80d71a6a33a420a800308df0d1c69f4415886e10cc2188d4f1a86351426a84db23c1000e2098bd7082a350402484751a92035c67480511a8e15fc06c8d3504320d0406080032122309c3a786ab0d5a201c6a78d4d08da) (ReplayFast.packedGroup 6 0x4304128827f017e48fc69a415382a6245214bc1bd0366351c2c88d4b041209341b383411a9e110c14b83cf1a9a0ebc15282a303aa4d6214bc1bd0b22352c2d28ce9030e093400180d717ae00e4061805f00b6255c3a382890fe234d4128829686831b6c7f792ea836708240d984350eb909361268d47041206f426484fd1a9610d40d98d41009a5352126c003037a082422383a718c5035e0de800300821e6c2a691810d1a082479c82430a36402469a8d2b18c6352c2d38d47086a33a40d980d71a820f5425a91451a9908260de856f1a8609346a394ad0866033c0d98d41096a135c1f8820908da17ac401874b06823fa45eb84210a9a179487986548a37162c2c9900889af06cc6a080cf008206f42b7800318f24dc45eb83611fd235143a783f528fd09361268d4100823e945eb84b5009a06f42c88d4b0b4a33a42ce8ed113ca044c2038cb927f635140a9850d129109360de85a519d216440658ff91a860ef401e805b0e8e1f9481a41b3808206f42b7824b28463e1443f4041837a15bc0a7804117ae05c40b58ce9197206040d98d41049a351c06981b10f2a1d2ca11424d836635040208bd702e233a40b58cb9030206f40a7856f000600f406581b10f2a1d2c02d83cd23863524223847d083a318a0d9c04117ae05c4674816b197206040a781bd000606cc20c916d0ade032c0d887971f7610646548243049a34d46958ff9208906ce0208bd702e233a40b58cb9030201840a781bd0ade351c06981b10f32201c0d98d4308663ff4a5681db08e60a1414d8d34836701045eb817119d205ac65c8181037a15bc0a78d4701a606c43cc88070a9e000c0d98f9121e6076c14d906525d5076e1f8841109ae11b20d9cd4707aa0f4c6a68d49096a4512020c1bd029e15bc0208d41036633a40ed8cb900d2146c6a38415295a0f4c1af8d49261a2ff220ac0c31fd210543a68d4b0f2e4ac228dc1db197206cc67480411a8206f428d8d49096a318c20b85e7072d146e03480c3029e15bc001851b22da350c1e18fe90e921d343a9879703624e4c0c28d4b1a7e1124415903d0b2b34ac6998d348a3700e406183f1082e01d474487571a961e5c9c941db836601bc0de854f1e2106ce01c80411a8201340a781bd02ca32e428d8c811fb64b440d98d4703b614dc29583f107ea448c6a2806d1d1a4f9454a8c8b1cfa518229bcd4707a61b7ca5641b3818615bc2cc85a51cfe352c6a48d4506123a442868d4304a222bc22381b28a37062428d85991a963af43ba878127d6141c2868e7f1a89146e07481892026351c01c80c30ea21d1c8a480751fd235141f883d306c2448c6a44041818606f428d8d490b2a32040208373029e15bc0018d231a8e169467485371721165628d8d4900820dcc0de814f0ade000c2668d4b1a46351c2d28ce9030e06c429bc7950f261d2c3a98fe900ea470c1f8916c8a37053c29b8c810a36138665c84ed008206f42b783cd0a56348c5788fe907e2351c6a2874d088a1e5c7948ce90b323f6c379940525a23a34270451b86e6053c0de856f02ca33a428d8d43077616541fd83f71a8e351459d8fe91a961d1c3a68e890fca1e5c0d8865d013a17ca2cac0410a55146e0b28ce90a6e3204020814f037a15bc2ca83f100ea1d5c3cb81b1030e146a2cac16519d201040a781bd0ade165403a87510eae1f6c3cb81b1013a061c6a591e728ae35122cac3fb0c22351a29bc1bd0082053c2ca87eb0eae14dc6ad80751a86351c1f88611888e17b6001847c8b2b053c0de856f1d7e1e5c75e8b9119720594674453786aa0eec020856f27324e6c1d493971a8e352c04e84411a8a16646a78ce91b1608bc7f785371a6914ae7f480c320bd146e26e8d4a88eb094405f445f9fd24bac79c8bd687bf1f943b983a900220462003c00707bd105606980391fd21d243a687530f2e01d48a48f2907e2208a1a9d0af1d790d066a683a31e621d2c7f4805b17ae001c97588550bda09b47ac430ba3fe3fd2125c00307e20fec3cd8bd684330c2c64041bd800608646a081bd06a633a41258d4728461d1c3f287731fea350c2688c811d7a1052125c34106a633a410c8d41000600f47408d4304961d1c3f290351d323fe21a9c34106a643444a24353843235040a783531a8e117c6918bd688bf0f240a7816b197201840c0899501a6000ca1187470e9a1e5c0d8845f0fe209441438413853234d21a9c0030196104c65c835308ea1d1c3ed8e9708f2120487f8d4b088e35146a183f126c911d610c8d41007a0d0402d43538432350401e814f06a5104e10c8d41007a053c0b5835397ae0d4c03a87550e960d047f4435380060fc41fb926511723cb46a243418432350400183c923863a046a342338cb222c46a641bd9a9208cc69883410dea352410c8d4100063a5c6a383c728461d1c3a687e50ee620447fa84fb1a8615fc26e8ce91902066c75e81bd02ca32e21a0c6f5220a1c7438f8d4b1a9208646a08003007a0f341a08ce906a615dc6a38ae3242a01140b88fec86a7352410c8d41079a263a1a0c5791026424210cc21908f226746a34219868211d41a98d43046608646a38419080e105c5eb8d4504a60f146a68505009a1c14924421986820d4c6a183c1082633a410c912b1a95104e1a98d431aea3afc06783c1086611d402682330826044c3f681710e9e)) (q (ReplayFast.packedGroup 6 0x1c62281570af610520fcc3611a860bfc0648007188a00fc02d874f100e10cc3a387e5075200441858c81033a13346a5805f00da000c1968451017e07e412882051a7d0cb66a18433000e311401f80c900b61d1c02f8d4f065a34fc1328204865b001c622803f0192016c3a788070e96414469a92690ab635c2185cd751d7e10cc0368007188a000ca3b8ebd284a0dd46748cb91a7e352c22e90ad1d5209ac1f88d4f1f6234d217fc45929590ba61748d4b05fe1134001830b1d1a141c196811b1a8d0cb60038c450006116421a853719023194235857b08c20c246748bd702ce31e2185c44d07e2101c2088d4717ae032421a83090a6e3202184c05f000e311400180e503223c6499382510eea307c3a98c6719d10bfe1748007188a00ec65c82ff07e2101c2088d470a6e2f5c0648c8102aa0d4c03a42ff86c23a34448804f07310ba600184c91a920f4c6a38e7f080e147c96892f68317001c622815501ce1d1c3a4877f0ea6062c09742b98b4a11fa0c5c007188a0554001818d0316352c69f844f23a234a42ca42979ffe4df213fc4450bd9092e0038c4502a2092c6a44271800e31141f8840d18ce2f5a126c0031e5a11140038c450f063f641268d350ec209ac17f424d800e311407381810f0604bc28380031e5a09346a783471a7e09c413f8d4306ce44f42e2907084ff0604030844103ad0936136827908de34d2125c007188a060480a8d470432032c9c98a2f1a96350426e8e7f1a86141c1e19066843306040038c4501ce32040658c13145e1e0c6a0812f037b141c73f41b38a1a47d20adc3f107ea0e640248bd6820f00840018473230e1a9c69a86131a9d035e0038c45034a066c0d08c8119d232e40a88b908083508c3a4879f020d001e0de8041000e35040d98c8101da035c6a3824b286e09348638bd681af056c6a184470366320407680d71d86136410c8d4d00423bca10cc1b31902056c6a184d905723aea06bc15b1a86001c06b8041037a0da488c922c8367056c6a18041043200c407880f301de32e40d9827f1a8e054c78a845e84ff08640778cb9000e350478a9422836703cc078803102b6350c0038d4101ae35241e383cb036508660038d4101ae35241e68219197209fc67480071a82035c02081bd0ade000c01e874d0f2e3ca45eb8067008a46043cd8113091e52ba13fc21919723af475f874d000e350402081bd0006508c7f48d4717ae16a48c08e690f35086600380d700820864422910b1851086606b8d49000e350402081bd0ade33a401e874d102213dc24e8c28807b00f4848415b837a056c003943682b701040ad8bd7008a198c06b81150432000c020815b17ae460434683a3000e35040de84e90ac2159c0f98e8919720c2c6a3415b81ae0e8c02081bd0ade09fc6a3815b190213a42b085670b32219c67482e91971056e10c81bd000e01bc2a6815b0d0a10aa10cc2971a8a000c020879b04310a5e00180410f362f5c13f8d47074606f42b7815b19020a5c7fc859919d20ba4a0a8cb885d3443c794415b84fe351c06b8d49000e35041dd8041037a3fa43a387e52736352c2cc81a5272233a40ad84e0852f000c020879b17ae035c6a480071a820eec81a87ed0e9e3fa213fc0d71a92001c6a083bb008206f42b7843304960324a2a846c800f035c02081bd0ade000c0268007083e12dc2a6854317ae0a5c6a182e904fe351473f851723a6351c6a585ad1ff2353c06488451d3a32e42438c811e3603a41ef92fd0ffe1a4c23942e9852e350c06b83c31a910a5e0de80070a9a12dc1af937084ff01040018007083e08665eb80d704130c246a4400781ae352402080071a8608246a38fa517ae157c0038d4301ae35241e182091a8e0d84203806d00823e945eb804d1fd21d1c3a68773102209fc24e839f1cf203b4077821884ff035c6a481bd0ade13da104c0071a86035c6a4804100060efc10488030e9609fc6a2878508221e6a104c0071a86082414b80d71a920efc21981bd0ade033c23683f126e10a5e020922c84ff035c6a483bf208108266a180d71a920efc2198041037a15bc001820906c2123c6a28c7917ae03241744209895e12746a180d71a920efc2198459037a15bc27b880d101e1f9440193971a8a08cc2b082088467322c2d64209889e4ef48fc83f117ae032423640078412035c02081bd000e351c66f832d095e18449c38232800f001c5eb820906be013406b8041037a09341f883f51a8a01b422693291d1a3a0c19690030b86138a126c0d71a920f4c7f4874f100e1d343cb80c3008206f42b7846d086a10dc2188d4b1a9e351468e806d0bd232e469a8f29013633a2003c0d71a920104001879b1f4a10441f88d471a8a10c406783d3049a200c400874b0fd2001c02d420981c603b40778c81197206241048bd702321df4403824d80823e946a380030f36035c6a481bd0ade033c1e981da84130d7c0768c8101de32e40c480f301e2038c06b8d4902323afc3a68fe907a60f5c0d9cd471a9a054e2238eba81af01040de820901ae054c6a0804d096a0d7c1968fab26e203c42a6868909b650fa0a9c24d000606f406b8bd70072030c02f82090366351c2d28591088e33a46a58187052e351421d835707ee054c65c806906821fdc3ad827f0ecd0d066a2804107ba141c433819f1a7e0d1c7c38d3484ff) (q (ReplayFast.packedGroup 6 0x3aa4117814f1a9e3e540078102812301d46a48d4b002635140038c450006351c04380d30afe2f5c0338ea91a9e00ec31183d32122309c6a0874f0d56201c69a81db053501d66a584c900ea52b46a58003089248aa03ac0751a95021e0038c4502ae004203ac4c91a86004c6a28007188a13349cb809b19010106229922a8027004c02080910eb901060438bd700ea33a40038c4502ae00440208d41008609fc1f891c30a55024603a8ce9030e021c5eb8007188a055c0088445018a004c00184d103f232043ba85710ea615bc138847a810f0244206808681373b049be409184fe021a03ac013000601d45eb8087088a103415c4087810e351a045c0b91a8e033c001822d1a7e063c975809b0ec24b7c69540878082350404387472845021e0208d4100261f943b98ff51a8613240fc8d4a80eb01bc02f80411a82004c0038c450006030c03a81551972021c22683670992134460f8d4b190209440fc80e503223afc78c874d08863dfc6a786db1a99021e0208d410026001c6228d43238623043a387e50ee640d404e8ff9264e189a03ac0c3000e31140208d410086004c0018011088a169403a91c30a560fc423f40758022001c62280411a82010c0098c0f09920fc46a58075215e07e2020c013031a04b45eb40138026352c0ae8bd707b604740c580cd1a8e34d4206829a8027001c622815d17ae021c2088d41081a351c0098cb901ce001c62280411a91021e2278007188a004c65c80e702ba2f5c6a4800302be3504043808b0112053c00f8ffb145e0fbc3b480910a0e407a043c15d17ae011c0af8d410292001c62280131972039c0ae8bd71a92000c043814f1ff61da41028ce902e606f2102c007188a35240098cb901ce3fec3b68181160e351c12681a5043106f6343814f197201b4003800302ee117410e8d2b208e34fc754866d2956453c19c415f82ba06345eb4149800e4cb2009c007037a352c28f81a10026053c99681488027057c6a38d4902ba2f5c0de8d4b089e147c8fc8d41078e001c622849f00860684001806d017e081464080e51ff61da43b887a70fca1f8c9cc8d431d1a0fc41c180130462466c0b38ce90afe4182118c25105fa08a410d8d2a840b06f46a5851f089e01b400180f5029a41741558af705e906f60af8d4707b6062e067811c82bf000c0ae8bd7081a408c001815d17ae057c6a583db02ce33a4065811c82bf103428f81a1215a00c400f85cb1cc2022434390bf1d123cfa0aecd49000e3114037803f02ba33a40628157046200446a5815f1972147c73f8d41093e062c64081050ade16320c5d391214e16320afc15d19d208c46a58007188a055c0088d4901ce060410c81a5049a1db47fd824b1a821e4c73f8781264105766a4806d000e311406182e91a860f0c7f4815d19720554517818b002206f46a0415d9a920ba46a183c31fd21d3440887490fbe1d1c3f283db040a352c0038c450a3e057473f8d41093e0d5490283ad09f20e1c22086291fad05761ed82051a96147c6a482e91a860f0c22780c3000e31146a38011029e05740af93911d720b8c64042e987b608146a5819b00063524036800705d232e428f82ff0022053c72e814701f62e1a17fc5990b190ba61b380c3000e31140aa8a2f05fe0ba46a042e3800e31142b782e31a96147c2cd8d1d0b1e00c47f093bc85c703942198191087e4bf43ff880d08e611b427d862d0cf2360a118c3db040b030c08ecd491a8a001c622803b023a351c1e98577086a016c61387470e9a2044118820522723502118c7e51a8a11342288d431a9e1a448cc42059a9204746a3857707a610d40038c450076016c3a7880708da0fc43a38773273a3204036800323ee141c8788205017e09447c68cb901ea2cac9d54205800e31140cb819d05c633a208ecd490006111408e847f000e311401d800307e210342038bd71a820f34295814f02ae05546748da9197107761e68193893e262a08ec003023615bc6a48007188a00ec6a083cd093e137c02d40e3800e311401d8445088e35148ac8d4280a3407465c401181c64bac0718d350022013c0038c4500a2039464085e50a6e21c411782310ded038e0038c4500a203946408537023a08bc008804f000e311402880e7197201a40728c8101c6351c064803f000614ac7f483f107ea1d2c6a28361265242b40e78d4b1a5610d41028ce903ba41bc6a78d3f0326375208ec007188a01440728c810a6e21c2028c0111a8e001c622803f00a2352408e830b1eea3fa2185c3bf05d2350a08ec051000e311401f8d471a9235141fa83d30a5501466a380c9000e311401f80511a8a3f048a44051825a00466a38007188a00fc6a08d5b0eaa3cc43b68011078e0142008cd471a82356c3aa876d1e62001c622803f002201466a48103000e3114072811c8023356c3aa876d0192127c7fd801100a10bfe0368007188a00fc7f4852b07e23a348568507031632e20fcc007188a13449ce8c80831b000c2088c7900da0d84a6f918a825b001c622812d05d213242688d4b190206449938ebf0e9a3fa2096c12d1a8e101c13f412d81920bfc6a18433000e311401f83611aea016c3b78f250e8e1d243a787e50ea6201c1d48011061632042668d4b040a33a40fc8cb9031a055462d91f500ea21c4096849d0a0e0fc411782fd16560e5c8e9951a840b) (ReplayFast.packedGroup 6 0xc243ba8cb90f0206ca039c007188a03946a680211fd21d1c3b98119284a064469f8d4b207a4baa011c03d1a9a00840078ce9032e137403994d100464baa039c03d088e3534010800f045a33a2028cd4d000e311401d803d001e33a40098d450862033c1ea805b0e9e201c0288c81032e137426881071a9615dc6a440519a9a0f540038c450076033c02d87470ee61d2c22c8021007a003c6748003264e3af40c88cb91a96114c0458c1e807b021c0078ce9007a065c6a18051078639d46a44051800e311401d8073029e004c6a28d4306b2003c674825301262f5c3cf816700a1021ea568d47019e004c6a28d43272e1fb43a7800726163112039c00f19d2000c755803c8087003c67480131a8a001c622803b019e188c02d8d410e9e201c23683f107ea3cbc5eb403d9902350c0098d45000e311401d803d00e64e5a01ec007188a00f464080e5002635146a18359087252b40218d4b06ea48cc3ba4043801e3a64674403d800e311464080131a8a350c21c803d1a82470c021903500e71fac3f68ebf0e9e4c14993403d990200f46a383f11a8601cc5eb80131a8a0824007907919d101ce640803d1a8e0fc40098d451a8610e40078ce9000e31147d28167197206240398d350076033404390791a91021e1e1805b07be1d1a039cfa5009233b4213403d87e2004c6a2800f19d2000c1fa83f317ae35040248f2f23160bb40a78cb9007a035406b403d8312001c62280e51a86003c67480131a8a00f43ba87770f024ad409782510a1a352c0cd8cd508ae353c12c825f1a6a0904695403d8312001c9938c44801f000c0078187007a351c04380d30af62f5c0398d4101220fc463c814f03621e5407c800f007a351c2bd80d3010e2f5c0398d41000602441f88c79029e012404480670356004c6a28007188a0d7c0ad839b093a154c0bb809b190200ec082409b81ea4c6a048c00f007a351c2bd80d30026351421d818700ca001c622809b1e6a1d7c7fe8f37029e054465c80f9007a01cc6a08d4701a6004c6a2800f0876061c0328007188a0d7c050809119010286001803d010e2f5c0398d4100920214117806701ea395484d80350ba20bf418681c3042e34aa04dc03d010e2f5c0398d410092019c04d8c8101c603e40738d4f04b2028469a40f9807a350ca5680131a8a0d64798803d2672351a073c35f1fe21bbc30584d90ef5038e01e808717ae01cc6a08049001e351c2bd80d3030e004c6a280030f2a200c0d88ea1029e0a1c04280d7848e34d204dc2510006026c20940a184a200f40438bd70006097c4378d2a8137001c622800f007a351c2bd80d30026351421d828708e2200c3bb937c80e700f40078d470af6004c3118d44807b01cc01e8d432386035a01ec03d0136004c6a2800f0876061c03281f91d7e032c05040d78136003c0c380131a8a032c82092b4813f10741d390f88123039478c403d8136004c6a280731a82003c21d818700ca00f46a440738136003c0398c81000e311407280131a8a10ec0c3806518dd01ce048807300263514007843b030e019406580d7197201a40ce809f1a9a038c6a484d101ce350c28383591caa053407c93a1256a15bc79883b10bd6195c38293a708f103e6034800304a202fc2258d4f04ca097c3938d3e81c7032c0098d45001e10ec0c38065000615e407184752741039e2688d4301ae32e40d580e7002635140658073001e10ec0c3806527421d7c2b787e920420fc423c40e781ea067403480070006094405f844b1a9e0964132825f1a6a34fc695830d22f23c3c8f6409f87ae0f1404f8d4881af032c0038c4500263514007843b030e01942868fbf1e4a028404dc251050641ac69a4091812232e4034809b033a004c6a2800f000e3114001803b0196016c3a387e501f2094405f8447272e350a04dc007188a320401d80cb00b645743a34091801e004c6a28007188a14348334075a1223cf46b64073800e31140a781571f4a2f5a007c0131a8a001c6228d4b00ea003c21c843d1a86353c039803b21221d1c3b984dd26fa3202039c2811a91003e03a8d4900e6353c14080731a9e003c69f818500ea35246a580131a8a01940038c45000600ec065909101221d243a6825704ba1d4c3cb8d35194a026c06b81a117ae15fc65c82411a8e05445178fbb1a81026e0038c45010e34941a3822f1fde34d2039c00f1a7e06140098d4500ca001c622826500e62f5c01f80c50122001c622807317ae03140078d3f04ca061403a8d491a96004c6a2806507863cd46a18c13099d01ce0398d4100ea352404d800307a60f0c6a38d43013b10648b6409b801e34fc1328185002635140328007188a00ec06580919e1a4242039c00f1a7e09940c280751a92004c6a28065007b0f340658f0d0079003e03a8d491a96004c6a28007188a000c0d38091089244fc695800f1a82010c24f8357079a032c01e87470e921d2c3ed87df07060fdc5eb80671d52353c6ea8cb50302060c2838cb91902053407a8af720b9003e6a581a700060244224913f1a5601d46a480131a8a01940038c450196003c1e182811a86353c26e825f26123202007c0cb000e311401d8d4b034e000c0488449227e34ac84887490ea6003c5eb815700e634cc11794b71a69003e3a4879f0e8e1e9c0038c450076069c0018449227e34ac0338fbb1f4a)))) (q (q (ReplayFast.packedGroup 6 0xcd41998f4d18923e4c3e88993042a1ecc2e2823d25c614447ea898d029e08b6299822c833b0afc12f819d057e0044347825f054a0c8414886e90b8a2e7c18c861b0fa21f54326899107fa4f3c342898884bf228c31286310c7a264c30f8990833b06744c9425d8662491a129c68724261ba4a0d89f121550946397850309163b3488c854b1db21c44a2e85d9096109362798c2a84970a548d48d8c84832c1413a423f85460c44612932d039e46440a1804b10e9024e61b8092825b065409640118dca0042118c3b9066d08b601c852a83d30c840f442258b92294a10cc19f17f1085e343908684131534a7f42058b7e12fa0fcc49529c507c633c918c83d319ec86141e18b8a196a0eec5010aca21dc2d5415f85460bbc17881cd02be488a0edcb1f28fa17940e5c2bb03874a2c38f8f26838318d47a841bd8dda0a8c17c8ef524be04340dcced529c240020d9c2e11f3d06c613e9218833b1b9c348832f147d064e37c886310d21ecc39f8154831b12348738d65171605ac9e2418b86361c6c3e586bd1eb643542ae81cb0f5106261058002830b0b4c087934483030fa434291470a8e46ac0f594e90f0e17fc9d1852882e7169480d415d854a033415e82fb1f5219642ed81e303d64b62066c0cd054a3ea40ae81df03ca088c86c90ed01de15ac01a415d819a03641528fa902ba036432c82bb250e4baa0aec5bf0d060aec3c3815d25d651e489483aa82bb16fc15280cd1f521e1c36986ef0cad033615d80cc81e749141908c850fa103761488994819b0364152815d019a2e7c06e8c2901e652c439982a50af9037606e81cf00960a947d48dd914020a940668b9f01b21cca066c15d01ba073c02582a51f520334a5081731bb1033606c82a5019a412c39940cd82ba03740e7804b01b20a947d48ca70bd61bc457a82f114b64de4170949d243a16f430688b11dd640bc6f58d91180632546e98ddd29ee334c12c80cd00be0d540c48f3282bb03740e7804b1f5250f40ae8173839e0364152815f253e1cca0afc2a5253e329a0aec0dd039e3ea4025943d054a2e7c06c82a514021cca06ec04b01b20a9485c8bdf062e07cc07780dd02ba2e7c1598279271a52c20aec0d91f523caca5940dd9ec2036615282951ef603649968247047e079c18b90950cb222c40ad8c031bce03740ae8867029e4efc1cb8d231ba50576996804b1f52077c0778035054a04f42b540dda65a0a9418b80ef03be012ca368c29058a523a06cc295045e34847bd82a51f520bec15f815b02ba02a406e80d902be0c4418b832705b20b5c0f3865911620aec1248b0902e60fc4013873d1faa397401886d30b6e16cc2e2866f240253cc0c081c1094a2c0c696850518410606a79837321ba103c25d84ed0dfa218c41a85d5138a37244e14173852a08bc7d482a51ef6348417d815d01b2057c0f386591162037418882d7057e056c15d8b0903ca077c12482d9062e02a44ce90a702e6051c43a91d482e700c490b83ef2076539a0afc2230529057657b8e5282b734847bd80e120d61d842ba4155908e0d6c83441518dda0526151915e825f0324187412d82ce4eea08ec2911211046638d90fd0fb211641a881ab2795041e083843b0886389a083ce25087a38d207ccdc3078636fa07ac9a527b22542073c2250ae9038e2478aa481af0aa473c40d58b8a4f4a063c69f2715028627f8712813f35e43928a56813b05e445380db013d026e06280c719fd024e2df82d103c207a4a1983ed00690246a738f630df5022e19390bb1521021e15d85f480e70aeca6f405b9dc21bd4877873080a336ac84a40438a9a43ca020c2910c7a19dc9bb87a10fa2084c9da8f4c807b08fc84a4023804a4392009c2f9051a0c84117829516ee498a008c3210512003e19791f2800f02b40d08ca10069000e01e800f19d2000c0088d41000e0f341e480231a91001e0098d4b0022350401e800f19d2000c00381f91d7e1d34a1180239a8e111c7c44007802235040038c451a9243840c940138022350401e8007188a132426a8d49097a0772008c007188a00f40098d450006008c0e48d4f087a01046a380cf002213242688d4b190207e407281910eea1ddc8a08dd50ea6094412c8d2b1a6a0a4c117824118da2f5a008c0110082351c6a483d3098601046a38d4907a6010c008803d06be003c67480131a8a001c001819b09aa26240dc92b902b5010e00880411a8e033c0098d45007a008c0e48d4f087a0d7c0038c4500760fc40218d4907a6016c3a7880708da15dc6a5800b2631010e6a380cf0026351421e8007188a00f40078ce900ca000c26484d11a9632040fc80e503221ddc8a094811baa094412c8d3f1a5634d48e8829304aa3b12008c0510082008c0078ce90026001c622908f1de2010c5eb8ea7002217840a7815521ba20f465c4043800e3bc4028854d0ade01046a380131a8a00f401181c91a9e10f40078ce9188a01242108fab0086053c97381670b3632e49778d4a808715bc0078ce92142010c1e991030b4e3522028c051007a001c1af8ef1076a52fc1cb4051807a008c00980071d06423c7789435072d010601e8003088e11f4001803d088e003c674841703e1008e01e800f19d2004c6a28007188a000c6a680511a8e111c0118c81013a2f5c061807307ae35240208c0f1a960fc421d819103f2) (ReplayFast.packedGroup 6 0x3ac7b2435386b210e41d84351a7e6440c25843499ae60f3c6ae4347806a487ca0543459c3a0f2471f434180da233a003c6870de6122c15181e5262a1cd42e685bf0b960d1c77883450682048c2fe80070b1a0d2417b83510cde505c865435184f23cfc0a18f16869346447d0866e868f122c98a81e50d0e0cda1a2c48b262a172c2df82a30e6a079434386f3068a048c71483b7240202eca0b919121960bda1a2c48b262a079434381e086834e3c5159208866f042c0f042af892e0abc30b8ad680430084033806b00d2134c8df88dc86673914871432d8dde181a194c3290c5618c44e24329938618f44e4430f81523dda184c0f7061e4f44801830881ef122c96680f709cd0bb66798cd709d103de07b82ec86130c2498342ed892e00c400d82ed21c10c962498e5c861f122c87084e722fe1392185c5e522bd0c2600d801f25f6049a17fcbcb079a2432176c6d30bb22a4a174c49326064ef427442e38522271216cc29114650a4e4a0894f05262532162c0ef02ca30a215cc2a31dee2bd4a5742a989162e8214dd07505160a1a149c2911dc50a1e49f81af12b90a0639d901707b109d68d38de084cb1bac15b82f91706122c765865284bf182463442538c861f4441a83c92451076e09c8b291c6e1a142dd833f0cd904b60968167036d04666128041199a3392020c0fb00821ba413a40418502519c38b804103b604644bf826501f6227c4c282910d0e094c444873f04be1ad4358897908b21a3c73b850b13ae48d4384943c84a70a04a33804104ea04644bf80fb113e0a1c34789ed12ce0754129936d12f90a1e1409467008209d407d889f1d92259c17c82a32546537a140c98500820a044c086d704ea099407d889f0cee0a44149824b21ca213c4b386b10d1e27b2020c2811302255433f86d703b6046407d9469051201044b3828721c90106a348281130204644bf80fb05f20a8c4c28041004a14bc6b0897c8527076c08c80fb050f13fc012428184ea04644bf828112f214e44c284650cf2261407d864d04ca079c14a91a928d2377a140c27501f6193444f85bd251a523406b8e2a84eb260c4c281db09da04644bf826501f61a4427f801312f6009423486d904ea25e433c8589143e0d1477f4275823225fc13a855912fa124c2ab90d284eb076c276811912fe004c37184690ec61c542c041db823225fc13280fb03b6250c29d81bb28ce06bc14089850522489c3e887d504961cfc13a8980850342dc0ea83391a2909d608c897f04ca03ec3268013130611a434886b284971b5c7f241db84ea076c4aa811912fe03ec92b896725120be44bd824b04ff13bc009427583b6255408c826501f63ba44bd8025130a1b646d387250eb1076e08c897f04ca03ec00989850522076c4bd827103ce2602138c4690cee473c8e641db83b6043c260411981f61cbc08c946726b651a208cc0130232260413a897904e21a1c4c291a9033909c64bc837b0cfa09c413280fb2226250c2a0885b19561ff439f85b707fe261213ac685008603ea08cc01304e203ec3978265130a0a4413a897b04fe25e42a686890502440c4aa867b0a020462140c0fb0a7e444c4a1427f8a7a490213ac9850522004c13880fb04ca140c0ed848b12864e1c4bc8679035909c607d872f04ca1b5c36c898112f6140c2458ef503aa0ce49c38b8116fa1c041284265930a0816324801281f726144c38647040a26041328979113e09c4434873f00262614693862f0d1e260c2df86ef01f614849b540fb930e09944bc827100262614434873f040a2604693868f04ea25fc317898309264c442be92d101f64bca13ac67910d21cfc23186b50a7213d41a491c884e33d444c34265840a26042df8689113e079c0f185210eca07ac01a896701ae38ac4c183ab03ee0bec0014205930e09947a88863106a09c4102895904ea3e0424583730baa16dc98a427592f609c4102898712b209947a888631012227c00981c712fa43bc1f24205930e09947a88863106a25e4102895508ee004a102c9790cfa09c44c382651ea2218472f8863106a227c343820512ce0bec0ea83391d92537ca29868f0b9625ec335838106c236f2102c979054609d44bd810f0aa6079410291da84eb19f441a938884e3261c1328f5110c620d444f894301d60a8c13889790cfa0c944aa911d03be0794a62898284e3519c4c3894304ca1b74138880b216214d44bf90ef12f909c633b898484cb18e44c2425f852207c2109c8372489067633b863b06f6292a009c9950026265c32382911ea2218c434886d106a1e9439f87d91ece25dc066815d265a0bec10981ef033a264433b92251c76174c4c9868f0b6e4b0a0cec013132e191c36e81e70326255a009c01312ae06744b486ed05f20a8c0f3899103ca077c25395171325067615f819d12ee0a9485e832713a631244c9419d85220c6ca4a8ee30f8a1f3c4c982151cbe40c4a0d4013852208bc33d8321052a004c4bb819d12d2525419487d10f8e4f5c094897712d20ca481483390aae4f542968509222e26320cec22f052a0a4445186ed05f20a8c0ce89930c62364432985bf045b39f4369419d852208bc14a82f916ee25dc190867b14b204743e887b30a5a1714376925f00964b8c11e8511131a14d41164013864219ec148819d12d21bb417c801324be14b4025815f064e)) (q (ReplayFast.packedGroup 6 0x1bc03e81e503be18d446b82a325b216dc00b89a080df01bc03e81e70c6a03c203ec1e71386070443687d910c2397c36e868d0c6a235c111899f21763e9c2ba83271f861a3c3378e7107c61c5c05f834b00fa06c2037c06f04de04fc31a81c110c6218441a8e5f032e049c0d380f91681069e4318809038e004a0cbc1e7138501be0f281e7045e1bd446b82a3032e01bc0038b3d10322d542a781df26762e320cbc2a30c6a07044308e5f027e079446b8007031a2c6458888191642153c0ef933b1c6e46b20c6c6dd133e005a0bfc17f0dba18d4151818d14fe1bcc24991d9200216dc0278047002e3594532418d93861b7431a82a30cfe39c42db91d882ff25840e082a302fe270c43188350c6a0c8402a90cf0cfe14c475989ac82ff21b43ec88630f6629d45a582890642491433f8327224a08da093cb5101f319dc4cf85d281e328c459393fd0646360c33c8b5881c7235c821406f939629fc09f8b4a80a71bd402980e301e203aa029c0f90cfa01544ac8053147a2954370863f0df221a439f8a7b14ce4322029c0f900aa038c0938a3500a61b7403741278b9e1b840378053063d01be2ab80eb0b9e01bc4ff93a880df14e433e85530c7e0dec27a84610df2218c43587fb105e1014978806f035649ca07cc05501d6038c4ac80f9149e28dc53093c10dc21be443188610f8e1eec093817f0aae31c4a93417f80aa256407c8a3727821b8437c923110c1049e27a86e1148624e49c093171876096c61a87ac81f303ac07186f501e3154c1ab40e392b2009407189a9252e03c45568ae9206618fc2798863106a202425086bf0ba903c64ac80e313524a5c01285cf0cfa0c7c31f824c81c7173c18f80e306fa1d0435f863f09e21bf443188350ba9038e4ac80eb00aa038c5738aa901e2467405940f189ea25645548e5910da1f64434873f0c7e29745888b130cee11a406486af13ce2b2a071c0f10c7e038a078c5cf063d038e33e84f506f61bf4431883505c9032618d9494816729745658067854a27d202ac0550cfe019c05986350382218c41a84b28167019c02a822f0dea01de17d908a80cf03ac33f86dd0c6a019c11789d1101603ac0e0886d0fb2218c41a863500aa29649149439218a0dcc0c6406780ce03ac31a86dd00aa19fc8e0914a80cf015411785cf0dea3ea48458f8105f64aac1c483911e8645ca02ac0250cfe190419086ba809315543428cb7085a02041a0403f86b613f4a1b8ef1007e1a2c1ae838d0b7e4d5ca1980f11c5653f483994bc807f012403684fd007e123c5ab9437007e0124203806d09fa123c1ad90ef1f5e3bc4003848b220e193c5ad82330ace219c906831505f64e7c6e34049807e1a347d78ef10092019c03e80550aca159c05f833724a5015601f9437083213f41ad8ef1091616b42cb81b706cd012601f868d0a9610a4744854b007e1a342148faf286e13f4003848b1d0e31f434681e1232a19c411080e2807f00fc1ad8007091601247ed8055096a032477784e91a1e139c0cd8cf10d9601dc84788450c9e4434310407780920d6c0dd405580920d6ca1b81ba8093001c17d803f00920d6c003848b00aa01dc25a93d11dda12dc0648eef06ca02cc093819702fe03e4543417fa11e05fa0cbcf63258e503c23e913f22864aca0bfc17f27b60c020bfc2330ace0c0207cc339152e03e2093c0eb05a2264419c8a9101f102ce1ad800706a901de02a835b000e50dc1aa4055807e01241ad800716da01547779437016626444fe807701d619f450240b39dde50dc5e3835b045e11e40598d0880ab01245e3803f06b6001c1178d0700aa34241fa80770167049c68283bf0166342ca7c8d02824f528c064c35f1dd9015602a8d05154211e202ac05508f20d6c00384fd286e342c9e893db028e0f0c9a08a8680ef26440758aec80ab423c23c403f800e0d6c778812705f606ec1aa8c3900922f1c02a8d0502fe341c1ac803f045e11e468480c907ea01dc3aa8f311b464ce20bfc00706b63bc4093835503760bec02480551a0a2f1c24e817f032e00c49e88b611a0608c46844197800e0d6c778812702fe0d540dd82fb009201546828bc7093a065c68182311a12499445c933729d62a1a0cbd1f71cfe02f405d93371b462a1a0bfc2fb21ce400c4d1405586b63bc40dd8007045e1344264817f00da3a34883873500aa439a0bfcc7b1a1a064461c80e5178e017c683843b02fe404406080e1258e33d468082571e3105fe6838c7b1a1a064461c8bc7007e342406483f500ee304c3aa4127a1c2069c093819709d1049e87093d106b643c4245800700923bc40d3817f024d065e1af94b482ff02ec93291f706ce33cc1aa819705f62d7461c8d091a1a2f1c656817f1a0d0d9e274948b09c9069e778804906b6001c1b381a5033606840d382fb06aa30e45e38cad1a0231ec195912e86cf3bc4878848b0976438428b87210ada3cfc229836724a219aa1b3c00721c24f4482e404986b6001c02487ab0f362144963836706d250dc1aa94a3150e0a94121831086d312d4776835f1ad2004a1b3c00705f5012600382fb1de20d6c00381bb00920d541b3932d150d0d9ea5194eb01b64042024c06727a2400c7d2804918f220b401a92c706ca0d7c009951f05a207521b0c0e108f21a34571435b821e154c9458ef106af1cc48804355a9da) (q (ReplayFast.packedGroup 6 0x18540cc8bdc80e70194006805f00f200040028bbb029a00240318be90aaa079c346842925964d4c6028073183a09cc35186e90bd6019402f8ba9011e0264774819917ba18548a8915e80e701e4032805f001a00140318be90aaa4d4c602804d801201ca018c001000a01e4006800900be01940318be9017a2eec05d8e6101fa44c478b8c050062199484b403180ca017c04b400d80120014000800d017a02ec228833d009a0f8c071400d801200140008079001a031c7d980e701e2471c7bd803081e3038c7d940319cc200c40778e9322420fba073c26d1ec1031e03c8fb3000a031c7b78f60818f01e400480c6801b1bac00280010cce0034865804d226218cc84c404d801201e4030805f1782039c5e1400d8cce01e402e9235001a1554285804d260205ea026c50b246a01e402e81950266009c0258034801b00240028001213e038c004800500f2018402f8bc117861c945da82cf17650026000807900c2017c00480a70342066c0d28bbb281a05e45d58ba31d1a2ee4204947717790026000800500f23ab43758bbb1cc244c428e802f0da615b402f8065017a115c22985c5001a22ea002c00100f2001402680f11d5a0022078c06100be018c05380bb026a2ebca0691d11849002603c806100be018c004911081cf1c945da4009800a4e9c03c814f011e002402f806301ce0c348e38bed17c64ccc2c38709178a2e946bd8bea81cf087c09c8079000a1a1407389d728d9039e0268555080e0d8490c404d8d0a01749b191ae800b0134002800100f242ec08b82231f660864073909f24321bb48a140e7a4be3d8a063c05f00c62fbc5f6872517c9025e60e80738e4a3062026c07900ca017c031822317d1003684e820317b9001603c805f00c6088c15d8be2800322ac000807900ba019402f806307d203745f493c922d62f741058bf680033ba42a4807900c2017c031800d000205e45d79353176a00140788bbb00c2017c23283eb1ee62ef2002c32b121d0006032807300f2017c0008bcf211a001404b400d804a0184031891b12fe26a449a86790636435436c9006800306ac09d807900e6124c2a4817d0a46019402f8bcf00ba018c5f482210d0e0004980801f0b960dc46394001801a0024000809900ba019402f804d03c200d4211835f0bd630341d887eb0fda3afc3a7885f1752133460b83c32121001628f805d00be0194031807917d208742b482210a924404343813b026e053c6ab800526662fdc0638c0b009e07845538423041608445ee86031835031e047800900ca017c3b58c170e122ffa04bce4300e70fb42a480790d0e04ec02e807304425102039c24f00e63a3a04ac06100ca018c493897f135239cc86a407980f2020c117808f012a025c030806500c6031c0738127020a246c493897f0cf214cc86a818b0f921ae428a410580c2019402f806301f21fe4082412780f2436a073c06100ca24d449581270a26156440d888b245e23fc15590d8818f01e4063854901ce22fc041806100c604fc1218cc6827f11a4232891081e30cac48140e7a1fe3f1a06ed25f021227da063c07900fe020c48d89350cf222ac2a480c700ba0184031897f0636435419587cb111a4b4c45d83ed0b8a037429292810aae4c3c83688fa81bb1a1c03080630442089c5b48cc325b61c6c4488024818f0174030806516d614a4293849b091a12642ab8025068e1af44bf407981ba1c7406380e7026e04ec03c807f03c219ac3388221194a160a073c0c702ce05ac041822f029e0184032805f00c6039c0a680f101f21fe409381058802240c0828918824f01840328063121e24ac082cedd21a903e603080631e7603e486a890681f3205403080650a2503c60478001012a025c0308065123624d4493897f0cf214cc0c586d916de2d9c0828b6481cf031c06e871d00fe04e40f082d0818f03742c6871d00fe020c06391670b060fac0f081d118fd031e04180c70b1a038e0a68e8d0dd64544275909f017618ca063c07900fe017409a8139018e4f84a1690ba81bb05bc8804075a79a444c342850100ea444c33a814f00c2018c248807d01ba039c07880e30cc233241e68cc481cf444c03a849101ba053c02f80e7000903c62a7872f02ce4f2c72d8e0e81bb03741cb40e7811e0024032805f01ce1984605876b182d039e047800900be018c5f5876b17cd038e047800900c201946708c330ed6336203ac075021e444c06e8685072d03762f0933080eb444c03a816b23520a54032805f00c62fdc3308be080fb017c03188df122624441908289047220c203ad11300c2017c031807d00ea153c086872f0a02038a03ad1130e5e14049d2854f0ade053c032805f01ce03740b285b50816305c03a83cd1815039e2a7817122b50376030805f177e2edc5d883cd01b9038e3d58dd080fb2ebc3308bba80eb000404a806500be01d45e7406f805200c4a578f42806f0a8c19984c713c5005e00b89cb24be012c37682f911ae0a8c037803703be329c17982ef01da00d4896836f1e163e7c38e871f00fa1cbc96580e7062e05ac127815b01c5039e9658243061a05e493380e389062fec575407d802e272c01b80070dda0a8c0ef925f05f2329ca4f82f2806f01bc00b89cb24be012c0f681d301ce225c7cf871d006d01be00b89cb05f2235c1204017802e038c0bf40178dba) (ReplayFast.packedGroup 6 0x1443190de80130014431800100123d44018806100c6000436e8da5000a1f447b386a911fd00c603180010dba001443187bd27021f141068f508013000437a80fa800b000403080630f8e0014004803121aa01cc9fa88ee80130024018c005009900260008009054a00144e98074801300143d9800121be0122002c00500121ecc02440058062002400287fb0f66000437a806500be018c0f4873111d2412420088e08063002400287b31dca00c2024c05f00c64c7c476403180be018c0188849099623b2018c05f00c607a444a4009806200140ef8049265a001c0044049854a0174087856b14b500c600086f501f61f1c018400982820002002c0090092016c00281e712450016000805b0012245c4ac88611cbe01243e3806100c61b7486a82a3120a42f41118327000a249202dc8611cbe0024024881700c2019485a807b115a016c000407b8f8e000403080630dba4354481822321760c9c002891e8093205c02e806100ca01242df807d216a022447088e50a8e1de4166827322d201ec0c08e0681131ecc02f8063263d01f63d9805f00c64c7c47140498f66017c024807d238a238a03ec0490f66017c8e2806500c2205c85a87c700c6238447290d511b601ec47688c70cee280a024c7b300be018c47581e9126d00264308e5f0092022404787b300fa23ac0328061102e42d43d9807d11ca0fc43e3806321aa236c00488c7140619e4476400980ba0022047c06500c2205c04490b50f8e023c000805d00c2018c0f381e5011624a49f690d50d1e242c9f08223054a49ea047c0610f8e000403181e70dba4354485822326fe0c9c002893681131ecc491807d03ce238a03ec05f00c60c8449e404987e2218472f87fb0f8e1ecc000805f00c619f4024807d01d623d47278ec9120a1a3c04488e3064208ea044c68704461bec455808880fb000431a87fb009219f443687d90f8e0174030806321aa2414155807d011e360c2a088d1294a04f454f831704564c02047c3210646238c45588d080fb000431a867d10c2397c43286d512424dd4190818d11c501d682988ba809b0704000404980ca017c33e90e880130b4ca528e78800b1ca46ed868f283622ea000c001000a2252000c00111320a2402f8063117e0cbc33d80f2800301d419180051186000402e806100be018c3768009051a07a414a87b50faa0d2c19382f90546332c17882ef213608fc72a400980ea0c8c461800100be018c14482350f6e1e349b388d8800b001445981e711861cbc0048049116e0c8c03e91010a9622a2024c6871186010c45240098002001446a804910360024026404991861cbc024800111a6018403290b511a2152c1a8404d80022324343800511aa012446187c91116013476482230d1e010c04840899ec6539a004c0490002234c044881b001102260308065216a001c46840098f920222002c04900020184032800511a6144c004881d11921f2c044c04d0092230c0008088800b0c8c02488c3000201840328161035e1e243c6881501f21f5c28980050113079c17c94c6800b00141a6407d80ca017c33e838110621ff4a8e4049809201840318075064614ec0b087890f1e3cec86a807d0112247c047890f012624da047c6d715f5022603e806100c6012403a81610f123cec86a873d121d01f60308063009201d40b087891e76435472f878b0ffa1e3c29d83231186000402e806500be100403c807d0e7a27ec48588ef0b7e0e4c10b407d9206024c48e40798dae36d203ac0011125012634388c30002012439e809300ea246c498867d11aa0c8c2a086d700c2019402f885b0e361ff43c7840302c60dcc1c0810121ce26a2024c6871186012403a897e80930124030806321aa1f1c3e8948480eb1cbc47c40498d0e230c02488f9126901ce030806321aa243a026c00100c2018c86a88ca80931cbc49a403180c2018c86a4001918601d4000400d851a2752004c32f00c201942898f4f26d9001619788f680030034002805f00c60a9400086ed24be0be4086815f066a002418b81f317c5002637682f924be04340af806100ca0c340048cce80033ba43758005009a00c409c8135054a0034000805d00ca017c0398167266638240df91fb2536037c115912d0092427c8d48bf680e70a9415e813900ba01cc03c816f008e38dc03e831120b24b1c044407d854a08ac775912d0d0643d47db407980ca017c0318be9061a22641978c0480e70a9415e813900ba0dbc73c8073004e2d847468c510502298c03e407382720a941b78e79008e3bac15381db1ec6427a026c005006204e409a82a5001a0174032805f00c604340f986eb271e01345f4822b10f5013608682a5027238dc1b79301054e08ac7b181db18fd00c600282a5000201746128317221a4b1c1158031021204349808e371d6d00c691c81170e421c7c02391ee801b001402e80dd28850026376805d00c2017c92f810905f20a8c5d9836f1cf23baa002c89d00022254195806100c60c7418287c70fa22962000c03100f200345dd805f00ca018c5f4800500023014805882a80030194006805f00f200040268c1c800301cc0188001000a01e40068bbb029a0024032805f18323e7460286eb1dd2023c27584971cc24d449328bcf182a15ec04a408f80ca017c5dd814d1752018c5f48c31011e0264032805f0bd6))))) (q (q (q (ReplayFast.packedGroup 6 0x136498a4033803200b4091803306be0edc2de86f3029216f43668007254d00ce37982a3016244b2016c01903a600bc015801d06be1bcc151938f005a0edc39a8f71073900b601580ab017611349bd8ca30d0a400a00fc01f0b9a00b41159486803f1bcc00f92ed18a6006c1af85c50b7e505c900402d805e00747d4835f05460edc15681fd091613648258b2b073a0be40ae948c803f3ea4151912c803300641b5801f005a00cc15192d88033012401f804505aa0a8c00c80ab076e1314a64907f276d006601f82f900c60574022944700c62bdc22a8453085e00fc16b82d500320be415f8059193a033400083d50792033c1a28d631c3e31840c8826318ed01661a4845508a6113421782bf076a005c64e80591c2a17bc70b405985fa0f3c1a28e411c72064402c8d81061a338c0748f231ef2359a02cc00104c6071410d8f3700b21d7a031c049008a3c0c1db82a300e5012601f80191c36011416b86f305460124030d18909c9012601f80191c360114a2382f9092e39e432c40458de60a8c02284d1098a0bdc03083b7017a1ce2022c019007e0be470d8045076a195a022c049076d00661519071008a0124030801903fe018ca0f40618546134465f860f283d012615186050c12548200cc061088e1204024907100c2111c022807500fa1bcc151871d0e42006405f81250ace507c7198ea50b5e185460f8c2522d2311a00cc02b003207b482b847c809341c40308447009240e405f4049807e41c40308447008a01d403e82a3015a0494a0f81fd0c1e185430b92ed11e2530463a84d50576011c02481a900f641da024c2f90546476460f80090c6a0224853814b235201246dd87251b3502266988e0280fb111c15183a7056202fc092941f03fa183c0f294c080eb01d4057906a80eb0a54022907100c20a8c03a931509b2507c0ff829880eb41c415185c90c1e507c0919440808b0184223944715ee00fc83882a3008a01d403e819f0112019401785c923b24caa044c3a71f6901f601f8061008a111ca238af700fa0aec2fe920702f61684592407d80ea00fc0308045088e511c57b82d720e20a8c7f382bb0bfa21cc01a8cbf03be274403e4075807e01841518447008a41c416b944715ee01d403d8fe7057607944e8807300f9021617c8009134e30b203ec32705f2438417f8bdb001224fc31a8c1080f7043444d81750aaa2f5203ac01b003a511c0cf932b028a15242498af31d322c942d28cba808b0114223944715ee3e74838916d081a002a032d4c10b7a07b2022d44720e20a8c0328075008a531203ac065288e17f4023803480cb111ca238af7003a45b420d82bb00ca3f4c592406583be05dc0424061814641c41518061005e006ca62406180c200fc0518f2b057641c417c82a300ca01ce2e28cbe80cb038406f80db21c2002431a865917a24b145ed90a71a61018e26c85c5262901860519071007e0a8c0fe86090c1e4bb4a6088f123b232fc16a80df01b6029c17c82bb03ca002431a80611cc205d417f8bdb0231018606f80db014e30940a3928f214e11e201fc06100c61bcc838803f288e0abc15181fd0c1e185c01a88f11cca3302031c6f320e200fca2382af0546412c26c8ef3240500fe15190e3007e0bba030cdcd00c2194c1db80b1048101866e682a30c0a182426c904a80bf50644e5405da4e242e202dc50321f5005633d81af285e0052026c04d041608446bb404d9a7636da01fc4d90c2d00c61228896802b1f4445e400980120104a7a832b006200fc4d889cd1e9a1f6400a89b921de013200ac00900820caca7a89cd1e9a1f4401f89b1002a14c412581e7138d01364d2867900b900fe018803f002900c600a800900820cac02d804d0061016e4d889c10012010402d8951025626e436c832b110200544e687310cf23b844d2405b8db2016c00a8687001201044e68c01023a19e44d24031800e00fc19c82fb037653b46804015802a26c436c89650012010419594fb006200544d8805b0a6243bc4dc401580620024020896514b21f44195804d12a200544e386d70cfe084c92e8f93139626e410a85c5059900560188551009a2314344838f03d6078c00a826702160d02018c0090082259452c87d90fa20a2419594f5134a1a0401889c700ba26c4026895101ea15049d680f30d6e116a02ec6d9205900c64d280090082259452c87d10b9e0b74018853d136100c64e3804d12a200c44b2405baa1a0134012400980ba017c342805b138e25944e6828b0c7a19dc36b82a506420024931883b10b214b491492831ca21c8c1b9868f08b2167c02386c480bf016c4e38965139a0a2c36b89a51532254402689b10a7a017a02ec05b054a42f4343832703be0794a6b94f280b7016c34182a50676273402e89cb185e0a2c31886b1109a397c8bb83272172085442787b3108d017e190926280bb273433d805b83ce2592026c9cd009a269402d89c700260a440ce405b939a01344d286790aa6231458f81e7002617944b28185150a0a54324846306424b246ef404d821e23148268feb0d0a0af417d945f1801012632c80d91b7100c64d293b31399002633f832105121f643dc8a59069608dc8938040800b032c04d8bd2800300040028863038200040028863009200c482988bb0b8a002444287d11d920c6434790bf11d9012647f80318002) (ReplayFast.packedGroup 6 0xa4462486e5001e29d4347864d0dd2011204cc09100321b6404b8759125a2afc2df80110d1e142c06b86eb0459025e53c8b5322ea1d6204ad16514ed024e10a86750d1e5062048c091003203aa048c0910dba004c00c864501262af40f381931475024e14886dd002e35f48d24091803202440008abc81230064009801703ce01569a68abf0c963d5c94a4017864602445138093144203ac0e088690e7e122419089d9144a38ec02a868f2716005a048c09501221224152809705f2274a04bc093298e122204ac0950646288a04ac323012a27ac1978c491449025604983231442122415282f90dda129c512409383ce0246191832113b1000654e8001065e0afc07586e10df23e8c3a2886d0d1e1f64048834b13ba27e4191938b1461024616c825908860cbc191900f030e03440148f4d0d3900a63e680288003025415f80eb065e02442f586e10dea2d6c51986f91f461d140fb832310c21a640da87bb030e000476982c70eee024a04ac2bf01d60cbc04885eb0dc21bd45ad8a330df20c8c6be409385420dd2048c62d1b91023e9e494188113019432b4085a44e01f63ec807880f718f412585730d6901d636b867f252101ce7d482a5265a171c5c2804b0062373a037c019054a4cb4a1892e325362c0402580bd0d425114623406b91121cfc94140638c92484202ccc07041e2f6202ac6771e8d01263269330808b16f4972861a807f0bec6c840018002075a01bc001252500ce0008f1e805b0004499402b800248f2014c0010ecd0086000875e803f000439b40198026001e01482bb005a001c01480210032007c631873b201a079c14a91a91b39007e01482f90d06196400c8021000e007c34187210e3a19d401482f9005a1bcc276873b044a16442d2925b0066429c22588b100564d5461e86cd0b6e02a413c827328c611f41d390b9041200244e88cfb142e30b2015c2f903de002434386fd23523daa00fc02100520be4003802d0de60064151801f03d6078c32b873b0b22318c71485dd1e563be47229447007e0bda00fc007004250dc01482f9003e00b427680190546195439d8c630b4a167433a8037008a00740e781d30056476485392e913a20212022c029000e00b4010801905f2195439d859d0b4a00dc0f691d718c619d40048685005a13b401482f9000e007c37e8863106a0084a1b8045002e44744ee8a0b1859011601482f9000e0084a1b801f005a13b454d89d10dfa30b4430893b2876541457e4037805200b4003802100320be432a94cb0e7500ce30e861905b61b1a016c0290042006462c82f90546196432b81eb03c6178ca6b400780520be40108019000e0aec1ec8c5908b200cc0dd8037005a53b432c81e7050e30fc83a4037a1c234c2019c0070042006401483d905f211e462c86590bc63002016c0210032346a003c02905f2008400c82a30a0a001c8ed85051f0206ec15d85b108f21cec68c85db008900a60108019090617c4014817329d500ae2d18c63201244ca014c02b006e00ac010801919be00a2015cef70056012c01080190be2120c15186f3005a00cc23c842523fa4b2a019c6f3054606e2016c241084a11e2015c02b00420064241802d0066079c840829b1b1100ce0168ef7004200642418f650c8653dc8358d8908f20a6c329842505720b82016c021003200dc014802d222a00ca01bc0210032120c2f8868318c500ce00c802109063bdc2f885a300521bb47458251036500b600c8021054600b2015c021003217c424180a9017a00ac1878c63074e11f401080190be2120c2d182a31cce00b692a8bf3005100ae05e80a9004200642418481017a02a401080190be2120c63183a708fa008400c85f10906168c7ef81bd0053196445894f6804300a400c802d0de200ac01082db0bca483a010c5bd0de20a8c8948ef705463e5c0f384af29524c342f28fa9288e4cd4010402b805a0064019802b05f21962015c04f0de20a8c7cb830b0bf201bc88f802b006900ce016803300321bc401482a311623e5c01b82db0b8a4d5201bcddd078637a45fe82bc80671bc415182f902a23a8c5cc84ab0b8e1b4a016c0370ca600b417c80a102a100b61518037005200b416f8032805b3bdc01b865320c600a400c82a300920bac16d8f971bba2ff40164049819a00dc32980290092068c16b8f6d25d5012615182bb05e900de2ef803700524d2416f81e3186e04c201bc0190bca00a4024801f1bba0f0c6f485df0de600da024c01905f23a2c6eb91b901da497a022d4ed050e01547b2403f816a080a014c6f3054600fc2ef86d3007e00a4a238f70805300a401f85df05460bdc8c280af0a4100fe1518033a2be013c019848b200100ce151800722bd00a602782a3006640bc01980290032001c02782f903da1964112402b809e00ac8b781ed0d1a467a019c5df003217949aa81ff0c32179c019806b00da02c481d40338bbe1482014c2a300521bc482582f1288e07f437882a303b200cc12090dc80672be40374029854600a4871402d878637a2014c2a31e0a1bcc179401f8c6a2d7a00cc033005a006437982a30052007ca23912c803f00641af82a30de6007c0168033007e0edc01482f705e2183c4788131186e457a014c01f0de60a8c014803f817a3c0c1da8bac80530d7c976801b00520a8c1db85bd21ba001c03240338066)) (q (ReplayFast.packedGroup 6 0x7400393310c4a010a003c0070022006455e800d14e60c643ea873f00262d0c0318b4c801b001c008806b169a007400a93cd000e004459686d90522006455e86e5001a009401b831b023a1f14049800e8023003400c801d03ce193400888e70c3d004600e80170032003432686e900221a3c0224017803225b2006c01912da005c010800d03ce29d2006c01d002e00845a8801506420c643ea86830e7e444c0068063002500861978c49136d005e00c8007157a005c5a5400780260084003896c80430084190805f00e2008c027801d065e1b9436b8015001e43949108443029e01547748b9a80ab0c841a587d10f6647143ea873f106a18f403d92291ed20f240974021802a008c02f801d14ee297c31e80131dd253745388020804700542aa805f009e007436b8685222639dc038805506423ba40114055803a0154347805f00e20afc2e78a770d2229d437485c5283242ac10a93c90f8a51bc523870700dd015602f804f0022015453b405f936e007400a93cd00be19dc36b801500d60a4408e80550d1e23cc009863b15a209c44bf406b803a3ba400a405f802a0074774801d002a4f34012405580d63b22010c2910cfa0cbc37284632126308c76d884f10b21a5c34a88350ff61f641bb9237080a0d3c1f08187018a1fa401040538c86004a027c67f0cee29da006cb45001a2d1a01bc01500ce2b6a00ec04f003a191c01b80191ea2218c43487b30e7e014c0f381551475014e0278291003a191c7a8886d0fb2218472f86dd065e3b249179295069e1a5434b8717030e454c2bd805e809f00dc00c801d03ce29dc1908055002500de00c801d002a00dc5a68abf0c821b8437c886310c221b43e38e5f0f761f64764922f0632110c53b806715ba467472787b1270100de148801d009e18e400c804f00f2007433b80150dba39ac34788f3003a014c36e86f910da1f647b386771cd61a5c4308e5f22a610dc2b78959151a2b34197922f08ce0d3c0c3803680f3007436e86f910c6256403c8a3b15560c841fe4079803a014c36e86771cd61a5c37c886d0fb2218472f9153086e15bc197922f069e061c02fc0d3006d013e00c801d157a4fd443687d9009e49bc94a404f957a00749fa886d0fb2013c0648ada809f019c00a401d803a00540278b491dca4aea027c05f14f2020456f831d009e2d3c00e8b1d0cfa1b5c5a992a9051601e475a90fd0f720fec11e408180be007402780150102158c5994081809e2d3c02f8a79003a2c7433e86d70a7a4a94930405f80be4dcc02f81df03ca0a940278b4f16a64ebca8b89ca80bf02044e581df03ca017c151951680bf2b040278b4f003a2c740418b33070219f4043883300bd021e56f8331053a1b940f281df0102272c4978e5f0f761ca4164868f03de0ecca8b408386b60052040c01506b62b7c00e8b1d009e2d3c33e862b223a20e436b92bb255d013e0f38b5314f2007458e801308c600648ba86491ed100765a9801d169e013c7db808102ba2b7a040c01d169e079c17e8765009e3edc49780d703d6078c044404f803a2d3c00a8013071624bc986800705f5007633b801d106a004c31d82e7002618ec00e88350cee005402785d680bf4aa42eb404f86fa3e04599401da552213c33b8015003a013c3468d1708b21abc02f821d010e0d0a027ca79003a213c33b85cf002a1554834828b0d6a1164342805f1fc23bac2cf401d803a2b7c1b98099042a013c53c831d245249fc725404f813208544278081003a2b7c33b801504aa19a4110809b0d22272c00a825507ce020c1b98555125e013c9d585d710663cec0508ac1053a0cc4183812913be05ea050c6f1272a4b8c07e817a8137026400a8221109e020412a866907ce007456f8885125e0974560804f0b8102664278677002a026453c80830d1a093c13e805f0d610266427868500be4a12040c3730cee116473f86af070a1a3c00589ca80bf1a3c348805e803b026438e8015109e19dc2aa809b003a006c4eb91d70102226c0278459014a04d421586af1e5a1a3c348822900bd026e04c871d002a213c2e7892f013629e444b8b29243e0c5c09c82cb2955026e04c871d0cee24bc00a808304464864594827d243e1ac486c868f0ca102669d38014812f118c009409586fa004a048c68f01a9005e1978c491699005604880090026005400b86430c922d32046c4ff286e09947784017802e005400c8043002501c6148934c808726d44b6895b136e0c6419782531ed1005e00c8013002a005c4da894912da1b5c321832f136e19dc1488881035a26cc88a899a802b079c048801500e228440218a0e80e3005400c8013012201c40218a7922ea2c74324950080e30a5453b8b1b144a2afc9a6809500e20cbc046929080870a4400a82950032004c00b86490086025c19789eb14762aac5578071035a02360468b62812f3d3462487d50e7e43ac8498b188087004c326804908f22c5c6d940158122005402191571c7a2872021c0150a5a1a248798e630049005614a8019012200540218a85012e0bec5bb40438d120a540098043013229dc5348c49071e1fbc53a40998132398c5984099851219243ac8c4916f62ddc326870b06ba2cba021c0191cc63f4200ac6890032024436c809701320cbc55f89eb147600540218aba8133024400c86d9012e005c04c8a771476) (q (ReplayFast.packedGroup 6 0x176c329405d8052017432940618d9a12b490e405d80020a94385932d00961bfc38285e30bb61c8c36984a9243900a61528019062600a202dc325221900a600082a500521c040fc80690e0e3ea4185805b0e42033c00e86db00c21b3424b8e790ca601e402e83b51cee4c8c335405d800200a4152870100d20c2c02d80cf003a01840fc8fa9092e39e432986db0e42017403990aa80bb00047d482a500521c040fc80690616016c067801d00c2125c6e582951cf2194c29680170a9a06ec03f94f11a3e46a4a44821500ba035a030c1f900c1033e0008721054a00a438081f90e0e006406d80dd0a9a033c90a8c2505da0c940a940dd88f24f6c744910d064a139206dc001222639dc23c405b800200a415d82a50e0207e43838fa90e46178c32995151c561b4c6e5805b01b6077406e93a71f8a3d5206ec00100f20a947158723003251e403f905b0cbe49d469740db8d0a11e202dc0011f520a94014870103f21c1c39185e30ca654547158dcb000200a403482a50e020c2c02d405d9cda0a1a02dc24900b602c404d91a91b3d016e8d48da1016e36c2014c0db00b600049968029054a3ea43298e950dd2171c185405b81b6016c00c947900063864105805c81b70064a3c81e70bca0a548d48e1900bb02c46c3405b803240fc02e4023800200640118ee900b606ea06cc4b50615035e000801928f21ba406b8189054a00641898fa901b2077c8d440d980021c2ca8a94c103ca46a206bc001054a33d4385806919fa0c2c0588cf881ab09dc05e80b901520ad463485c513de1bbc6358672800f1a1400385c5001619c434782151bf5034e2ab85590085033605980cc8177536418940ad90a60a2c5b883f916e901fe152807e811b338c71f850d1c7101a6034800080ff2f7c9f1831680db066c049406980d213fc00c86eb00fe0aa4245806d06be02ec741406d80d2034c8ee871f0ca63c9a034c4ff00321bac03f82a909160cb41da806923ba1c7c7808f27056e3aea034c4ff00321bac03f82a9076a122c085811101a612dc9fc806900da02b48ca84e51f923b640468cde80ff1bac27f80192516070c870924d0e4201fc07b80d50392393485540d589fe493487081c301a61bac00c830881a713fc06981c30bca4382069c6eb09fe0064245811102160aa47a08e9e817702ec3ce9368812f081404b86b48063475c01840d1806a08aca55867108a24c8a02fc05f06f1033e9638f63090103360628de680270e9400940c7877a004a062c3c1002502fe1e18012816f0f24009405780ae004a05ac3d5002502ce1e2801281630f3400940a587a2004a051c637002502861bf8012813f0f3c009409d88d2004a04dc3d3002502661eb80128127141c2b6408f8a0e3982003c3e9000d022e28c80068113158400340878286001a041c13d000d02062a4800680ff1514003407b8a86001a03cc493000d01de8b089aa80e70db41744071986e187a037c31b1dc501ae2de807280530d8c0144011802231a2033c7210139018e4e7839680bf173c9c240558db22b2453f8b2706420cbc86b400986f6004a000c0010011013e34385c5043a4cbc350827a808b17149e482010d424d72021cb97000d00fe7108439020d00de1a68f9b26861f3a014c4af294d008e152932d058a4d2a010c29124d63d3200ec3d90025000600c8000802f151c00340018026000400e801700461bd432b8029186e07ac0f18b890042079c14a86f5052200da014cc3703d6078c5c480210bd6079c14a86f50bca2c7c36e86f910c221b472f87d9006e0a0c144828f148227849178ec9201e110c34e8187005100de2f282fb1b11008e00e8017000230dc0f386f50dba1be443188610f8e397c01181e31f6e0e54341935f1cf20a549608037051200fa01bcfb70d0616fc520922f1d92155c347938d042a4f249678e4f2a062a0c526809f02423d24886402380021bd40f3829505f62e7200ec64b0025005e00b814100021bd4011801d006e195a00ec1eb0d06004c7db801d200a318c925403780020044011814103c607ac3418c3700261794010803718c617c201bc001186e07ac0f18011004217940a0800c8047000400b814103c607ac61b86f5002611e400e8b890bca195c24180218d061804a13401d80263edc8028dd6802f00040f38c370dba1be4431880902820a5400b801d14da364200ec6f50002079c61b814100421b7437c88631012005c9dc815d0df221b43ec8a8b14da0d2a00bc6f503ce07aca748021002613cc00e8181002d0086986876502ba4a3200ec5bf016e195c6468006802f128c00340018002256437a865901d6004c31f8f5110c620d400b810f05f6514c9f792030cfa2a246e340178026000431f8f5110da1f64431880912b21bd432c80eb003a00841be81c7000e510c19c801680432aa45898319019202ca00ec63f1ea2218c41a867d06f6175a00bc397151237d200ac6772a1d000600a86f51162005c343808b003a00042a991a7021e41ec13a84c10042169c39840218d0e44840be93d100fe20b471b931d0cd500760338000802f005c000c00112e1005e37a8077002b005437a8013262643344308e5f12e23b24000832106361a3c4af88f301f500560099313219a21b43ec8aff05c60d2a008c6831dfa023a007c20f1bb900362418012800f004400c800d0026) (ReplayFast.packedGroup 6 0x444c0004061a1e6000202ec70d0001016e383800080af1cbc00040558e020002029c6eb000101463748000809b193400040458e160002021c709000100260048a1a802b0054002804b0032010c02681d50002000c6fe8d970e160112026c04b003201346cb8211041638046a9825f017e37da021c005009600642b7802504fa010c0268b7f008209fc4b5831b1cf61b9403787c523e619d404889ac809b00640ea4043800a012c00c8051009a00640ea80010dd6006470080b3008637dc26294cc80a30004001870b009b07546fe4043803207540218d528097006400f4049803251e2022c2111c01010e1078e00807f0aec00140158032001400f803f151e000400180151bfa1c2c7008205137d005604c80b1017e0054700403f8002006400f8005266214040ea8dfd016202fc00acdef228a37da008c679012d002600480250a6a00f2004c0090022005400c8ab4806f00dc39686a50b09005659f8323065e3d343ea873f0fa21f1c96b8015135200f400284b915a9005614880d3161e08140f84011803200041918005003e2a2c4d78291040a3d343e887d5102e1cfc00a804900221a0c2df804308b2463c35a8f691a6e19e401f81f71359010e000803d0a021baca6d8c4f07b6441c96a944b003a1b4c991840f090a143c2d5401593520b040dd809d1a26477c67b4009800200544d4800905f21b5c19189af0cee0a44872896a807f000400482f90e5e28e47348aa8807b000428086eb0e5e01ec03c80891961005600081af0dae0c8c00182f9007a2ae46f292790aae156400a403d835e0c8c042401580860052018c21118ad00be10280531389008e000820723e21b34718400f816a003a00dc0c71c59005e00b801b016a027c706850d19b5006e05a809f1c25005e66e80b70119003e05b80c51c15000e00c801f001e01a400d8dbd0006370405a80c51b8e45146df4003802e41ac00f8017001e51c464d80028037006c00f800f002e031c05b809f1b7e37046e3906b0c1206246c2401b803e003c00b82070006008c6de80b70035008e007801f004636fc0348e851b8202d48a28dc68047005c1038003003e003c062801b9b8241aca384017802e02e400d8339265a0a9488680870096020c0348112802f006c05e80a9001e002400b800304d236141088c691b8e18242408dbf018a370200bc001017a02a400780091b5a51c42408023052a37046e1899d002e1c1474d402b83ee31244ba4023817a02a400780090902026c6e0401b801e007c011801b0056000c1348d8518d207ec02291a880570024034802503de07dc015800f16fa00242ac89bf0eb2013c4ae402b8ab226f2011c0b9017a0024049800f0045006e05c80bd0012024c007801b004737141358f091b1d007e0028338803715644b7400f803200140ea400d801a031c0588df8801b37c405f8dec8013337c00040058052000400482a500320c4c0a78005001a51e49758bf505764cc400780b3190e015c0628d7300360e849a5401b91fa039414b8ce6801f00040068009003251e497582bb11fa4cc41528313001e006c673820f029e008c072937d0eea1e7c01d810280370a9400c933f2695003e000800d00120064a3c92eb057623f499886eb054a0c4c77480051f52029c05580c1258e327c88692b70e1204e40418261274e024c27586c9092a501473c8dcb236e11e401f800f0046063c07282c3003d003e051805300aa2cf2004c0010dd600041528009001a4cc400c8313000a51e400784eb267a44342c6801b005300a414a401b8376339c47e8bf520ea0814065801b00464df43be87770fda00ac1a981f503064ad2015c20b1b5d008e1058c8e8037321c69e8d6f03064df414287772569003e00082a50012003499693310376072c0128019000a51e47d486c9092e125403c805b1b9639e403f8f7b1dd6339c5e890751fc60a1c8a694890d2202b2004c001000a003400c947905761c3c3978003001e4bac8ef80cc800b000415280230dd63c2c006933100d200647d482bb0036372c73c8e6f000a0ed4015907f098a3abc0178031269604b419f859f0002003414a933100d20064a3c804d256e46a44ce90a515fe00246cf403180023ea415280230dd63c2c15d801b1b9600340028e79005641fc26282951d5e01e4305933100d2009400c94792352347ca788ce7006201fca448de3050d00c638f871d023e482c8eb8eeb03b60342017d01b242a120423c93c300b500ae006801928f21714967400580020a943758f0b1f52006c73c8dcb001a4cc400c831328f20edc05e842f1ec647ec7cc82b323523bac1948d3d1b36323c67380050055006e0008023057600349988069004a1bac1528019062651e424b80ff010e04e40dd801b0156114c7b183b500a2139467392b709da3f8c83a917d013a324a00dc0010dd600bc1528f0b1f52006c71785c5076d00a600c803c80470004006801928f20a947d4932d0dd61c4c78584c51de603bc8868f7b25d5003600082a500521c2c996804b0dfe03647d4801900ba008c03086d30c0a171c035800d13ca318c90a910c8047000402e864d00521c2c152932d0dfe03640118705003251e47d48b850da6033c3918031253642e413c8cbf1f15017600080290e164cb43828fa900ba01cca4d80cf809605b47674073800200a415286ff0da6)))) (q (q (ReplayFast.packedGroup 5 0x752015c069007e00c47dc8295045e006481f802f0652315c6ac802b007600a4123916b135a27244b989c3008201646bf867701920c6c0618c411eb900be01f8031052a08bc00c903f0002091c02c802f18ae326468a80391a4a055c0ac402f80623ee40174031800a00640ea8339256d000e0018c9a805b0064048402380020064634401f88f2017200ec03f0062313200dc085011d005e03480248027004c348801912e9004e0098321065e0a241a587d30f46028c72440138d22004c00b800527b9005e348868f00260c6c191894f11e60102009c0170c56004c0fb832f057e17ac634804b1ab1005e00b86911389005e34881e712c5004e19782bf0bd61a3c00781f70026007c5c48ceb1aaa441c05f8d5080271a444e2801703ee0cbc00982c70dae16e400d82a103ee189419786990d361b8c00e85f710861f641a5802d0699007608a800f074613a42ab8de5005a4882009c6d70b72005c00d82a1053e07dc312832f0d321a6c37187bd0f821d0c3df8835108222343e992ad245e0d2c1a6828f030e004c01980a10ba9006e371885d0f7a3b4a00bc017001e0cbc37184850d8607dc7698ee70f82155c42094292559000e06a8002802f01540014015856e000a007c0450005002e0218002800301a4000800b01360052000c003002e0004022800b009a003c1cb801d0c12357c99280030002003c0268397008a002c00e8609052a3a4c8c98d211a52013a00bc001009a017c007c00f037615343428060801f000c000805b274d002e034800301be000474c804500a2002c8b6800e8017005c2238e4700f2000c0008295009a01148d4800b0032001400f807b01623662005d1a900020a5406f80170c020064002801f0036046c005401b83aa364a00bc00300023a640228051001f00647e740018006000401185a51f96010c9d392668003015c03781bb000215540408169003652ec0078e4d002d000600c800300460014000805700863f841cb8070810f0ad400140718672075402ec05d016e027c700405d9bde02d46fa4057803201c2011c01900460794196802300a2017402b81bb0b8a077c48092ff2981008e00c805100ba015c0438e47061e112c22380230c39021e00c805100ba0a5402b8087000a46a404a81d51b3602946cb40959b6202d46db406d9e9a253a00dd1fb00d9003e001801d008a003c00d4091834602ec19c408d80ae16ba043d2c72105021607e8ede8107016c001401b8106027c00d40839c2a02cc702407f867201fc7088def151609fc547407f867201ec0588dfc80f72a2c04a8a90800313fc0004079a22a0002039d3cb000101be998800080d7) (ReplayFast.packedGroup 4 0x35ac4a74013804a000c0078019000a11e44ce80388013000c0078053000a153c0358aa3011a4f6c033801b0111001e00580010096001400c80032a12003c026832d0062001c01580290aaa00cc9ee8675001a0ed40048013011a107403b8015004d002600b91a91cf5001e00c800500165424001804d0012395c4e2804112ea253c14e86e50a7e01d44b1800700f20c0c4df400b93920064051800b12e900e6034807e801301a4004403580d2017a019c06900c500c60348a808027004ca15402f80263f7a016c06915f900ae00988cc8053004c73b402580d20e5a011c0691359007e0348998803b01a44b540138106000a005c01303ee0cbc7648f13110e1b0441f400380d200640058cf3005a30940ea8003256e00fc14a8fb9048e01bc012911b02ea2f24a33894f00da01f44a54003801600649e491950005002e0148019010e00fc7838c6919360734028806f015e02f400e8047003e4a8ca6080350d8e183c43980932762022c0059008803f011c00c8c9b015e0734634808700c900760348019005201240ea8339005601bc0128023003a010400f91a919122de467b8bf101ca00ec0ab81030eda504c3aa87e0803f01a400c804903aa0ce40158c6900de014404393c9049e079c3468c51003d00ae00c8f5280530064018802b0052)) (q (ReplayFast.packedGroup 3 0x1c1488019137a27544b7400b801214fc003800500820c6c7a687d7105e09fc04e8fdc8003001c002804106363d343eb882f0f9e397c0018001009a002c00786750e2a19dc68f800d005201e40698f65006d003e00280410636001c14880090db2000c00786251cf60084296801708b201ca006c0070cee347c03c89ba80170014020831b000e000c0078625009600d485180250042026c6f84009800a01040038019003a0a4418d80c918921b943e291f30faa008c10a868f0e7e171489d8011003d001e003800b0002012c002801900065424007804d0062009400683b50bf6004c0048e57005a00f402089752146) (q (ReplayFast.packedGroup 1 0x1cfc0088001000631244d04003800e000c0008653000a010418d829100121b6400c802f052614fc3ac800b001a01e44b089d512a5003600280410636) (ReplayFast.packedGroup 0 0x19000a07540028041000e0a4418d8f4d0faa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33042 : (runProg 6 (evenMask 217) (s33042,get4 s33042 0) p33042).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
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
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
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
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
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
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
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
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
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
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h20 h28 h32 h63 h64 h76 h82 h84 h90 h94 h96 h100 h107 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have good : Claims4 f s33042 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z964 u84 84),(R Z4996 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1948,(R Z6996 u28 28),Z1948,Z1948⟩,⟨Z2645,Z7789,Z2645,Z2645⟩⟩,⟨⟨Z291,Z3880,Z291,Z291⟩,⟨(R u32 Z1184 32),(R Z5300 u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z7217 u28 28),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R u62 Z2792 62)⟩,⟨⟨Z440,(R Z4376 u100 100),Z440,Z440⟩,⟨(R Z1469 u61 61),(R (R Z5695 u100 100) u120 120),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u107 Z2274 107),(R Z7444 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3106⟩,⟨⟨(R u7 Z707 7),(R (R Z4820 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,Z6593,Z1729,Z1729⟩,⟨(R Z2475 u64 64),Z7680,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3752,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1056 117),Z5030,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1969,Z7032,Z1969,Z1969⟩,⟨Z2664,Z7818,Z2664,Z2664⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R (R Z4002 u12 12) u76 76) u100 100),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u57 Z1251 57),(R Z5448 u100 100),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2157,Z7270,Z2157,Z2157⟩,(R u117 Z2864 117)⟩,⟨⟨(R u107 Z532 107),Z4559,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5733,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2339,Z7470,Z2339,Z2339⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z746 71),(R (R Z4854 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1764 u100 100),Z6900,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2495,Z7708,Z2495,Z2495⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3789,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,(R Z5219 u120 120),Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z7078,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u20 Z2681 20),Z7848,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z334,(R (R Z4042 u12 12) u76 76),Z334,Z334⟩,⟨Z1352,Z5486,Z1352,Z1352⟩,⟨(R Z2188 u122 122),Z7329,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u57 Z2946 57)⟩,⟨⟨Z641,(R (R Z4736 u12 12) u76 76),Z641,Z641⟩,⟨(R Z1605 u127 127),(R Z5780 u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 Z2368 62),(R Z7589 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3337⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z4887 u12 12) u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u4 Z1825 4),Z6929,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 Z2541 121),(R Z7736 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3858,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),Z5261,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2041,Z7150,Z2041,Z2041⟩,(R u117 Z2755 117)⟩,⟨⟨(R u71 Z370 71),Z4211,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1378,Z5566,Z1378,Z1378⟩,⟨(R u107 Z2236 107),Z7384,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u57 Z3022 57)⟩,⟨⟨Z676,(R (R Z4779 u12 12) u76 76),Z676,Z676⟩,⟨(R u65 Z1692 65),Z6029,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2428 107),Z7609,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3385⟩,⟨⟨(R u82 Z897 82),(R Z4934 u120 120),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R Z1897 u53 53),Z6971,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2598,(R Z7754 u28 28),Z2598,Z2598⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3708,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,Z5005,Z969,Z969⟩,⟨Z1952,Z7009,Z1952,Z1952⟩,⟨Z2649,Z7800,Z2649,Z2649⟩⟩,⟨⟨Z296,Z3884,Z296,Z296⟩,⟨(R u32 (R u20 Z1193 20) 32),Z5420,(R u32 (R u20 Z1193 20) 32),(R u32 (R u20 Z1193 20) 32)⟩,⟨(R u57 Z2093 57),Z7239,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u90 Z472 90),Z4392,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1484,(R (R Z5705 u100 100) u120 120),Z1484,Z1484⟩,⟨Z2299,(R Z7448 u28 28),Z2299,Z2299⟩,Z3116⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4838 u12 12) u76 76) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,Z6888,Z1743,Z1743⟩,⟨(R Z2480 u64 64),(R Z7690 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3757,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1064 117),Z5036,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1974,Z7056,Z1974,Z1974⟩,⟨Z2668,Z7823,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4011 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5454,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2163,Z7294,Z2163,Z2163⟩,Z2885⟩,⟨⟨Z599,Z4627,Z599,Z599⟩,⟨(R u32 Z1554 32),(R Z5740 u120 120),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2346 u125 125),Z7486,(R Z2346 u125 125),(R Z2346 u125 125)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z754,(R (R Z4861 u12 12) u76 76),Z754,Z754⟩,⟨(R (R Z1787 u3 3) u43 43),Z6911,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨Z2500,Z7714,Z2500,Z2500⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z1115 82),Z5228,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u71 Z2012 71),Z7102,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u20 Z2685 20)⟩,⟨⟨(R u7 Z338 7),Z4063,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1363 u28 28),Z5494,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2220 107),Z7339,(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u121 Z2956 121)⟩,⟨⟨Z649,(R (R Z4743 u12 12) u76 76),Z649,Z649⟩,⟨(R u32 Z1620 32),Z5821,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u126 Z2384 126),(R Z7593 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3352⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4895 u12 12) u76 76) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u4 Z1831 4),Z6937,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 Z2548 121),(R Z7741 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3595⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3862,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),Z5269,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2047,Z7156,Z2047,Z2047⟩,(R u117 Z2764 117)⟩,⟨⟨(R u1 Z398 1),Z4227,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1386,(R Z5656 u100 100),Z1386,Z1386⟩,⟨(R u107 Z2240 107),(R Z7413 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u121 Z3046 121)⟩,⟨⟨Z682,(R (R (R Z4801 u12 12) u76 76) u100 100),Z682,Z682⟩,⟨(R u65 Z1700 65),Z6245,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2438 107),Z7614,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3412⟩,⟨⟨(R u82 Z909 82),Z4956,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u117 Z1905 117),Z6976,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2607 u122 122),(R Z7764 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3729,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 (R u4 Z989 4) 20),Z5010,(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨Z1957,Z7018,Z1957,Z1957⟩,⟨Z2656,Z7808,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z3974 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u32 (R u20 Z1200 20) 32),Z5425,(R u32 (R u20 Z1200 20) 32),(R u32 (R u20 Z1200 20) 32)⟩,⟨(R u121 Z2119 121),(R Z7249 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u63 Z2830 63)⟩,⟨⟨(R u90 Z486 90),(R Z4471 u100 100),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5712,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2318 u61 61),Z7454,(R Z2318 u61 61),(R Z2318 u61 61)⟩,(R Z3120 u122 122)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4843 u12 12) u76 76) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1756,Z6892,Z1756,Z1756⟩,⟨Z2485,(R Z7695 u28 28),Z2485,Z2485⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,Z5042,Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z7061,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u20 Z2673 20),Z7828,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4022 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),Z5465,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2173,Z7299,Z2173,Z2173⟩,(R Z2900 u64 64)⟩,⟨⟨Z625,Z4651,Z625,Z625⟩,⟨(R u63 Z1566 63),(R Z5765 u120 120),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u62 Z2354 62),Z7572,(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨(R Z780 u12 12),(R (R Z4866 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1791 u3 3) u43 43),Z6921,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2504,Z7723,Z2504,Z2504⟩,Z3525⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3828,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1129,(R Z5248 u100 100),Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z7126,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z2714 u84 84) u120 120)⟩,⟨⟨(R u7 Z342 7),Z4083,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1369,Z5543,Z1369,Z1369⟩,⟨(R u107 Z2224 107),(R Z7359 u28 28),(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R u121 Z2963 121)⟩,⟨⟨Z653,(R (R Z4749 u12 12) u76 76),Z653,Z653⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z5829 u120 120),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨(R u126 Z2391 126),Z7598,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3372⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z4923,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1835,Z6942,Z1835,Z1835⟩,⟨Z2581,(R Z7745 u28 28),Z2581,Z2581⟩,Z3615⟩⟩,⟨⟨⟨Z267,Z3868,Z267,Z267⟩,⟨(R u71 Z1169 71),Z5285,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2054,Z7170,Z2054,Z2054⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨(R u65 Z421 65),Z4316,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1390,(R Z5666 u100 100),Z1390,Z1390⟩,⟨Z2254,Z7421,Z2254,Z2254⟩,(R u121 Z3059 121)⟩,⟨⟨Z689,(R (R Z4807 u12 12) u76 76),Z689,Z689⟩,⟨Z1706,Z6405,Z1706,Z1706⟩,⟨Z2455,Z7623,Z2455,Z2455⟩,Z3420⟩,⟨⟨(R u20 Z919 20),Z4968,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1924,Z6983,Z1924,Z1924⟩,⟨Z2623,Z7772,Z2623,Z2623⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1046 u53 53),Z5016,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1963,Z7024,Z1963,Z1963⟩,⟨Z2660,Z7812,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z3991 u12 12) u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5443 u100 100),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R u121 Z2126 121),Z7263,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u63 Z2842 63)⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u43 43),Z4523,(R (R (R Z515 u3 3) u12 12) u43 43),(R (R (R Z515 u3 3) u12 12) u43 43)⟩,⟨(R Z1499 u125 125),Z5727,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2325,Z7463,Z2325,Z2325⟩,(R u62 Z3193 62)⟩,⟨⟨(R u71 Z739 71),(R (R Z4849 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1760 u100 100),Z6896,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2489,Z7701,Z2489,Z2489⟩,Z3475⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3780,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1100,Z5212,Z1100,Z1100⟩,⟨(R u7 Z1990 7),(R Z7072 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2677,Z7835,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4030 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5470 u120 120),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R Z2183 u122 122),(R Z7322 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u57 Z2936 57)⟩,⟨⟨Z631,(R Z4684 u120 120),Z631,Z631⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5771 u120 120),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u62 Z2362 62),Z7581,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3326⟩,⟨⟨(R Z806 u76 76),(R (R Z4881 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1819,Z6925,Z1819,Z1819⟩,⟨(R u57 Z2509 57),Z7730,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3534⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),Z3832,(R u20 (R u4 Z160 4) 20),(R u20 (R u4 Z160 4) 20)⟩,⟨(R u7 Z1139 7),(R Z5253 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z7145,Z2030,Z2030⟩,(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨⟨(R u71 Z363 71),(R Z4111 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1374,Z5559,Z1374,Z1374⟩,⟨(R u107 Z2230 107),Z7371,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z666,(R (R Z4774 u12 12) u76 76),Z666,Z666⟩,⟨(R u1 Z1672 1),(R Z5854 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2404 63),Z7603,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3378⟩,⟨⟨(R u65 Z853 65),Z4929,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1839,Z6962,Z1839,Z1839⟩,⟨Z2589,(R Z7750 u28 28),Z2589,Z2589⟩,Z3619⟩⟩,⟨⟨⟨Z287,Z3876,Z287,Z287⟩,⟨(R u71 Z1175 71),Z5290,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2077 u100 100) u120 120),Z7185,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,(R u62 Z2786 62)⟩,⟨⟨(R u65 Z428 65),Z4340,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1424 90),(R (R Z5684 u100 100) u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2266 u12 12) u43 43),Z7436,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R Z702 u94 94),(R (R Z4815 u12 12) u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1723,Z6497,Z1723,Z1723⟩,⟨Z2461,Z7630,Z2461,Z2461⟩,Z3427⟩,⟨⟨(R Z943 u3 3),Z4973,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1935,Z6990,Z1935,Z1935⟩,⟨Z2640,Z7778,Z2640,Z2640⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),(R Z4997 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1949,(R Z6999 u28 28),Z1949,Z1949⟩,⟨Z2646,Z7792,Z2646,Z2646⟩⟩,⟨⟨Z293,Z3881,Z293,Z293⟩,⟨(R u32 (R u20 Z1187 20) 32),(R Z5304 u120 120),(R u32 (R u20 Z1187 20) 32),(R u32 (R u20 Z1187 20) 32)⟩,⟨(R (R Z2082 u100 100) u120 120),Z7220,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4379,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1470 u61 61),(R Z5696 u100 100),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2280,(R Z7445 u28 28),Z2280,Z2280⟩,Z3107⟩,⟨⟨(R u7 Z710 7),(R (R Z4821 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1734,Z6884,Z1734,Z1734⟩,⟨(R Z2477 u64 64),Z7683,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3753,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1058 117),Z5031,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1971,Z7037,Z1971,Z1971⟩,⟨Z2665,Z7819,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4004 u12 12) u76 76) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5449 u100 100),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2159,Z7275,Z2159,Z2159⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u107 Z535 107),Z4567,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u62 (R u32 Z1516 32) 62),(R Z5735 u120 120),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R Z2342 u125 125),Z7472,(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4856 u12 12) u76 76) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,Z6901,Z1765,Z1765⟩,⟨Z2497,Z7709,Z2497,Z2497⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3792,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1108 82),Z5224,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u7 Z1997 7),Z7096,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u20 Z2682 20),Z7849,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R Z4043 u12 12) u76 76),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1358,Z5488,Z1358,Z1358⟩,⟨(R u107 Z2216 107),Z7334,(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u57 Z2947 57)⟩,⟨⟨Z644,(R (R Z4737 u12 12) u76 76),Z644,Z644⟩,⟨(R u32 Z1608 32),Z5817,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u126 Z2377 126),(R Z7590 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3339⟩,⟨⟨Z811,(R (R Z4889 u12 12) u76 76),Z811,Z811⟩,⟨(R u4 Z1827 4),Z6931,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 Z2542 121),(R Z7737 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3859,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),Z5262,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2042,Z7153,Z2042,Z2042⟩,(R u117 Z2757 117)⟩,⟨⟨Z387,Z4215,Z387,Z387⟩,⟨Z1379,(R Z5569 u120 120),Z1379,Z1379⟩,⟨(R u107 Z2237 107),Z7390,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z677,(R (R (R Z4781 u12 12) u76 76) u120 120),Z677,Z677⟩,⟨(R u65 Z1694 65),Z6057,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2429,Z7610,Z2429,Z2429⟩,Z3386⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z4952,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u117 Z1900 117),(R Z6972 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u82 Z2599 82),(R Z7757 u28 28),(R u82 Z2599 82),(R u82 Z2599 82)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3713,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 (R u4 Z976 4) 20),Z5006,(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨Z1953,Z7010,Z1953,Z1953⟩,⟨Z2651,Z7801,Z2651,Z2651⟩⟩,⟨⟨Z297,Z3885,Z297,Z297⟩,⟨(R u20 Z1195 20),Z5421,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7241,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u90 Z476 90),Z4399,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1485,Z5709,Z1485,Z1485⟩,⟨Z2306,(R Z7449 u28 28),Z2306,Z2306⟩,Z3117⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4839 u12 12) u76 76) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,Z6889,Z1744,Z1744⟩,⟨Z2481,(R Z7692 u28 28),Z2481,Z2481⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),Z5037,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1975,(R Z7058 u28 28),Z1975,Z1975⟩,⟨(R u20 Z2670 20),Z7824,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4018 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1274 121),Z5456,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2164,Z7295,Z2164,Z2164⟩,Z2888⟩,⟨⟨Z609,(R Z4639 u120 120),Z609,Z609⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5761,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R Z2347 u125 125),(R Z7568 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z758,(R (R Z4862 u12 12) u76 76),Z758,Z758⟩,⟨(R Z1788 u3 3),Z6917,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2501,Z7715,Z2501,Z2501⟩,Z3521⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3825,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1118,Z5229,Z1118,Z1118⟩,⟨(R u71 Z2013 71),Z7105,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u20 Z2686 20)⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z4067,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R Z1364 u28 28),Z5532,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2221 107),(R Z7343 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R u121 Z2957 121)⟩,⟨⟨Z650,(R (R Z4745 u12 12) u76 76),Z650,Z650⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z5823,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨(R u126 Z2386 126),(R Z7594 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3353⟩,⟨⟨(R u1 Z828 1),(R (R Z4896 u12 12) u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1832,Z6938,Z1832,Z1832⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7742 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3863,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),Z5270,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2048,Z7158,Z2048,Z2048⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨(R u1 Z401 1),Z4231,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1387,(R Z5658 u100 100),Z1387,Z1387⟩,⟨(R u107 Z2241 107),Z7415,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z683,(R (R Z4803 u12 12) u76 76),Z683,Z683⟩,⟨(R u65 Z1701 65),Z6269,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u107 Z2440 107),Z7615,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3413⟩,⟨⟨(R u90 (R u82 Z910 82) 90),Z4958,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u117 Z1911 117),Z6978,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2613,(R Z7768 u28 28),Z2613,Z2613⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3732,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u28 28),Z5013,(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,⟨Z1959,Z7020,Z1959,Z1959⟩,⟨Z2657,Z7809,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z3975 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5426,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7254 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z2832⟩,⟨⟨(R Z488 u76 76),(R Z4475 u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5714 u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2319 u61 61),Z7456,(R Z2319 u61 61),(R Z2319 u61 61)⟩,(R Z3121 u122 122)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4844 u12 12) u76 76) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1757,Z6893,Z1757,Z1757⟩,⟨Z2486,Z7697,Z2486,Z2486⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1090,(R Z5044 u120 120),Z1090,Z1090⟩,⟨(R u7 Z1984 7),Z7062,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2674,Z7830,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4023 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),Z5466,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2175,Z7300,Z2175,Z2175⟩,(R Z2903 u64 64)⟩,⟨⟨Z626,(R Z4662 u120 120),Z626,Z626⟩,⟨Z1590,Z5766,Z1590,Z1590⟩,⟨(R u62 Z2356 62),Z7575,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3319⟩,⟨⟨Z788,(R (R Z4876 u12 12) u76 76),Z788,Z788⟩,⟨(R u107 Z1805 107),(R Z6922 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2505,Z7725,Z2505,Z2505⟩,Z3528⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3829,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5250 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),(R Z7130 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨⟨(R u7 Z343 7),Z4091,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1370,Z5544,Z1370,Z1370⟩,⟨(R u107 Z2225 107),(R Z7360 u28 28),(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z654,(R (R Z4769 u12 12) u76 76),Z654,Z654⟩,⟨Z1659,(R Z5835 u120 120),Z1659,Z1659⟩,⟨(R u126 Z2393 126),Z7600,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3373⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z4925 u100 100),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u4 Z1836 4),Z6944,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2582 u18 18),(R Z7746 u28 28),(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3616⟩⟩,⟨⟨⟨Z268,Z3873,Z268,Z268⟩,⟨(R u71 Z1171 71),Z5286,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2055,Z7173,Z2055,Z2055⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u65 Z422 65),(R Z4324 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,(R (R Z5669 u100 100) u120 120),Z1391,Z1391⟩,⟨Z2256,Z7427,Z2256,Z2256⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z693,(R (R Z4808 u12 12) u76 76),Z693,Z693⟩,⟨Z1712,(R Z6409 u28 28),Z1712,Z1712⟩,⟨Z2456,Z7625,Z2456,Z2456⟩,Z3422⟩,⟨⟨(R u20 Z922 20),Z4969,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1925,Z6984,Z1925,Z1925⟩,⟨Z2632,Z7773,Z2632,Z2632⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1049 u53 53),(R Z5018 u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1965,Z7025,Z1965,Z1965⟩,⟨Z2661,Z7813,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z3994 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5444 u100 100),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R u121 Z2128 121),Z7265,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u63 Z2843 63)⟩,⟨⟨(R (R (R Z517 u3 3) u12 12) u43 43),Z4527,(R (R (R Z517 u3 3) u12 12) u43 43),(R (R (R Z517 u3 3) u12 12) u43 43)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R Z5729 u120 120),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨Z2332,Z7464,Z2332,Z2332⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z740 71),(R (R Z4851 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1761 u100 100),Z6897,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2490,Z7703,Z2490,Z2490⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3783,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1101 u18 18),Z5214,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u7 Z1992 7),Z7073,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2678,Z7843,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4031 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5481,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R Z2185 u122 122),Z7323,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u57 Z2939 57)⟩,⟨⟨Z632,Z4688,Z632,Z632⟩,⟨(R (R Z1602 u96 96) u127 127),Z5772,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u62 Z2364 62),Z7584,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3328⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R Z4883 u12 12) u76 76),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1820,Z6926,Z1820,Z1820⟩,⟨(R u57 Z2515 57),Z7732,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3572⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),Z3833,(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨(R u7 Z1141 7),(R (R Z5255 u100 100) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2035,Z7147,Z2035,Z2035⟩,(R u117 Z2746 117)⟩,⟨⟨(R u71 Z364 71),Z4199,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1375,Z5560,Z1375,Z1375⟩,⟨(R u107 Z2232 107),Z7372,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3018⟩,⟨⟨Z667,(R (R Z4776 u12 12) u76 76),Z667,Z667⟩,⟨(R u1 Z1674 1),Z5855,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u63 Z2411 63),Z7605,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3380⟩,⟨⟨(R u65 Z854 65),Z4930,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z6964,Z1871,Z1871⟩,⟨(R u82 Z2590 82),(R Z7751 u28 28),(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3620⟩⟩,⟨⟨⟨Z288,Z3877,Z288,Z288⟩,⟨Z1177,(R Z5295 u120 120),Z1177,Z1177⟩,⟨(R Z2078 u100 100),(R Z7192 u28 28),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u62 Z2787 62)⟩,⟨⟨(R u65 Z430 65),Z4343,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5687 u100 100),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2267 u12 12) u43 43),Z7437,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R Z703 u94 94),(R (R Z4816 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1724,Z6525,Z1724,Z1724⟩,⟨Z2463,Z7636,Z2463,Z2463⟩,Z3428⟩,⟨⟨Z956,(R Z4976 u120 120),Z956,Z956⟩,⟨Z1937,(R Z6993 u28 28),Z1937,Z1937⟩,⟨Z2642,Z7780,Z2642,Z2642⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3692,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),(R Z5000 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1950,Z7003,Z1950,Z1950⟩,⟨Z2647,Z7798,Z2647,Z2647⟩⟩,⟨⟨Z294,Z3882,Z294,Z294⟩,⟨(R u20 Z1189 20),(R Z5310 u120 120),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2083,Z7222,Z2083,Z2083⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R Z462 u12 12),Z4383,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1471 u61 61),(R (R Z5699 u100 100) u120 120),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z7446 u28 28),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3114⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4823 u12 12) u76 76) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1735,Z6885,Z1735,Z1735⟩,⟨(R Z2478 u64 64),(R Z7688 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3754,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1060,(R Z5033 u120 120),Z1060,Z1060⟩,⟨Z1972,Z7045,Z1972,Z1972⟩,⟨Z2666,Z7820,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4007 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5451 u100 100) u120 120),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2160,Z7283,Z2160,Z2160⟩,Z2881⟩,⟨⟨(R u107 Z538 107),(R Z4579 u120 120),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u62 Z1520 62),Z5736,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2344 u125 125),Z7477,(R Z2344 u125 125),(R Z2344 u125 125)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z749 71),(R (R Z4857 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1768,Z6905,Z1768,Z1768⟩,⟨Z2498,Z7712,Z2498,Z2498⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3821,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1109 82),Z5225,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u71 Z2007 71),(R Z7097 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2683,Z7851,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4044 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1359,Z5489,Z1359,Z1359⟩,⟨(R u107 Z2217 107),Z7335,(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z646,(R (R (R Z4739 u12 12) u76 76) u100 100),Z646,Z646⟩,⟨(R u32 Z1609 32),Z5818,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u126 Z2380 126),(R Z7591 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3341⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4891 u12 12) u76 76) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1828 4),Z6934,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7738 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3860,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),Z5263,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2044,Z7154,Z2044,Z2044⟩,(R u117 Z2758 117)⟩,⟨⟨(R u1 Z389 1),Z4223,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1381,(R Z5574 u120 120),Z1381,Z1381⟩,⟨(R u107 Z2238 107),Z7393,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z679,(R (R Z4782 u12 12) u76 76),Z679,Z679⟩,⟨(R u65 Z1695 65),Z6145,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2432 107),Z7612,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3388⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z4954 u100 100),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1902,Z6973,Z1902,Z1902⟩,⟨(R u82 Z2602 82),(R Z7759 u28 28),(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3725,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z977 20),Z5007,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1954,Z7016,Z1954,Z1954⟩,⟨Z2652,Z7803,Z2652,Z2652⟩⟩,⟨⟨Z298,Z3886,Z298,Z298⟩,⟨(R u32 Z1197 32),Z5423,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2115 121),Z7243,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u90 Z483 90),Z4404,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1487,Z5710,Z1487,Z1487⟩,⟨Z2310,(R Z7450 u28 28),Z2310,Z2310⟩,(R Z3118 u122 122)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4841 u12 12) u76 76) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,Z6890,Z1746,Z1746⟩,⟨Z2482,(R Z7693 u28 28),Z2482,Z2482⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1070,(R Z5039 u120 120),Z1070,Z1070⟩,⟨Z1976,Z7059,Z1976,Z1976⟩,⟨Z2671,Z7825,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4019 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),Z5457,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2166,(R Z7297 u28 28),Z2166,Z2166⟩,Z2897⟩,⟨⟨Z620,(R Z4640 u120 120),Z620,Z620⟩,⟨(R u32 Z1558 32),Z5762,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2348,Z7569,Z2348,Z2348⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u32 Z761 32),(R (R Z4863 u12 12) u76 76),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R (R Z1789 u3 3) u43 43),Z6919,(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨Z2502,Z7716,Z2502,Z2502⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z1121 82),(R Z5232 u120 120),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u71 Z2016 71),Z7119,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2694⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4076 u100 100),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R Z1366 u28 28),Z5534,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2222 107),Z7346,(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u121 Z2961 121)⟩,⟨⟨Z651,(R (R Z4746 u12 12) u76 76),Z651,Z651⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z5825 u120 120),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨(R u126 Z2388 126),(R Z7595 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3355⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R (R Z4901 u12 12) u76 76) u120 120),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u4 Z1833 4),Z6939,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7743 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3864,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5274 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2052,Z7165,Z2052,Z2052⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨(R u65 Z415 65),(R Z4243 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1388,(R Z5661 u100 100),Z1388,Z1388⟩,⟨Z2242,Z7416,Z2242,Z2242⟩,(R u121 Z3048 121)⟩,⟨⟨Z685,(R (R Z4805 u12 12) u76 76),Z685,Z685⟩,⟨(R u65 Z1703 65),(R Z6309 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2451 u127 127),Z7616,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3415⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z4959,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u117 Z1914 117),Z6979,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2619,Z7769,Z2619,Z2619⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3733,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1023,Z5014,Z1023,Z1023⟩,⟨Z1961,Z7022,Z1961,Z1961⟩,⟨Z2658,Z7810,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z3983 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5428 u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7255 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u63 Z2833 63)⟩,⟨⟨Z493,(R Z4487 u100 100),Z493,Z493⟩,⟨(R (R Z1497 u94 94) u125 125),Z5715,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2320 u61 61),Z7459,(R Z2320 u61 61),(R Z2320 u61 61)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z4846 u12 12) u76 76) u100 100) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1758,Z6894,Z1758,Z1758⟩,⟨Z2487,Z7698,Z2487,Z2487⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3776,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1097 u18 18),(R Z5210 u100 100),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u7 Z1986 7),Z7064,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u20 Z2675 20),Z7831,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4026 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5467,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2177,Z7303,Z2177,Z2177⟩,(R Z2904 u64 64)⟩,⟨⟨Z628,(R Z4663 u120 120),Z628,Z628⟩,⟨Z1591,Z5768,Z1591,Z1591⟩,⟨(R u62 Z2358 62),(R Z7578 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3321⟩,⟨⟨Z799,(R (R Z4877 u12 12) u76 76),Z799,Z799⟩,⟨(R u107 Z1808 107),Z6923,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2506,Z7727,Z2506,Z2506⟩,Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3830,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5251 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),(R Z7132 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z2716 u84 84) u100 100)⟩,⟨⟨(R u7 Z344 7),Z4095,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1372,Z5545,Z1372,Z1372⟩,⟨(R u107 Z2226 107),Z7367,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z657,(R (R Z4770 u12 12) u76 76),Z657,Z657⟩,⟨(R u1 Z1663 1),Z5838,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2394 126),Z7601,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3375⟩,⟨⟨(R u65 Z849 65),Z4926,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1837 4),Z6960,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2584 u18 18),(R Z7747 u28 28),(R Z2584 u18 18),(R Z2584 u18 18)⟩,Z3617⟩⟩,⟨⟨⟨Z269,Z3874,Z269,Z269⟩,⟨(R u71 Z1172 71),Z5287,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2058,(R Z7178 u28 28),Z2058,Z2058⟩,Z2772⟩,⟨⟨(R u65 Z424 65),Z4331,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,(R Z5681 u100 100),Z1392,Z1392⟩,⟨Z2259,(R Z7434 u28 28),Z2259,Z2259⟩,Z3071⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4810 u12 12) u76 76) u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1713,Z6445,Z1713,Z1713⟩,⟨Z2458,Z7627,Z2458,Z2458⟩,Z3424⟩,⟨⟨(R u20 Z924 20),Z4971,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1928,Z6985,Z1928,Z1928⟩,⟨Z2635,Z7774,Z2635,Z2635⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1053 117),Z5019,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1966,Z7026,Z1966,Z1966⟩,⟨Z2662,Z7815,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z3995 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),(R Z5446 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z7267,Z2136,Z2136⟩,(R Z2848 u53 53)⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u43 43),Z4531,(R (R (R Z518 u3 3) u12 12) u43 43),(R (R (R Z518 u3 3) u12 12) u43 43)⟩,⟨(R u62 Z1509 62),Z5730,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2334,Z7465,Z2334,Z2334⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z742 71),(R (R Z4852 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1762 u100 100),Z6898,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2491,Z7705,Z2491,Z2491⟩,Z3503⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3784,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1102 u18 18),Z5215,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u7 Z1993 7),Z7074,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u20 Z2679 20),Z7844,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4038 u12 12) u76 76) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5482,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2186 u122 122),Z7325,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u57 Z2941 57)⟩,⟨⟨Z635,(R Z4724 u120 120),Z635,Z635⟩,⟨(R (R Z1603 u96 96) u127 127),Z5774,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u62 Z2365 62),Z7586,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3333⟩,⟨⟨(R Z808 u96 96),(R (R Z4884 u12 12) u76 76),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u4 Z1822 4),Z6927,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 Z2535 121),(R Z7733 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3574⟩⟩,⟨⟨⟨Z194,Z3835,Z194,Z194⟩,⟨(R u7 Z1143 7),Z5258,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2036,Z7148,Z2036,Z2036⟩,(R u117 Z2748 117)⟩,⟨⟨(R u71 Z368 71),Z4200,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1376,(R Z5563 u120 120),Z1376,Z1376⟩,⟨(R u107 Z2233 107),Z7375,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z669,(R (R Z4777 u12 12) u76 76),Z669,Z669⟩,⟨(R u1 Z1675 1),(R Z5860 u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u63 Z2415 63),Z7607,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3382⟩,⟨⟨(R u65 Z856 65),Z4931,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,Z6965,Z1893,Z1893⟩,⟨(R u82 Z2593 82),(R Z7752 u28 28),(R u82 Z2593 82),(R u82 Z2593 82)⟩,Z3632⟩⟩,⟨⟨⟨Z289,Z3878,Z289,Z289⟩,⟨Z1182,Z5296,Z1182,Z1182⟩,⟨(R (R Z2079 u100 100) u120 120),Z7194,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R u62 Z2789 62)⟩,⟨⟨(R u65 Z431 65),Z4352,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,(R (R Z5690 u100 100) u120 120),Z1447,Z1447⟩,⟨(R u107 Z2269 107),Z7440,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R Z704 u94 94),(R (R Z4818 u12 12) u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1726,(R Z6533 u28 28),Z1726,Z1726⟩,⟨Z2467,(R Z7650 u28 28),Z2467,Z2467⟩,Z3430⟩,⟨⟨Z958,(R Z4991 u100 100),Z958,Z958⟩,⟨Z1942,(R Z6994 u28 28),Z1942,Z1942⟩,⟨Z2643,Z7787,Z2643,Z2643⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3696,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z968 u84 84),Z5002,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1951,Z7007,Z1951,Z1951⟩,⟨Z2648,Z7799,Z2648,Z2648⟩⟩,⟨⟨Z295,Z3883,Z295,Z295⟩,⟨(R u32 Z1191 32),(R Z5419 u100 100),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2089 57),Z7225,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4391,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R Z1473 u61 61),(R Z5700 u100 100),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2295,(R Z7447 u28 28),Z2295,Z2295⟩,Z3115⟩,⟨⟨(R u7 Z714 7),(R (R Z4824 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1736,Z6886,Z1736,Z1736⟩,⟨(R Z2479 u64 64),(R Z7689 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1062 117),Z5034,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1973,Z7055,Z1973,Z1973⟩,⟨Z2667,Z7822,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4010 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5452 u100 100),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2162,Z7285,Z2162,Z2162⟩,Z2884⟩,⟨⟨(R Z540 u76 76),Z4623,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1553,Z5738,Z1553,Z1553⟩,⟨(R Z2345 u125 125),Z7481,(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z751 71),(R (R Z4860 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1771,Z6909,Z1771,Z1771⟩,⟨Z2499,Z7713,Z2499,Z2499⟩,Z3517⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3823,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1114 82),Z5227,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u71 Z2010 71),Z7100,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u20 Z2684 20),Z7852,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u7 Z337 7),Z4055,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1362 u28 28),(R Z5491 u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2219 107),Z7338,(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R u121 Z2955 121)⟩,⟨⟨Z647,(R (R Z4741 u12 12) u76 76),Z647,Z647⟩,⟨(R u32 Z1614 32),(R Z5820 u120 120),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u126 Z2382 126),(R Z7592 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3351⟩,⟨⟨(R u1 Z825 1),(R (R Z4892 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1829,(R Z6936 u28 28),Z1829,Z1829⟩,⟨(R u121 Z2547 121),(R Z7739 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3861,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5265 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2046,Z7155,Z2046,Z2046⟩,(R u117 Z2761 117)⟩,⟨⟨(R u1 Z392 1),Z4224,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1385,(R Z5653 u100 100),Z1385,Z1385⟩,⟨(R u107 Z2239 107),Z7412,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u57 Z3033 57)⟩,⟨⟨Z680,(R (R Z4799 u12 12) u76 76),Z680,Z680⟩,⟨(R u65 Z1698 65),Z6209,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2434 107),Z7613,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3390⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z4955,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u117 Z1903 117),Z6974,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u82 Z2605 82),(R Z7761 u28 28),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3727,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 (R u4 Z980 4) 20),(R Z5009 u120 120),(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨Z1955,Z7017,Z1955,Z1955⟩,⟨Z2655,Z7806,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z3895 u12 12) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u32 (R u20 Z1199 20) 32),Z5424,(R u32 (R u20 Z1199 20) 32),(R u32 (R u20 Z1199 20) 32)⟩,⟨(R u121 Z2117 121),Z7246,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2825⟩,⟨⟨(R u90 Z485 90),(R Z4411 u120 120),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1490,Z5711,Z1490,Z1490⟩,⟨(R Z2316 u61 61),(R Z7451 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,(R Z3119 u122 122)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4842 u12 12) u76 76) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1755,(R Z6891 u28 28),Z1755,Z1755⟩,⟨Z2484,(R Z7694 u28 28),Z2484,Z2484⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,Z5040,Z1076,Z1076⟩,⟨Z1977,Z7060,Z1977,Z1977⟩,⟨Z2672,Z7827,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4020 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),(R Z5461 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,Z7298,Z2171,Z2171⟩,(R Z2899 u64 64)⟩,⟨⟨Z621,Z4644,Z621,Z621⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5763,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R u62 Z2351 62),Z7571,(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u32 Z774 32),(R (R (R Z4865 u12 12) u76 76) u120 120),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R (R Z1790 u3 3) u43 43),Z6920,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨Z2503,Z7721,Z2503,Z2503⟩,Z3524⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3827,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1126 u94 94),(R Z5247 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2018 71),Z7123,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z2713 u100 100) u120 120)⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z4079,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1368,Z5535,Z1368,Z1368⟩,⟨(R u107 Z2223 107),(R Z7356 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R u121 Z2962 121)⟩,⟨⟨Z652,(R (R (R Z4748 u12 12) u76 76) u120 120),Z652,Z652⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z5826,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R u126 Z2390 126),(R Z7596 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3359⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z4922,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u4 Z1834 4),Z6940,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2560,(R Z7744 u28 28),Z2560,Z2560⟩,Z3614⟩⟩,⟨⟨⟨Z247,Z3866,Z247,Z247⟩,⟨(R u71 Z1167 71),Z5275,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2053,Z7168,Z2053,Z2053⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨(R u65 Z418 65),Z4315,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,(R Z5665 u100 100),Z1389,Z1389⟩,⟨Z2253,Z7418,Z2253,Z2253⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z687,(R (R Z4806 u12 12) u76 76),Z687,Z687⟩,⟨(R u65 Z1704 65),Z6325,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2454,Z7621,Z2454,Z2454⟩,Z3417⟩,⟨⟨Z917,(R Z4963 u120 120),Z917,Z917⟩,⟨Z1919,Z6981,Z1919,Z1919⟩,⟨Z2620,Z7771,Z2620,Z2620⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1044,Z5015,Z1044,Z1044⟩,⟨Z1962,Z7023,Z1962,Z1962⟩,⟨Z2659,Z7811,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z3990 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5429,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7262,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u63 Z2834 63)⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z4515,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5725,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2323,Z7461,Z2323,Z2323⟩,(R u62 Z3192 62)⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1759 u100 100),Z6895,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2488,Z7700,Z2488,Z2488⟩,Z3472⟩⟩,⟨⟨⟨Z35,Z3778,Z35,Z35⟩,⟨(R Z1098 u18 18),Z5211,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u7 Z1987 7),Z7070,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u20 Z2676 20),Z7834,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4027 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u90 Z1317 90),Z5468,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2180,Z7320,Z2180,Z2180⟩,(R u57 Z2933 57)⟩,⟨⟨Z629,(R Z4683 u120 120),Z629,Z629⟩,⟨(R Z1600 u96 96),Z5769,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u62 Z2360 62),Z7579,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3322⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R (R Z4880 u12 12) u76 76) u120 120),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z1814 u100 100),Z6924,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2507,Z7728,Z2507,Z2507⟩,Z3533⟩⟩,⟨⟨⟨(R u20 (R u4 Z157 4) 20),Z3831,(R u20 (R u4 Z157 4) 20),(R u20 (R u4 Z157 4) 20)⟩,⟨(R u7 Z1137 7),(R Z5252 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),Z7143,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨⟨(R u71 Z362 71),Z4104,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1373,(R Z5548 u120 120),Z1373,Z1373⟩,⟨(R u107 Z2228 107),Z7370,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z663,(R (R (R Z4772 u12 12) u76 76) u100 100),Z663,Z663⟩,⟨(R u1 Z1666 1),(R Z5844 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2401,Z7602,Z2401,Z2401⟩,Z3376⟩,⟨⟨(R u65 Z851 65),Z4927,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1838 4),(R Z6961 u28 28),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2586 u18 18),(R Z7749 u28 28),(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3618⟩⟩,⟨⟨⟨Z270,Z3875,Z270,Z270⟩,⟨(R u71 Z1174 71),(R Z5289 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2071,Z7179,Z2071,Z2071⟩,(R u62 Z2783 62)⟩,⟨⟨(R u65 Z427 65),Z4339,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,(R Z5682 u100 100),Z1393,Z1393⟩,⟨(R (R Z2264 u12 12) u43 43),Z7435,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,(R Z3092 u64 64)⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4814 u12 12) u76 76) u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1715,(R Z6493 u28 28),Z1715,Z1715⟩,⟨Z2459,Z7628,Z2459,Z2459⟩,Z3425⟩,⟨⟨(R u20 Z926 20),Z4972,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1931,Z6986,Z1931,Z1931⟩,⟨Z2637,Z7777,Z2637,Z2637⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3750,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1054,Z5029,Z1054,Z1054⟩,⟨Z1968,Z7029,Z1968,Z1968⟩,⟨Z2663,Z7817,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z3996 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1250 57),(R Z5447 u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2151,Z7269,Z2151,Z2151⟩,(R u117 Z2863 117)⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R Z4543 u120 120),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R u62 Z1510 62),Z5732,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2336,Z7469,Z2336,Z2336⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z745 71),(R (R Z4853 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1763,Z6899,Z1763,Z1763⟩,⟨Z2493,Z7707,Z2493,Z2493⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3787,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z1103 82),Z5217,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u7 Z1995 7),Z7075,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2680,Z7846,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4039 u12 12) u76 76) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1341,(R Z5485 u120 120),Z1341,Z1341⟩,⟨(R Z2187 u122 122),Z7326,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u57 Z2945 57)⟩,⟨⟨Z637,(R (R Z4734 u12 12) u76 76),Z637,Z637⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5776 u120 120),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u62 Z2367 62),(R Z7588 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3335⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R (R Z4886 u12 12) u76 76) u120 120),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1823,Z6928,Z1823,Z1823⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7734 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3854,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),Z5260,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2038,Z7149,Z2038,Z2038⟩,(R u117 Z2749 117)⟩,⟨⟨(R u71 Z369 71),(R Z4207 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1377,Z5564,Z1377,Z1377⟩,⟨(R u107 Z2234 107),Z7379,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u57 Z3020 57)⟩,⟨⟨Z670,(R (R Z4778 u12 12) u76 76),Z670,Z670⟩,⟨(R u65 Z1689 65),(R Z5866 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2423 u43 43),Z7608,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3384⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z4932,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R Z1894 u53 53),Z6969,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u82 Z2596 82),(R Z7753 u28 28),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3633⟩⟩,⟨⟨⟨Z290,Z3879,Z290,Z290⟩,⟨(R u20 Z1183 20),Z5298,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2080 u120 120),Z7195,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u62 Z2790 62)⟩,⟨⟨Z436,(R Z4359 u120 120),Z436,Z436⟩,⟨Z1461,(R Z5693 u100 100),Z1461,Z1461⟩,⟨(R u107 Z2271 107),Z7442,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3105⟩,⟨⟨Z705,(R (R Z4819 u12 12) u76 76),Z705,Z705⟩,⟨Z1728,Z6581,Z1728,Z1728⟩,⟨Z2472,Z7658,Z2472,Z2472⟩,Z3441⟩,⟨⟨Z961,(R Z4995 u100 100),Z961,Z961⟩,⟨Z1945,(R Z6995 u28 28),Z1945,Z1945⟩,⟨Z2644,Z7788,Z2644,Z2644⟩,Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33042 ok33042)
