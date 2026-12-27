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
private def s16464 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 828759099197227040) (lf 548875) (lf 548875)) (lf 12550824099) (lf 141302345490593) (lf 3391869)) (node (lf 11879587985) (lf 14161584323) (lf 16644907236) (lf 126454307012636)) (node (lf 990879889489084556) (lf 5302214727) (lf 16577781943) (lf 12483166266)) (node (lf 162734700625958) (lf 1108007568218308758) (lf 3522871) (lf 5682272791614206427148))) (node (node (node (lf 10000375941) (lf 855785095410728998) (lf 10000375941) (lf 10000375941)) (lf 135802505322647) (lf 15369789603) (lf 11543863340)) (node (lf 5704491029) (lf 1026937276964839618) (lf 7584194605) (lf 100067101294636)) (node (lf 10671579287) (lf 1712209) (lf 892989) (lf 13691125836)) (node (lf 11611234445) (lf 122610245066907) (lf 3293511) (lf 7010456383720266088468))) (node (node (node (lf 1400971) (lf 891813893100847152) (lf 1400971) (lf 1400971)) (lf 104466155454634) (lf 57731273252903) (lf 14630838362)) (node (lf 729121) (lf 12175256455500821782538) (lf 62129856716849) (lf 8043735273822407524396)) (node (lf 123156108132508) (lf 1794259) (lf 3482023) (lf 136354475212896)) (node (lf 7449600047) (lf 6241820701) (lf 3244383) (lf 7010456384819777716246))) (node (node (node (lf 1302673) (lf 1044943977549987910) (lf 1302673) (lf 1302673)) (lf 105015844192430) (lf 1908841) (lf 136348502524016)) (node (lf 1286173) (lf 121509793849485) (lf 1728691) (lf 7822338321638029361206)) (node (lf 1876131) (lf 14967054535) (lf 3244315) (lf 8265123246295321624660)) (node (lf 7583703085) (lf 15101321435) (lf 3408241) (lf 8560262110191096102934)))) (node (node (node (node (lf 1204357) (lf 882806692772347936) (lf 1204357) (lf 1204357)) (lf 1515669) (lf 123709622460577) (lf 3506557)) (node (lf 1812111379) (lf 15235342531) (lf 15906463915) (lf 8265060165114212745244)) (node (lf 2214846491) (lf 7449731143) (lf 1693419988264583272) (lf 8043735281518988918842)) (node (lf 11745468587) (lf 8120901717) (lf 3350935) (lf 6272613637970259607564))) (node (node (node (lf 13221666949) (lf 936849888703545382) (lf 13221666949) (lf 13221666949)) (lf 9076626847213796245654) (lf 1859779) (lf 837769595577647158)) (node (lf 10537312389) (lf 8412670172895966150788) (lf 1941709) (lf 7822257251347178405932)) (node (lf 14966579351) (lf 1513271053890756686) (lf 2105565) (lf 125358553464916)) (node (lf 130304007577741) (lf 999920078253801626) (lf 3244363) (lf 8560009907512451268628))) (node (node (node (lf 1207006483456303114) (lf 8560145030894435418160) (lf 1207006483456303114) (lf 1207006483456303114)) (lf 499771) (lf 128108608643239) (lf 15436144742)) (node (lf 85231410240267290920763402) (lf 13758980291) (lf 13577312604388730732592) (lf 8265123224305089069100)) (node (lf 1335331) (lf 14698569875) (lf 3178765) (lf 15435956326)) (node (lf 16040468655) (lf 14832853197) (lf 3490145) (lf 7010483406417541988374))) (node (node (node (lf 1433739) (lf 1071984267011932264) (lf 1433739) (lf 1433739)) (lf 4228358193) (lf 66528037642343) (lf 8264916049926136627228)) (node (lf 51129237069837) (lf 130305886822541) (lf 958549) (lf 8412670160794827784246)) (node (lf 1876101) (lf 14564253847) (lf 3211559) (lf 8412724220483030745172)) (node (lf 11879694508) (lf 1843297) (lf 3539313) (lf 6272640667264605274138)))) (node (node (node (node (lf 1597575) (lf 8560262115688654241824) (lf 1597575) (lf 1597575)) (lf 11437512784544503578662) (lf 8302034753247350751392) (lf 3408255)) (node (lf 12013707411) (lf 55531042086981) (lf 130857723248842) (lf 8486457122796149047324)) (node (lf 6375596059) (lf 14966989007) (lf 141303956185273) (lf 8265123232001670463546)) (node (lf 12550791339) (lf 16711950553) (lf 3473729) (lf 909828289194442764))) (node (node (node (lf 1630343) (lf 1071957877524906022) (lf 1630343) (lf 1630343)) (lf 16644513974) (lf 13134604257418583777378) (lf 100064618741814)) (node (lf 954848892909928580) (lf 179227241070663) (lf 1957999) (lf 119858310889516)) (node (lf 270365) (lf 114912791199888) (lf 210014640652382) (lf 123159932829786)) (node (lf 3288719403) (lf 6510321755) (lf 3260753) (lf 8560036929110215540756))) (node (node (node (lf 112711552966797) (lf 8560289146082511536176) (lf 112711552966797) (lf 112711552966797)) (lf 1564735) (lf 128108608413863) (lf 1138800)) (node (lf 120407060603027) (lf 1679437) (lf 811091) (lf 112162400469046)) (node (lf 1466531) (lf 119311307530437) (lf 3326221) (lf 8265096220299510841420)) (node (lf 12819226791) (lf 15101304989) (lf 3457381) (lf 7969786155846221561878))) (node (node (lf 1695879) (lf 175926021586976) (lf 7584161893) (lf 102265050841116)) (node (lf 88521223397525) (lf 8707854109071898132620) (lf 8121147447) (lf 8412724203990356328502)) (node (lf 10847144912193109418018) (lf 14161600663) (lf 3195179) (lf 8412724223781565628506)) (node (lf 3959873587) (lf 53332689952801) (lf 3424633) (lf 7453232287984164061210)))) (node (node (node (node (lf 1335443) (lf 8191120071929467584550) (lf 1335443) (lf 1335443)) (lf 101717107859607) (lf 6913040483) (lf 3539327)) (node (lf 12013756563) (lf 125908377182403) (lf 130857051963562) (lf 8412724189696705167388)) (node (lf 10805829787) (lf 16040714443) (lf 1153058410315186360) (lf 119860458373196)) (node (lf 26941055131661) (lf 52232909840411) (lf 3195205) (lf 828744804740546580))) (node (node (node (lf 352267) (lf 828759099868315690) (lf 352267) (lf 352267)) (lf 11584834534455804051482) (lf 15906709733) (lf 981886982677020730)) (node (lf 270359) (lf 1035941177349128326) (lf 13503521126143398363182) (lf 11543642156)) (node (lf 123705863954589) (lf 1745107) (lf 17249009888) (lf 136354072559706)) (node (lf 4228243499) (lf 6510321749) (lf 3490133) (lf 972878684514615316))) (node (node (node (lf 385055) (lf 909834889216999492) (lf 385055) (lf 385055)) (lf 4228341815) (lf 9076870068535266394310) (lf 1117018060974129252)) (node (lf 6862900449933387776138) (lf 44535388872717) (lf 2023635) (lf 125356540198966)) (node (lf 15235080355) (lf 990909030104334484) (lf 3260687) (lf 8265123241897275113548)) (node (lf 3288719405) (lf 1826911) (lf 3285391) (lf 972878684648833046))) (node (node (lf 7600842271574581133446) (lf 5033730115) (lf 136355080093924) (lf 116558702215196)) (node (lf 121506840682645) (lf 5436465227) (lf 16712130791) (lf 119859250413626)) (node (lf 1035927981061849222) (lf 999917878626533526) (lf 3457325) (lf 855780694075883568)) (node (lf 1466515) (lf 123710025212065) (lf 3539321) (lf 8191210137324945391642))))) (node (node (node (node (node (lf 548899) (lf 7969786161343779700768) (lf 548899) (lf 548899)) (lf 12550824083) (lf 123709890961569) (lf 3416479)) (node (lf 14027071633) (lf 15235326147) (lf 16040960227) (lf 10469900316)) (node (lf 990878240020267148) (lf 6375989323) (lf 2023607) (lf 136351925076026)) (node (lf 1400875) (lf 1777753) (lf 3359035) (lf 6125012663782550487052))) (node (node (node (lf 1155205) (lf 882806693175001126) (lf 1155205) (lf 1155205)) (lf 7010591510958326464662) (lf 1892579) (lf 1035922481355735084)) (node (lf 10537312403) (lf 954875284410613892) (lf 7315693645) (lf 7822239236948668891180)) (node (lf 12819095707) (lf 62128917192781) (lf 761917) (lf 136353133035596)) (node (lf 15906218155) (lf 122610245001371) (lf 3342663) (lf 6272613642368306118676))) (node (node (node (lf 1663115) (lf 1044936280431722544) (lf 1663115) (lf 1663115)) (lf 104466155454618) (lf 61029808136231) (lf 15033491552)) (node (lf 1269787) (lf 120410416455883) (lf 62129454063665) (lf 8265096202707324796972)) (node (lf 1008894837821505680) (lf 1728707) (lf 3514795) (lf 126459138850916)) (node (lf 11879702699) (lf 6241755165) (lf 3277151) (lf 8191048005539336503318))) (node (node (node (lf 1433745) (lf 1044949475108126800) (lf 1433745) (lf 1433745)) (lf 105015844192414) (lf 62129454243941) (lf 136348770959472)) (node (lf 18143888236565) (lf 130305886871693) (lf 135255098540210) (lf 8265060179407863906358)) (node (lf 1417349) (lf 16577716441) (lf 3277083) (lf 8412697198885266473044)) (node (lf 7583703085) (lf 14967070927) (lf 3441009) (lf 6125039693076896153626)))) (node (node (node (node (lf 1597573) (lf 972878685319921696) (lf 1597573) (lf 1597573)) (lf 12349489300) (lf 141302345441441) (lf 3539325)) (node (lf 1812127763) (lf 14161633475) (lf 16040878283) (lf 8043735265026314502172)) (node (lf 6375612447) (lf 7449862223) (lf 1693419988264583256) (lf 8265096210403906191418)) (node (lf 102815948431523) (lf 8120967257) (lf 3375425) (lf 7010483400919983849484))) (node (node (node (lf 1613957) (lf 972878685722574886) (lf 1613957) (lf 1613957)) (lf 9076653869361651826838) (lf 1859747) (lf 12214919222)) (node (lf 117108525670533) (lf 1026937276964839556) (lf 1941677) (lf 8264979109117012951084)) (node (lf 14966841503) (lf 123709085573325) (lf 1941725) (lf 126458065109076)) (node (lf 15906218125) (lf 990912328639266970) (lf 3178833) (lf 6494001592850987663380))) (node (node (node (lf 1207006484530044938) (lf 8560172052492199690288) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 4094124061) (lf 131407277777095) (lf 15436177510)) (node (lf 85232590831888008332066826) (lf 14698520779) (lf 958515) (lf 1008900882047959084)) (node (lf 2886000675) (lf 1744981) (lf 3195149) (lf 136354877866086)) (node (lf 11745452199) (lf 14832853149) (lf 3514795) (lf 8560009908611962896406))) (node (node (node (lf 1695883) (lf 8560262132181328658494) (lf 1695883) (lf 1695883)) (lf 4228259873) (lf 7584161895) (lf 100066027552796)) (node (lf 18143888187405) (lf 8707854109071898132676) (lf 2023543) (lf 8486457137089800208438)) (node (lf 125355869618308) (lf 16577667223) (lf 3309863) (lf 8486511196778003169364)) (node (lf 97318457409680) (lf 53332690051161) (lf 3252619) (lf 828753601236353050)))) (node (node (node (node (lf 1204363) (lf 828755801064947750) (lf 1204363) (lf 1204363)) (lf 11437512784544503578646) (lf 9445746397716005191840) (lf 3441023)) (node (lf 14161191059) (lf 1459212463857246274) (lf 130857723248810) (lf 954848890426392604)) (node (lf 4228112407) (lf 16040730831) (lf 141303956054201) (lf 8412724206189379584058)) (node (lf 12550758563) (lf 136354476007636) (lf 3506497) (lf 1044936278015803404))) (node (node (node (lf 1138699) (lf 8191210143922015158310) (lf 1138699) (lf 1138699)) (lf 1531963) (lf 13134604257418583777348) (lf 12483354682)) (node (lf 12282159251) (lf 13893165251) (lf 7584211047) (lf 123156845821996)) (node (lf 6509830173) (lf 123159329751184) (lf 210014640652350) (lf 125358956118106)) (node (lf 4228259887) (lf 6241869909) (lf 3342673) (lf 7010555462912068419604))) (node (node (node (lf 6346382602072256233604) (lf 882809992917844030) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 4228341815) (lf 131407143526567) (lf 16644104312)) (node (lf 120409073885339) (lf 44535388921925) (lf 811059) (lf 116560447045686)) (node (lf 1859747) (lf 119311307415701) (lf 3162383) (lf 8412670172889455689804)) (node (lf 16040452263) (lf 14832804045) (lf 3506533) (lf 8560081966206000955414))) (node (node (lf 1433759) (lf 175925887369248) (lf 8121032805) (lf 7822257242551085383708)) (node (lf 88521223397517) (lf 8707854107422429315212) (lf 974951) (lf 8486511180285328752694)) (node (lf 127005875298467) (lf 14966907031) (lf 3260715) (lf 8486511200076538052698)) (node (lf 1499315) (lf 53332555800609) (lf 3449251) (lf 8191102050933888303130)))) (node (node (node (node (lf 1597587) (lf 828759099599880230) (lf 1597587) (lf 1597587)) (lf 105015642841255) (lf 15504023779) (lf 10470088732)) (node (lf 14161240211) (lf 125908377247941) (lf 1941613) (lf 8486511165991677591580)) (node (lf 10805829783) (lf 14966972615) (lf 1153058410315055288) (lf 123158993305676)) (node (lf 11068532865974057410602) (lf 12765570287955625001034) (lf 3342661) (lf 8559964871516177481748))) (node (node (node (lf 614411) (lf 1044936280029069354) (lf 614411) (lf 614411)) (lf 105015911276699) (lf 15638241477) (lf 13691314252)) (node (lf 729111) (lf 1663051) (lf 16040911023) (lf 136350985551916)) (node (lf 123705863938193) (lf 14698586323) (lf 3252619) (lf 125359358771296)) (node (lf 7449468971) (lf 6510321741) (lf 3391835) (lf 8560145015501272629268))) (node (node (node (lf 1216014783430770698) (lf 936856486981271620) (lf 1216014783430770698) (lf 1216014783430770698)) (lf 105015911309487) (lf 9076870068535266394278) (lf 1117018061242564708)) (node (lf 8043492070650799079562) (lf 121510062301387) (lf 2023603) (lf 126456051843126)) (node (lf 12013887651) (lf 14967054547) (lf 3293455) (lf 981896876469731404)) (node (lf 401455) (lf 6510338139) (lf 3309935) (lf 1044936278686892054))) (node (node (lf 10805715085) (lf 5033746499) (lf 15638249700) (lf 119857237147676)) (node (lf 121506840682637) (lf 5436465223) (lf 2040055) (lf 123157785346106)) (node (lf 401447) (lf 1108007568621060246) (lf 3522861) (lf 1044931878425788464)) (node (lf 12550856883) (lf 123710025179297) (lf 3187075) (lf 6494001599448057430048))))) (node (node (node (node (node (lf 1106053) (lf 8560081971703559094304) (lf 1106053) (lf 1106053)) (lf 1515699) (lf 123709890896033) (lf 3441021)) (node (lf 14027202705) (lf 13624729795) (lf 16040960171) (lf 136349911810076)) (node (lf 990879889489035404) (lf 7449731147) (lf 2039929) (lf 7822338323837052616762)) (node (lf 10994466657705893576714) (lf 66526963769429) (lf 3391803) (lf 6272586616372495335436))) (node (node (node (lf 13221601413) (lf 891813892429758502) (lf 13221601413) (lf 13221601413)) (lf 9076653869361651925158) (lf 15504007363) (lf 94567060602924)) (node (lf 117108525670547) (lf 1026932878448541828) (lf 7315693613) (lf 8264961094718503436332)) (node (lf 14966579355) (lf 1513262256791076940) (lf 1711431637323710524) (lf 119860995244116)) (node (lf 11879686285) (lf 999920078253867210) (lf 3162443) (lf 828750302298767380))) (node (node (node (lf 1155085) (lf 1071957878195994672) (lf 1155085) (lf 1155085)) (lf 104466155389082) (lf 108203214782563847118798886) (lf 15301927012)) (node (lf 50031738724379) (lf 13893214411) (lf 13577312605488510992464) (lf 954857686519414828)) (node (lf 123156108132496) (lf 1728659) (lf 3547567) (lf 15301738596)) (node (lf 11879702695) (lf 15101305051) (lf 3318163) (lf 6493974572352735019030))) (node (node (node (lf 1695889) (lf 999917876880851032) (lf 1695889) (lf 1695889)) (lf 105015844126878) (lf 66527500755045) (lf 94568469331996)) (node (lf 18143888236557) (lf 130306155323589) (lf 991349) (lf 8043735279319965663286)) (node (lf 1876141) (lf 14967054487) (lf 3375389) (lf 8486484175180238897236)) (node (lf 925745) (lf 14967070879) (lf 3457393) (lf 6272613645666841002010)))) (node (node (node (node (lf 1138823) (lf 1044936279357980704) (lf 1138823) (lf 1138823)) (lf 1499191) (lf 141302345375905) (lf 3359103)) (node (lf 10134659219) (lf 15235375299) (lf 16040878251) (lf 8265096193911231774748)) (node (lf 2080595991) (lf 14027448523) (lf 1693419988130267224) (lf 8412670162993851039802)) (node (lf 11611234467) (lf 15101272277) (lf 3408193) (lf 828753600296828940))) (node (node (node (lf 1237127) (lf 999900283486847014) (lf 1237127) (lf 1237127)) (lf 9076653868811560468630) (lf 1876069) (lf 12214951990)) (node (lf 14295474325) (lf 179225630400578) (lf 15906676941) (lf 112161729380396)) (node (lf 1318945) (lf 123709085556881) (lf 17181802716) (lf 14227996756)) (node (lf 1062946280693907596) (lf 999919527894007962) (lf 3211601) (lf 828753600833699860))) (node (node (node (lf 95118293082253) (lf 8560226095687728234544) (lf 95118293082253) (lf 95118293082253)) (lf 499757) (lf 131407277777063) (lf 1106032)) (node (lf 102815008792731) (lf 14698504387) (lf 974947) (lf 9150593961442522431532)) (node (lf 1368227) (lf 102762974726248130400632900) (lf 3244301) (lf 16643981424)) (node (lf 12819226795) (lf 15101305045) (lf 3391845) (lf 828753600967917590))) (node (node (lf 1302663) (lf 175926021685296) (lf 8121032807) (lf 7822239228152575868956)) (node (lf 51129237020685) (lf 8117504253868195217548) (lf 991351) (lf 954863184077553718)) (node (lf 1368103) (lf 14967005383) (lf 3424553) (lf 1008922872280514644)) (node (lf 11879694480) (lf 53332690051105) (lf 3375481) (lf 7010510430214329516058)))) (node (node (node (node (lf 1335435) (lf 7010528451209908797478) (lf 1335435) (lf 1335435)) (lf 101717107957911) (lf 9445746397715736690848) (lf 3473791)) (node (lf 10403111059) (lf 117111747289283) (lf 130857723052202) (lf 9150539909450900865052)) (node (lf 6375596055) (lf 13893198023) (lf 136904835801273) (lf 1008908578629353530)) (node (lf 6862972516324592599178) (lf 1794139) (lf 3522881) (lf 5682272796012252938260))) (node (node (node (lf 106507) (lf 8560145025396877279270) (lf 106507) (lf 106507)) (lf 34638576050203) (lf 15638241507) (lf 12483387450)) (node (lf 819742003734659206) (lf 15503777987) (lf 7584210991) (lf 125355869110316)) (node (lf 6509830173) (lf 123159329734800) (lf 210014640521278) (lf 126458467762266)) (node (lf 7449485359) (lf 6241869901) (lf 3391829) (lf 7969786154746709934100))) (node (node (node (lf 7526974222789667537028) (lf 891817192172601406) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 516155) (lf 127008828350631) (lf 16644137080)) (node (lf 120409073901723) (lf 44535388921869) (lf 679987) (lf 119858981978166)) (node (lf 11476983971) (lf 990910679573217476) (lf 3211535) (lf 954875278705459276)) (node (lf 16040583343) (lf 14832803997) (lf 3539301) (lf 855785094336987158))) (node (node (lf 1695903) (lf 1597507) (lf 8121098345) (lf 8264979100320919928860)) (node (lf 86322065875085) (lf 8707854109071898083468) (lf 974903) (lf 1008906379606097974)) (node (lf 819750800901554310) (lf 16577716375) (lf 3309867) (lf 1008926170815397978)) (node (lf 1532083) (lf 12986944728738600517664) (lf 3473785) (lf 828759098794573850)))) (node (node (node (node (lf 1597603) (lf 7010555472807673069606) (lf 1597603) (lf 1597603)) (lf 105015642841239) (lf 1876195) (lf 10470121500)) (node (lf 7748434236364146507923) (lf 117111747289221) (lf 7584194661) (lf 1008892085954936860)) (node (lf 12819112095) (lf 16040714439) (lf 1121531562716496056) (lf 125358016593996)) (node (lf 11068532865974057410572) (lf 12765570287955625000986) (lf 3211591) (lf 6125012668180596998164))) (node (node (node (lf 1155211) (lf 855785096081817648) (lf 1155211) (lf 1155211)) (lf 105015911211163) (lf 1062977070778040516) (lf 13691347020)) (node (lf 270357) (lf 99739700883462732043010058) (lf 131407076245678) (lf 7822338316140471222316)) (node (lf 88521290514576) (lf 14295916739) (lf 3318163) (lf 126458870415456)) (node (lf 4228243495) (lf 6510321693) (lf 3440987) (lf 8560262109091584475156))) (node (node (node (lf 1187979) (lf 1044942878038360132) (lf 1187979) (lf 1187979)) (lf 105015911309471) (lf 9076843046387410583718) (lf 126452897808486)) (node (lf 8043618172539944263818) (lf 130306155323595) (lf 1859795) (lf 12214730806)) (node (lf 15235113123) (lf 14564352199) (lf 3326223) (lf 8412724216084984234060)) (node (lf 7583703087) (lf 6510338079) (lf 3342703) (lf 7969849206241004863510))) (node (node (lf 11879456909) (lf 13356277955) (lf 136355080093924) (lf 123155772080156)) (node (lf 720662262378037388) (lf 6376005711) (lf 16712130743) (lf 125356808634426)) (node (lf 860199) (lf 1108004269683425430) (lf 3359031) (lf 6272559594774731063308)) (node (lf 12282388643) (lf 141302345490641) (lf 3219847) (lf 828753601639006240))))) (node (node (node (node (node (lf 1138821) (lf 855785095008075808) (lf 1138821) (lf 1138821)) (lf 1466517) (lf 141302345441489) (lf 3473789)) (node (lf 1204243) (lf 14161600707) (lf 15906660523) (lf 7822338307344378200092)) (node (lf 1302559) (lf 6375989319) (lf 13872496543863466164312) (lf 8265060181606887161914)) (node (lf 10994520702000933650442) (lf 6510288981) (lf 3522875) (lf 7010456379322219577356))) (node (node (node (lf 1220741) (lf 909828290939273254) (lf 1220741) (lf 1220741)) (lf 9076653869361651925142) (lf 15504007331) (lf 1116987274648551468)) (node (lf 14295408787) (lf 1026937276495052932) (lf 1941733) (lf 102266124582956)) (node (lf 12819095703) (lf 1513271052884099148) (lf 2105581) (lf 123159530176596)) (node (lf 15906250925) (lf 999920078253867162) (lf 3195211) (lf 7010483405318030360596))) (node (node (node (lf 1206988891270258698) (lf 7969849220534656024624) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 102816283967642) (lf 128108608643271) (lf 15301959780)) (node (lf 50031738740763) (lf 120410282221763) (lf 13577312605488510992432) (lf 9150539918246993887276)) (node (lf 123156108116112) (lf 14698569923) (lf 3383707) (lf 136354743648356)) (node (lf 12819243183) (lf 14832853205) (lf 3408225) (lf 828750302432985110))) (node (node (node (lf 1302667) (lf 1044953873154637912) (lf 1302667) (lf 1302667)) (lf 105015575691422) (lf 7047274597) (lf 7822194192156302082076)) (node (lf 15944730714125) (lf 114912724033677) (lf 958565) (lf 8265096208204882935862)) (node (lf 15369347205) (lf 16577667271) (lf 3391773) (lf 981901274516242516)) (node (lf 97318457409680) (lf 1008928926708908190) (lf 3482023) (lf 7010483408616565243930)))) (node (node (node (node (lf 1204359) (lf 7969849211738563002400) (lf 1204359) (lf 1204359)) (lf 34638307581975) (lf 9445746397716005191888) (lf 3383707)) (node (lf 10403094675) (lf 1613893) (lf 16040681643) (lf 8412670146501176623132)) (node (lf 4228112411) (lf 14027448519) (lf 141303956185305) (lf 954865383100809274)) (node (lf 12550774955) (lf 16711885013) (lf 3440961) (lf 882806691430170636))) (node (node (node (lf 1368199) (lf 1044936279760633894) (lf 1368199) (lf 1368199)) (lf 16711622839) (lf 107598678076773038304280644) (lf 981884783653765174)) (node (lf 14295408773) (lf 1468229558850871362) (lf 15906480301) (lf 116559775957036)) (node (lf 2214846493) (lf 123159329751244) (lf 7449862207) (lf 136353669906516)) (node (lf 1433647) (lf 1810525) (lf 3244369) (lf 7969741118750436147220))) (node (node (node (lf 112710479093893) (lf 8560262124484747264048) (lf 112710479093893) (lf 112710479093893)) (lf 499741) (lf 135805324288199) (lf 917515)) (node (lf 102814874558611) (lf 8043708269824413548682) (lf 974931) (lf 102266795671606)) (node (lf 1400995) (lf 102762974726248130400632852) (lf 3260685) (lf 8043735291414593568844)) (node (lf 16040452267) (lf 15101305037) (lf 3424613) (lf 7969741119849947774998))) (node (node (lf 1433735) (lf 175926021685280) (lf 66528037642341) (lf 8264961085922410414108)) (node (lf 85837127663781805736280084) (lf 8707800064226900869260) (lf 8121147495) (lf 8265123229802647207990)) (node (lf 6912663591) (lf 14967005335) (lf 3162411) (lf 9150593983432754987092)) (node (lf 11879678096) (lf 53332690018385) (lf 3408249) (lf 7305658335394219212826)))) (node (node (node (node (lf 1597579) (lf 7453250308979743342630) (lf 1597579) (lf 1597579)) (lf 105015777091735) (lf 1859683) (lf 3506559)) (node (lf 12013723795) (lf 125907840311491) (lf 129757540335786) (lf 8265123215508996046876)) (node (lf 6375858207) (lf 14966972619) (lf 1153058410315186392) (lf 116561923440716)) (node (lf 1417261) (lf 52233044189211) (lf 3547567) (lf 6493929535256949604372))) (node (node (node (lf 221195) (lf 8560262118987189125158) (lf 221195) (lf 221195)) (lf 11584834534455804051498) (lf 15369789637) (lf 918836587893719098)) (node (lf 188437) (lf 15503843527) (lf 7449927727) (lf 126455380754476)) (node (lf 794657) (lf 6107603027) (lf 17249018081) (lf 14630649946)) (node (lf 3154468903) (lf 6241869853) (lf 3424597) (lf 8560081965106489327636))) (node (node (node (lf 7527046280383705464964) (lf 1044939579503476798) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 516151) (lf 135805726941351) (lf 125353654616164)) (node (lf 120409073868947) (lf 42336231399437) (lf 2023651) (lf 123157516910646)) (node (lf 12013854883) (lf 990910679573217428) (lf 3244303) (lf 9150539935839179931724)) (node (lf 1450033) (lf 14832738461) (lf 3424615) (lf 882806692101259286))) (node (node (lf 1695919) (lf 4765294659) (lf 136904835916005) (lf 112160655638556)) (node (lf 88521223348365) (lf 1695823) (lf 7986798647) (lf 112162668904506)) (node (lf 1035923583015338118) (lf 1108007568621060294) (lf 3391789) (lf 101166881873968)) (node (lf 1466531) (lf 12986944727638820388896) (lf 3506553) (lf 1044936278955327514)))) (node (node (node (node (lf 7158066364012550996100) (lf 7969786164642314584102) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 105015642742935) (lf 15369789635) (lf 11543830572)) (node (lf 1220629) (lf 125907840311429) (lf 7584194637) (lf 9150593952646429409308)) (node (lf 14966595743) (lf 16040845519) (lf 893021) (lf 126457528238156)) (node (lf 11879686315) (lf 12765561280206010400794) (lf 3227975) (lf 6272586620770541846548))) (node (node (node (lf 1269899) (lf 882806693846089776) (lf 1269899) (lf 1269899)) (lf 102816351084699) (lf 1892455) (lf 14228185172)) (node (lf 729109) (lf 12175202411205714526218) (lf 62129856946225) (lf 8265060173910305767468)) (node (lf 1008894837821505680) (lf 14295916691) (lf 3350935) (lf 15033303136)) (node (lf 7449468967) (lf 6241820749) (lf 3211615) (lf 5903651740395191353366))) (node (node (node (lf 1187975) (lf 1071964475802632260) (lf 1187975) (lf 1187975)) (lf 860289795624386718) (lf 9076870067985174806694) (lf 1117019160485757030)) (node (lf 8043618172539877081226) (lf 114912724082829) (lf 1859763) (lf 136351656640566)) (node (lf 1417379) (lf 14564352151) (lf 3195163) (lf 9150593979034708475980)) (node (lf 401453) (lf 12913153249393756454942) (lf 3375473) (lf 8191210135125922136086))) (node (node (lf 14026940557) (lf 13624713411) (lf 16644907238) (lf 125354795368476)) (node (lf 990879889489084564) (lf 7449747535) (lf 2023655) (lf 126456320278586)) (node (lf 860209) (lf 1108007568620961942) (lf 3424567) (lf 7010429357724455305228)) (node (lf 12282388627) (lf 123710025113761) (lf 3375485) (lf 8560036935707285307424))))))
set_option maxRecDepth 524288 in
private def p16464 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1f0408a87f88f87044c08781170f851f7e088810f0fbd258e2a5859c8623047c041831092c3108c248495f87a204121f1c3e306820e9220ac4af05e50e861d0887888231054294841092bb02640fa80d892b7048405a495986820f141f083a492af05ac0fb820a92a70b640254939894e24e204dc0d901ba026c1d2492b885624aa143c289050e138a0d4c8cf01ee06a44a94559807206e42ac855d0006168c156455f807206e42af4559807206e411a855892ab06944674953912205024a8c08503d9253e17e8552929b00b40938078929704a405a49498952125a4a3c41d08792476016891c928b071c44b494383f6091a4a0c4bd127f108c24b493d84ee0ab2471c127005a238a49dc601054d24a618f89289273107424b49378846117249ac2d9009124ce10284e29263018c0308264835706ac296492f82a605aa487c553121d24a60ea84bc923307d4123444f86e2113a064c233019124162ca8524915312742d2486d895214b2305c27d054d180e292859504dd1806141828109c50ba601181ab05d2015a2fec1110aa517ee0ea82668be703dc494422b8a060892111c22309b608aa227c031089d179e18089188bbb0bf448245db87ae22a22ecc2fb055d032601b80c8809700d4025418580720612065c0370195011e01a8046857f00ec15f42bd80760af2160c03b0581012601a8048869f13a41a741878072061a284c4e50a111436272850c869b13a41a645d7849a21b2219c4e7086510be273842e8863139c21845cf8be6175a2bfc5f30afd15b62f9856c8b9717cc2e745a58c0618022bbc6030aed159e30185668aa717ec2a945978bf616922cac5970b29161e2cb85868af7165c2bd45c98b9617222dcc5cb0b7117462f385d08b1316242ee45b38b1216ca2cdc5890b3517162e285da8b8717642e145998bfa1662292c60b0a49182630485248c03180429246078c0e1492302c6050a4922de1ea88b682b313ec0ac42cf80860b3a02bc03d00ad05d6017817482f300bc0bc4177805e05da0cac04103290ae601882b8816b00b405a4055807a0152029c03d00a521e601f887881b700fc06d40d9807e0362471c1d511c524b608d856b805a15aa495c429003d15e62f38578925301ec09e4927805a046c05a4925895e0baa491c43b054924861f3891f86820eaa2b9c4ab0359158e2b98562923b046c03c4571829a05aa2acc571030d016e2ac805a86230c4403c491b89820c9a48cc03b0a7e24422aac05b0b4e1552131c4e504c5245e2ce85a78bfa169a48ac041038601e2489c06503d9244617c827b055d243e2d58326921b235c023455d8aba016a485c061121301cc0f5489587e222522a9c55300b5241e0568358920b0fc4194490380c201cc0f645758b8a15d2480c52f098d168e2c485a291af235c02d48ff8aaa016a2afc23500b6157c064489580b60ca444a855291fb23bc13948fb838e0992465c4e5119523e612681df04e523de124825504d9161630185848ae717642b948f583a20992479c5b30b121542478c07d034a079a46dc03d00fa069446d48ef8be2163a476c5090a4a17bc30186008a17139419b83890766142a465c4ed0a1116ee30185ba8c1f0794136458391ce160c30788ca8be317cc2f8455b8ab6016a2dac6030b6923ae1c68356917f09b445f858291d3119444348e783e2096411c48cf80f6233a472c019001205aa471c31300f1234618f83e68ae3016c46885708adf17ec2b748e18c1e160a46fc083081205122a5c5fd0a9523762ff85348c1b139446385ff8a4a17fc30648db8046014a46cc5fd0ae1235e2a985fb0a9114fe2d1805b0a7e15722abc55700b517ae02d82af0aae167e2f5859e919f00f407b88ce91ab17642b148d380b6155c29dc53b0b3e0ab22afc55f11a317f42aa40dd807e03722b5c08d016914f629e856a81bf00fc04a80de919f008402948cd805e07440a6817490fb00bc0e8814d02ed179626385418a8217922c0c03f01bd098e276887c84c3098c03982608a8b01d413245438a8a16020acc38f0a35055e0ab815909c5142e1a785b90a16150c2fb48cb8b1609ba464c0c501dd151e2f685470c1a231e2768534918b07cc10548c389fa08bc28d45938b92150c2c9826e9183054c00f48bf8a8e162a45ec58b1177151c30688b49173053c011816a916f0ce41c788b0916b13d429a48b386720f54458c0ad06ad15f6307857c915f16d430185c6915b139428545b78be616da19ac4a907920b2c175432f865e019419a48ab89ea095c10848a9879e05021bfc28506fd229e0328075027d229601884ff0571113e15c8447089e138a451c06b00e2007a450c5250b9e17cc302415382a2054c271489f89f6145a44ec11b0279226e26b84dd06f5051e04680b08283051c0308140913312bc2964897810207b244ac5fb0b55224e0e484bc86ff010c18a82ce86f30dfc26c837891231034202852c911f0dec1bc84ff061e00c413e82b8911b149413686010c061632445c16902c2007a444c3d70a5917fe30785fe910f13942848431110b17bc2e6c6030b99220e0cd85250af2179c3034881895e0f3c296487f87620e7243ec5090a6617b443dc60f0c1921e604d80da90ef1394278850a90eb0cf419f801e90e712840f184c890e307c4129886f849208da436c1e30942066a283c4e50a0d) (q (ReplayFast.packedGroup 6 0x23f647e88ac94d313d412b853294cf13ec1bb4a658242025406d4a1d88ee28721cdc3370735298e1a284e294c30d14059898094bf01cc0a24a5d80de007a52dc13b10ed270e25989c294b3046403c4a578b4a17bc4654609826a1822519c49d0a49141e2f7850681df04d407749db87a2276a4ecc02b1245157e087855e8fff0c1c519446588ca27623fdc7fb0ffd232612588c8931f0f244c749c1838e2702529c3cb14a50af617c82bc942304945084a2b824a28aa507c3d7141d26de23189b694ab04ac2fd4973879625ca4adc09512b525e625389788f7f14dc3df43a1824a0e82529c0d3075129460698a4f874e13841234a4d83f608924d1c467094a268a0bcc14d02f1000600082ac935b26b42494a4b89c208a2524c1f50485277e0a589de948f140420d8458948b11d4235874a948711d43a34a41893a10cc51fc5cb098d28f60a7816a94770cec1d34a39824a265a464c3b7119128de213801e857b09e416982bc946b112c18e45f3823617ca508c3171421184e2548429059212422e7c1f313c1085604682150169111625985330c2615fc2e7821109a61112029c02500a5166616c82fb04ee24f42ce859f0b3216bc1498387064928ce01b81110a7e24f2217c4a3085d2766277841913b21422518c4a3110d28be1eb8104945b0f4c1ac434d87660cdc1a646098c120fda515c3a301b528a626c84e10459289e1ea8a1e944b078c126827294470f241784a218a96011a50fc33906b1287620d843c943715042ca84c70a4209b250cc5a7057d285e25982571385151e2a388ca93d7034c4f5479d87661e7250ac4dd09ae0df24fec4ff13f9284e165849094230e8c1f34a0f895e014417a48c784aa231a506c27b0579282e036805f028a2812504c2571169281e1dc83f4940b00b43d24a03876223724b1c9630091280627e822f13d927fe0f2827293fb00c4016833906f91e963d280b9017a1e623d2c7a5016e1f1a49bc031005e13e449b49fb84ae22d44fcc26d13ef165430c49f58796034c07f49f380de017c0f647fb82fa05fc3fd49f1879614b24f7c7b702fa1eaa4f6c02f005a07cc11449eb83f6090a4f4c8a305710c7618e82b88fff20140bd87fe93cf01d4032814493cb09fc16749e382ae05d22adc1150ab527861a1828d09c5277e0db817087c703d44cb42c387920b0c1f145c58b8a12e24eec13b0a19276e080895f011e16024ecc5ef0b9a10ba4ebc33913ab140c271438186820e940f78380931f0b2c179493f8a060dda1cdc3b107b60e6a475c4af00a206b22f1c043008224fa2e5c5cb0bc51f9e021803f07960ea23f2c01502e91f8e270820a8f7f0e444c745b98b720d323bfc3d705e11df625885328c0f1df43bf82350c0d1e9e01e803f07aa02b408147a3879a23aa2e2c5c50ab51e26021804112711e1600a800702d5181e01e803f0c0e1dfa3bec0410f0a1df407280e70f451df63c2803d00821df407187888f3b0cdc1a74795808600fc1e3878786760eaa3c0c043000e010400a87868c0f181c10787950f7e03ac3c0478388e210c2303c03d007e1f8c3ce80eb0f0517962f286068f3f181c2e8842e8f0b00f4020803f0f0a1f94075879e8f1706b42a1c06900ba07b2109c2130a8614222ffc5ff0a651e1e49c816a8eff00f401f87870efe1e9c073878a8f0f1e1c3f345438a8617e24e9c33305e1247e021803f123d1e86009806701691e1e3d080eb0f0d1dfe07180e50efd27460e5815502ed273e0e289cc82bb056c0ae84e28b8f16ec2e383f4939b05340bb49cb879226624e4c17f105d271e10e80b4938b048c11e80d8938713cc29949c1810226fe08e8078937b020408f80789377070c0cf89b9829e065243ac01b134e21d405849b7893a268a442c46f08662214284456f805a15ba4b9c34112e522c61e8838d067222c24dac02b127518ee31d82910c890db61b68230936709340f1888c9363131c4c9c5410be90db613081f5132613ec130811d028a14dc09e83d10a5a0e4412380d3019e249c133807703aa0db41be84dd068626b624c84a9059d0db627d8145072214dc09e83d10a2e26b4207836d135f138c2238289057126b60a28537027a0f4429684a9066125960bd87ce8adf00c41bc430585aa0122160c3990579031e18281bb05aa01242a4856f0b2e0afc160800312ca031c0c346098b9218224d5c4a9092526a6015801e934f10944c8c50109c507be18a899083d307bc03181e8934b05bc41049a3883210c24d0c3f50b92185a4cfc537079a14b24cec3cd06a9266e276850a93330d041d34997811e03624cac3d11315264e08e81cd839a099a4c8c2850571263e27d851a855712ac29642a18542002c155498d80fe015a151c27f0545262e29b852c93130f6c1d883f4930f0f1c19d835692b30b2c4ac498581a62462268c5b50b9a10bc268834c91d70ce4475498386760d624c0c503070125fe281822692fb0ce41ab497b831e091a4bcc41d092125de1e482cb074925d61e5897381a60e9a4b8c4ed115925be0e6826491c30a3c21740ab81560d62210c421083e007a1cfc3b3073d04ee477826e827304ec09c80788acb23842b2496d831e124a4b5c18f048125a60c7896783ea09021cfc337073d259601d83050aa51fe601e807b00f11f7e1e483aa8f87009402a47c18f8204343ef47c18f86) (ReplayFast.packedGroup 6 0x10ca5acc2cb14a52c2e0928b0a95f30d0457c4b578f460f341c6898d80520d5211bc25903e208da42ac2df004226321acc3d506b1110642a844110412d564388253117d2d4e207808308252d4627483c10b49264e4c984c88fcb1f9403c4b4f818202e43ec4b4d818202e43e84b4b8116032a5a4c15d03292d1e091823d01352d16250849d0d692d0e030807506612d060f88238967f049406c459b8b36154259ec4ab1329072e33e83db0cf505560aa81cb02e9286e25989c308d6079430a8a1b0c31224e0e4891311252c962538b2496770b2c3ef4ad58a6e2b5259cc59504e12cde05688c4862f0c5c1674a77849e29da59ac4e109b60dea4c3c0ad130d2a8e0f98aa296670b341d24b019602270a598c4e504960f0c52b4b2f80562bea56fcad715bd2cb6254888886230c441878376965703d406d4b29860209ec1564a2b812a28aa593c0bd01721e5a592c41d092528ee1e38a3a8a7b108c4b641718a7a05c2591c3bb0b49264e4c98508964300bc01684df09ae08a2108c1f104a6084258fc1fb12d527b628089ec95b7106c018802f15b52c0630885cd136d25b6255896c81df093c0774ad589f62c7a566c3cb160126660288ad48d2f0f2c56645d38d2e174a4c7c4a9131d21d61e28998874f0f2c1d34559803a21d2177c10f0ab10bb6177852b05d92c7e1c88516963b0794446413b8276142258dc1c913791ee63dc80b70fb12c661ed88b4951700fc01e8a8a962f00f402182f2962b02cc1be831b06f52c4e059822895d72b945754a5d80d2297222bc45709c52c461ec84128e2f1c5c1dc83bf0e350806280845c814b08041ea80a5003d2c3e049810294bf018c52f4b0d83fe1602576c01f019e2a32549c503152516de0b48aec873716dc1cd49a783e6269a4ccc3e11331298e14c833d06b11d7e27f8a628eaf1d7c3b783bb0ead1d7e1dc83bf0ebd2a2e02e806715152bee0218afa961704ac1214b0984aa08e2583cae513a92c1602e806903cd2c0e04081449603028c0688102874f03441d349d58682275257fc1c30392124a57ec1f504152bee13f801e95f30a2c1674a9795de2bac54b4a91849a2a4257bc1d102ed0c6e18d82b895eb092412a826e95e707cc1154af18492239a577c1f313a92a2616382ea814b02940678a8895db222c0fb80a304150d8e12a86ce86b70d6c1b1815295d7140c53141f98146007a0fbc1f703f2007a572c1fd15c92ba603a82b895cf0dac1af84e295cb07fc00f4835909205ec41a4ae383a605da1c5c38907161c9a3a0c7410e5d2b86281834503fe138a56fc84302f620ba3bfc0510efd21be12a886e95bb024404984e295b711dc27c845c95b304741324ad782fe05f440d4ad587ae1052569ca450e9211b43a640fd828a03f24fdc1e513f5276e04b837c809b04e403c804d13b50e9e1a483a684d309a413142dd85ba14b2568c4ff08b52b3e1be894b06ed2b3606983aa8ecf018c03082668eab1d9c1da87549597060c2eb472385221c8a564c3e112e515ee2bd819c865b169c2d6432b865a0cac03c46ef87661bba563c4ff09c628de2128a36958b0bd400f4ac381a6090a560c29506b10f96069897307ca073255fc02b125d066e0cd826c957b15dc2c64abb8686109443b4ab98682138a55bc343134d2ad647983249567165c2a44ab18462082a557c2910e412ab6148871a954708bc5514aab84ae09b2554c05b0b860f7a360c24d0d812a9e06180fe954b0e3c4be49a1934214d2551c0ad04152a860138570953b079454e4a9f83c22a7623884c68ea309343a84a9b816e1f422eac3b90d1515ee2bd85d495330ee41d887668ec70ee41d8876290e7078c4398a9904d9172e2e584c8833716342bb819a8f0f0f54069878693c7074c4f14a998a82164254bc34311152a56128818312cd142e04f850a94a3093409b8a510a492a4e1a184e28bcb078c2f245bd845e23122dbc5bd0b6e0d320e6c247039a090a3b0c1e5098d1d660ef84c68ea304dc139474f8eb21d3a02bc0ff020601ec02b474f8ea20eec1d8874e8ea31d441da87609323106c4c847178e2e0eec3934741870e1d02222c4f50889223e496888e9523077c13649d3807a010c02e806b13a52a3e1008240920f0f5419c890695132a24121811d01fd2a36121824500820802101c03f00820912100c2010406007a545c14502012a2607f810300f60512543c8a300ce0f9a542c4770a3927e64fc8532950726c44654a8186720e3c1aa44c5896611a42624a678672299a077c3bd01dd299e1c78a6685eb140421384e282e7137426c8172809f0f4c027829d05e929be0fd89d682e705cc22f48bd851e0d6243bc4ff09c50fce0fd825b04810fae12b887707e60fac45dc8bd04dd21de12b887714de17b41f688ba8dcb0f1c19d802b004e0d62360c1df11191a3637283b10dcd1a2e36083b10d85174e2e983b1076e1a322e9c761077a1a2a2dcc5b90ba51a5e1e0869694ff0934537469787660ee434b4a7d80560a9a3acc3b3077e0ee43ac466f877219ba474c41909de23a253dc501045129462ca88f88d130f2c52846878d1229ec34383bb0d1929ee1de83c30ea11a261df83b907821a2253cc1350c0529de12b826e914322842184a7589f2117a539c4ff08bd29c603a826681570f4c14e80aa94df095c52d4a6d82460992535c343003d))) (q (q (ReplayFast.packedGroup 6 0x8ee01b85fc8133048c11d8098913729e444d47f18e3a0f0c33f430185fe1fc201cc0390362155a175c301122e2ca2029c2f100a60baa5c6c2cb12812d6e51a849090ff0e3c5ad42398b0a16ec11c84d510fd160e12985828e6319f41db873097172b9400f842b13ad2e2612a88ef84de23bc4654b538166027253cc31b1429104e209811b14f12c4625d89608c1700ac21d860a9177095c45d499d8672267253ccb53027a104a4fbc12d16211f2e1de8a788ce7095433947a98f5202dc3e541bd93ee25c20dcc1bd0372204a5c3c1370cf92e1618d837c941b096445a475989421d624dfc083137d14fe1d9853e874b0b1c1d2491b85fe246a4e4c17b13910c061808a0c97070b4c40b4b7385f624f245cc1a11171237e08d88de95830f4c5604b5781ee2dca4a3c4a7128d2c2619c8b5681bf048406f42e780fe0b9a2acc0170ab1173e28185ce90e709344394a4b84922c222eac3e90ba9230601388c089b31364525421b87760a441c2821a82530e3c0948158970313ec1c78516881f04d42074b7f93a209021d0c3a106f9281e09b8387140d26c64d8850894af139452b44bf897e09b24dfc313137d2c761278b1c8c0b093c302488f911e26724fbc8ef15e9103e50489f714ed0cc65a98331081d2df611580b4947f078451f4b7b89ce13a4394445f8596117c1a480b1005200844c741cf892e12440e784bc923300a448c488f881e223c2094877883621da567c37d011a2b3a0abc227045207440ab4b798ffa2dde05c87cc919305544b3824703a2048c1334565818a092c0988253119215945a0437783ca210a10ac33d067e222a094c33912fa0d5401482a500360a0c13e837706fa04a405a821513ad199e1de86668b370bec19342938526166c024477d882e13343be849296eb286426e8b3a93df27bc22d4aaf955e1cb24b1c963122128de05480a3146d0b3e18682ce85830c0c16040ff8202008407f4ac5804e008c0814a6b812629aa4d3c1f3134e2b1206dc08f01b52dce03d805580420152499c9330a312dc61a483471115171e0fb84e2873b0ec41ed85c70739284e2548a1296df00740ca81cf0c2528fe23884a1096628fc4d1457b8af610c214ec29d14592a5e0f98a9696db04c41378595078614925b5c13113b920ee42b883b046a1fda586c3c10cf51ee60fd8b0c8f331ee405d80bf0f312d3e57184928f632d3c3d84b5b86722d6a5b4c4b116492d5612b8a9096570a3c2194a758956063c24b4a47803e10ac0c98a19859625223b7c7df16d2058c0af801e8d2b1a541e083bd0edd1dfe257877e93df137c26b8224822f0bf408b8552937f07544df49e9811e2caa4d9c2d50732032c46a854f009126a62948104928312a44b0491d82ca120248ac9f31229055e0ab817683a7074c4e647ef84fa28d20c3c8d9030d115e21184e285eb114c22b41fd82161fba0b9c1fd02e60bd2157c30908860aba487c39507bd225621f82b08ceb19d4192483384922d5240cc0811239205e17c8279057d205617d85af0fe7167c49e47f18982243a3f7c2fd11291fb630089a88fd3018c03284bc8987130c194474186120ac21c5c38b0e811f9646287d5804e02c23e0c36706ba138a3d8c80b0f4302ec3e347898a060dea3c0c3d705d519d650c85ac8cc723cc1934609849e182232dc2470246090232bc42314e9181e4f7860702f61ec204cc09901b10d8e12b83628c73093c12486708c5f093412786648c5309544ed4015867221da006c2550c69001e3c4800d002a001a29fc33701420d3a00ac4750cad00362398007801a005c0098007002a14fc4f4461d8a522a2a29fc53f0f01181e0be817f0f5514fe25585e288b312bc44441ad89b6137c22c4143894226ca019c80701721f52006c4610cb6003401984fd00d2017401e8041045e07b40d685188067003427e806b00d2017402180070082005423081e7045e146456b816b0a4e05dc4a08a46801b1f7c01984610cc61e543d0806900ce099c006806b00ba1f940218013000e00fc29f83ab078a0f2c0a1862d0c6a187405886068a7f0d043314033808600fc33a800d00ce01ac02e80690fca05f43f982670086010401f80330fd2205c40a83990c72094c3174033801a019c035805d00d21f940be87f30f4200fc13387c1008600cc31487f10fde1fb418181b90a7e2ca2314c06900ce099c0bf817d001a01ac02e87e50c5207b440e47f380d2019c1338041007e206441986290fe50996034806704c9196e3c4865a967f15342cf8b2893a712b44e94943808200fc4a14609877a1822132c7df04c918a611a82570c5124661a982a68cc701ac0338ad507cd06b629381ac8cb7198c32d47df808200fc48c466388e2198a33ac341075910f6256843c8ce71f7c33a83b90ce51f7e1de83c10e150e9600d83470fbe2cfc1d2469f89f614e234ac69507721a7a347c3bd07721a3a544cb6b03162a3a203c33b052a26742038a8896d7007c06b8a8c96d30a541638414910b2bf40138b5c8f87127444242e785ce1f0a5b3cb2905aa258a09dc4f102752d96280822c96c712045684b6189562d7e211849296bb063c0c9816a947320bc3ed820f10ad276e124888c8a0f276c567445f8fbe28e41d2421b89a2141a0bac4e308be055c0e8821b02e92d6e1e9829b06a92bae575801e96370c7c58d45cb8b96) (ReplayFast.packedGroup 6 0x79455546798db62e3436843f787ee1c8c33c476f86c609842c084810462215a3b0c1e315551c9636983b30da910be2178b450e891c8e1e083b70e491c6e3ee80b9101d1a9e273879e8cef0ec433d46618cd60ef436b465f813a0a7400f465d8cd60edc36a46598cb20f0c1de871a8cb319f41dd86768caf0e6417546538ca60b54169878e8ca7216416c87908c9b0c845114649849209343534645815a13845584005800a1ee21a3c005068d0c2600283088c8700145c54641800a230210ac005042918fe00289be8c7700145b84633800a29aa318c005158d18ae0028a368b8f00142e34627800a269a312c0050edd188e00287ec8c3f0014597461b800a2a22210c005084118560028a8e8623001418845fb800a2c6a2e8c00515d9029600280a48b73001457d45b7800a2c1a2c9c0050b6d15e60028a9683ef00140fb432b800a0caa2b7c00515c90136002804c8ab3001454644eb800a156226cc0051379135600289c0899f00143fc4139800a04e223cc005111501e60028078803f001400f446f849e04c41394445849e2db2220c1f912d910be252849d0d71026e04d83a880230efc1488011099a133c2dc842e87ef0ecc58643e18af2174424e85d70862060c20b8492878f1b7423786de87030c7c490434f89520b2c50c8495084624a21a6c97716b213741e482cb14322d1c1d4434b8e5e1c8c3a342ad800a0d1c599801e851700141528b3b01ae291a10dc4e303f30014495407182c601c20f6c18316d1079e4ad83808317164c1fb40dd83160f5c02880dd05020a2c20a40dd800a2bb400f823d161d01c6002868912ea062c1a3406f823203c409e405f847a0372019c005015207e2016c16f08d61112002c033000a079c28a8653000a00cc0f38515005a17ec1288461070614342fc85951522187c002803303ce145448e402f878e260a016c0050066079c28a8479005e00b40b28622805b00cc230802f0cba00140f383830a2a197c28685f90b2a0794037805f03da00b45128209164d00be019800503ce145423c821b143600cc00281e70a2a11e410d81e5005a01bc02f81ed04122c9c0b2823103e601c40178251045a12f45928183055a189c5128abd0bad0ab601981e709d607941c1846111fa148425989b084370014104803308c200140f385150cc20e0c28685f90b2a01bc02f81ed005a0d2c0b28b2711f21892107ca9b0f69080605f80bb0f2d079e4f9800503ce080405b820f04121ed2107c005005e05ec10487ae840300bc01689650fa1079e0f381e50c99079e05d80bf000a00b4104879680db1f1405d8802806701b402f806f0402079c01780050412181c329861f03be00cc23a864c80db080402f806f03ce2b54036420184021932036c06d00be00bc3218145026e1fea100c4ab02ca0794017806f00be07b4002806d005a08243038b27040200cc3fd8475028a04f44ca8658840301bc02f81ed005e181c01984710c9900ce01680b70fa500c617d82ac8023128c10d400f83ea2b0a002c615005e00b43298011051e080400282230c36093c0988b790f8e1e84019862b041e296a002c005005a0e4c3d840058c7e281404f8653006200b4007800501620e244b885ef0b0a16d41a6879d0a46190443a8ac907c20d0406186331302239c315434d8b0a16d43ce834f0c82135443a8ac90186292c319420180220a3c30a865300da017c0a2813d0402088e05687e306b10806096863f071200cc315820114fe187a100c28f02ca18ec2578891141d00ce017802d04462c8412880330a42093430f89ed02ca19244748644806700c4017826f13ba163c23085f1040222b4277864880230044590802d005e13645774011805a004432280330f621854329862b00da017c016812d027a1e64056802d09e200bc31f8389069622b43ec882b0bf2083c59c434b83be059430f4033806604b430a86530c5613c41c188ad0bf216542f785b500da017c0a2813d07f60d2c31f834d0c8225cc57a8632869700cc036805f071a0512019c62b00de01b4016826704ae00ca008c42d069618fc318862b0c2a194c037806d006200bc1338257002227f42b7864907b211042a34011802224641c68a0a8c6318ac037806d005e00b4318434b8c5601bc036802f005a0044002834b054e18c641187d7041e099c4294615940218c4315893708c21934322849d0cae29a430a85410ec1195e018802f096212cc32b86488c6318ac037806d04ce017c56d81ed134a18c231dc63b0c7d269612b8a388c6300bc318865d04ae269251cc1e5107924de037806d04ce24dc018802f0c56191412b8adb14b228e249bc9370c9929662208648926f24dc315864908c628e6017802d1471278e50984dd12ed17ee017802d046207cc5b24245831e25ec12284df03f604ac2fd896c847f138c11f8b48835b137c26d84e108ba278c0d64a438056255a37bc6f706461c02479c2d500951ee601f8a588b0316042398a430e8916063a6847114850c5618a8af887470e8c3dc82410b010dde23a83768bd70be416a832511e6012a184ca9315d50b7618485ea85b70b6c16e434786920d1c00f4b8f84ae093c3014a2194421672209c2ff09820ca21e2c3c50a6e0d0427d83e108260dea53cc41d1622073a48bc14b036e06120c6c4ab0856063424948ed831e15ca2fec4e511d9)) (q (ReplayFast.packedGroup 6 0x1c2647287088f63063c23c479594da2b640804791803e18cc046837a8ee7105c47047058e0a01040fc87b1003d1a663ca86988e2b13343de4609863e073a2b1caf10f2221c2084c3230c11032e084808b0196158c48b470f8e2a0ee4387470b877e1c2a372c6e50ed71dcc1d9876a8faf2a643ba83b30ed91a660fc86988fa30f643e4c4b113c507364ad81cd024e090a05dc0c101761f22005c3530016083a034c42b00d1125e2118b111372125a034c1f900d2010438242b38566073a3d7c07714e1123624f849d0e39120e2148b6f0f5101a60fc848d090601a43d747cf8a6e146a18dc31b16691ef627388a08f5f10a438288a309791ea61648948850f0a1c1be47a782be058c2204771955a1c9a2f1c5e30ee111561038286859b07cc082814708a907de16681f68f3711fc56f469d8d3a1ef218ec1ef063a12523c5c37f092102e63d480bd01721e6a3b8c4230ed1117621187c108b91da63af83e5003d1d8e0f7831d12f11d76240857115bd1a960fb86a48eb7120456f43c7878e091a3aac82b01761f32391c86310ba0b643c94709947a1c162498495008607e2107c029054d02c6058817b041d02c63d780b70f9d002e00d800b01611bd60318073027d109e484813e884b137c21284270d4b02bc10541478416009c0a3445588aa08a21acc3590ea90e960fd83a50add1a8e35183b90d491bc6020803d0f151a3e347876307661dc235fc3bf0d7d1bbe1dd870488f3091c32d80da887b10f423c45078446141a376c41b0029088e11187a70532164a374c24f16d51b9e466815512cd189650785b90efd141e0568a4304450f1626d8506870b1ef405e881080d701dc03541c9838a072209cc505027109a63ef826880e31f9c0384011870a004219fc391078908563d3821482471e9c19f405f8246017a1d2c3c9074910f620f843c867b0cf4560412989f604a222fc3c908bd15ee252857a86230f243124301836a0c02035c06b06211b8e16a89628dc3042c4a746d1822226ca30ac2030c2918c619c87a31612029c31846c98dea0ee4376469d816e1f8234dc91f068218c2219c209117a10ca349c6e907721bc2348c70907621c2a346c68d07721bba347c7630ed11a2e48a824086b30ecc3ad4215815a08541ac466f8cde0ee41e0869a8cdf1dac1de869087570eac34983bd0ed90eae1dc83c10d3906f609681bc84cf259c32d826681ab03541d583a909c22c2a1d5c0d50755186e30d86d10eb919b633686e3077e1b9a336c3bb07721b82283c4e10a0d110601981f704150ad615a86e7077a19b21f5c52307d50d5e34784410ed10cfe1ea80ad14c60d5c19f847887871c841e186828537106c14d42b5878219ba0d6c1ad056a07da21bc4370e4517562ea868b07661b2221ec2970879041656e80b08047008c01381048f8b007c2108a928e4b0d14392429b853610f2322c6450f891d6e1df875a8f8f106c2bc47c58a0a291423687488c8b191420d80070af11e663888761883a2b823a9c9d1169d1c962818b148e470d44271471188f2107c2bc46e587620ee43b246d589462c8a00ec01d001605aa368c3bf0ed11a6619d84e280f3096c12e807889d7002c275462d9542082a057c0af0c5919e609b873a8ccb0ecc1dc87108cbb26341ab46458a0a1602316c0a7003d189e0ef88f6839314040e381c913dd186e1dd83b90ea516ee0d98116868f0d1c31344418d1e0f0434c4407849e2d421f2c3430c610f1e04780b0873f108c00a42c5859a29d211cc3230e3d04e62c0876f047204e416288cb0bf216541cf8683026229da1cfc8cb0bf2165412b8263096217c4272849d09660e7c2918722873f050c30286650a7a1a02162c7450cfe093c2c082571196098c2fc84b1096616543a18aab049714f40f186b482731dbc0fa83e50b0204e4056824b047213c416287370f860a3c3228358858b232c2f6887b04ae2c6416288b10e7d0b1605684f10f860a3c51341398b021dbc1258239119617b443d87df14d212c409c87370e5a0ecc134842f0d72093452b41398bda21ec53484b10bf2165450b81390e6a14f4358824d0ec104e612b85ed10f6285c24e8a69096217e42ca85ef0b7617343ef8b190e4607d412682690d5e1acc35b83d1084613fc21984e305220d0c35684a91282124c15d82c50322064c1cf813900662a9a134c1f502c625ec0678440849708e412b876f049604ac39982690b02151a134c3db11621cea125c76f03ea08e412b872904960f94399424b8e8a13941d981430d6a16041318a1b096214f43a142398ede1b7436c83c7093a092c134866b049e232c52b85f5075e198432e83c30a821b9436882390d421d6425884b30cf108e63168239095e2264131840704a2186a134c66b049e1b7424e87990da5092e36c83c70dba1dbc134812b0daa127412584ed015a295c1da87c30da20a3c3228a2c84d31dbc134812b83ea0f92007c0d303ea003c038812b039909a63b786dd0db20f1c24e8725049713b412686a1047209a44d84239896212cc29e86da818b092c12c8b1907b6031411c86108f73180c4fb88dc8f6b0ce41e687b4871b0e344ce47b58f460e3444747b1859a12423d0c3db1405160e45d858307b2030c51d479f8a722222392c72514ad1e661e08a568f2f161447382370f23030c0c18b748f1f108c509871c8e47) (ReplayFast.packedGroup 6 0x295c1db83c312b21cda12dc1290e9a093c0b7818b085e14fc09888ee831704a43a688cb0bf21654127816502621b0a0b7c1290e9a13b412784610c8a160456986dd083a059412b86b903be27e42588ad102b30554592412984b61a0c0c5815902521cfc19b816f0e8a139c3288359086e1b7424d842f045e058c14a425b916e062e094873f03161a0c099872d070e02842e8873702b20cdc0b7874509ce0d6421b86dd085e08bc462834d08bd062e27d81290e7e1cb41dc815907ae05bc328818b0492093438086b903ea058c02883f51276105411789e10f4d062e094873f026e0e1c1dc8159066e05bc3a284e70c06062c217832105761dfc165873682b305bc3a2872109460cdc2738159088a1a0a0acc1290e7e04dc39083bb02de1d14251832f066e139c3288a510c061ae4124870103ea22dc55782a109f60fd411787a702b2202442d89e104ba096c4f384cf0ca50fd6094873f116e1cb41c38137066e1b7400784f50e6e0e0e1ed89a086b304a439f8135077a05bc3a284e7081e29dc5c783db0b16128c39b887b0ee61c82094c3910a6e04a446186dc825304a4341824f0a6e083409888bb07b21ed40948683049e0cdc098826f0b1a05bc3a2872d080e128c21786670e4104a629b8b2d07a214dc19b816f0e8a139c39084a306b21c041ce82490dba13d409483910e5a0efc3dc435982de1d1439084a307a214dc19b812915aa0e445648aaf08c20d641c1824d167a1ae21c1c4e70f7213343534337866e095c36e433784a20954380822f02b305641c78159070613f40fd82270f7e0d941af873f026e1cb412180c3066e1cdc4ba814682b313f40fd8227149a1944304851d0e7e04dc121812102b21cb41c3880b0282279c4f583e70e6e0f6c432415994de11240ac4179950a2dfa0b7c17907ea1b7428981f51192059435c81e903be2b7c40d847702de1d22289c3f504c2144c0b281e88a270fd436e825702f220f40ef843d82ca1ae21fac1790ca208160f9816102d217942ff41798ca208bc27d843d07ea149c28981790836287410281610ebe188a21ec22f08ee14540bcc6dd0e9205bc104816502f21ae40f481df0f5602fc40f43f5845e1b7427a825709f6145c5c08ad507061cb439f8137077226841ed873706821074499439d845e1efa0dec4b309da141423f8ad3073a059409c8745037a10645188720873b13b428485f90b2a17bc2e686510d7209344d181df15561d143cc86dc837b07cc27684b30a1217bc2e686510a0606f435c89a30e8a1d8421e41bd8ca212c429f854707b2278c39b83db0e7e0e74396838907ea06f4341453f84a209544b48700837b0634309865104d201440198701037a28ba1fac4ed0a1217dc2e485ef0b6a14fc374813107821cdc297825507ea25641a686fa8b6f16543074545894a2a7a269c2550e050ea62db80b482fb20d40bf817d10390cb63008640813719141d44053879212a404d8052839f134c0e7877c81ff24e42a289b881bb0f244fa80d312ea293c529810101fe037442a42bd83560cb415e41ab85f20b4c19240578356015a05dc0bb0e35069e0d381e88337077c0cd46c391f227fc35c46bf80ee244a334cb0300e6225a333c5371101071e12081c704cd10465a184108cbf0f3c436464380c2257230cc131170d182627e87ce860f2094183882c8af319141314157918a009c0b081570af117fe0ab83088bcb106c28081f30bca149c57086231439179623b8518883f274457b824082af137420f85030ade055c00f45d1931222bc3ce434f8a060d3a164c3230e3907fe0ff82c88b9713f429b85188b0f128423584b30bc911460f185d487a705343a9429f87b61cca14bc297053e15ba1cec7a3014e0ce4584821a858b10a416287b08737139c36a4337866e0e7215dca0f0efe0a3c15d839a87970c842e5435587961b0c1e08668869f07fc5894159871e056419c865f0a4e14a41aa865d0c8607e42e7827d069e24fa109c2130d7e1b0a148c71f05221caa1e5c3b90ccd0bce4c788b914310a560af82950d490b261a28b5282eb14040f987e5028e024c53d8227089a11442248174852b0f4c2ff829505920684179404f8952013c19e84a9052a0b243c0434f8c12124206ac34f09ba03521d3c4a907ae2c5c4cc82c90f4d0ab61e583a705590e0630989ab0326007a1a7c2cb0d2d03561eb82cb14262d6406980d507010cf61a785d0853b12943de428b8ac6284c2c384b10c3100be19e833b005e0a74145477394d21f445044615831e099a1a7c1930c290d360c78969069e0d32392c42d02711c560c7853d0976099a18fc01b063d186630c8a688c1b0e343b989d68b8b12c45b041cf830621ba097c4e5171e095c446812f039e18340da830b0b890f160f983c48cbf006c3924545894e15122ffc4290f510f9619e865e863f005c1f2400f8fbe003a06ec04101b90ab618f82ac8a8b01dc53c43a98e2a17f218fc03f00860ea20abc0b302ad0c4e03b8544839f139427685fe81370b2c50983c914ea073c18f80750135014e1658a13039e1fa4189805287130e2439646cb82fa207a07ec067007e00f402e80fc8d8b1b2c1dc86c48d7b111c50a42f585ea2b8a21bc24f0f95066e126819a80af2b1402b421387760ee435e41238446048c10a8205086d07c627881f104251f660b1815f0d49)))) (q (q (q (ReplayFast.packedGroup 6 0x3fe065871700e2059c5aa40d184a622fc2b140cb8e2e01c40cb805301961a3406a80ff0d26062406884a9027503fe02980cb0e2e01c40cb868d01aa03fa0c4c07101961b240f187170d1a147c29189b708c610642e6857b0bc2011425482cb0c9a1322068c0cb0dd60ee437940cb8e2e014c06880cb0f3e062411587d700a6250c38b822f0b7a02a405181f9070212c410280710a461a3c442854512ce17a412885b68313032c3eb871700e2065c02983af0a3e08cc3138255090616342c585cd0b0a21ec0e78a8b0f3e08bc2c987830d1d03461d780530e2e247c06884a903121e7a0c6c2091079062627e822f03e6231401381bc82f313dc12b84b313f103fe16580fe82770b2c24b40cb89521d3a028c051131e0344509818d09be135c311407180a605e40c481c904261d5c3a780cb027627ac128854707b201c209dc1790312084c12281c904aa1d3c3ab80530a8e098c1ec84b1031a058c15640cb84261d3c1ca81790eae06240e4805301c2148c33684f10a1217bc2f685850afa074c122825303e221c45788211019604ea0e9c0d3031e074a109c179031212bc3cf80528393014c0e48757095e1e7a0e4c64503920594392868e839307242398258839319140b2872500a6035434983eb0ee61c4c12e8610831305e40c480530baa084c06a81c904aa09a41ec82950d461f242bc429592ee1374145426982f2062427680530baa084c06a81c904aa14d4308858504b6158c351425b8c8a151a0c4c6c707721b320bcc17904b61a8c362852300a6062410980d50392094c307858d04bb16142b1425b82f2062402983af09fa2a2c2de822f0152028c12d8157068224ba12dc1f30d3503460688349167505e60c483af00a61c5c48f816504b6003c134825d052a0ee40bc870c852b05940bc871284bb09a412e80530e2e0ebc48f825b001e1c3c0bcc051159a12bc0bc816302be12c4382426980a61c5c1d7891f04b60594364869304bb014c38b851f03ca11c402882cb131e1dfc14783ca84b7014456684fd03e608bc0af86230f4e0b1c4cc425982ca186a122c2450e161c1a122c3b90ddd06262ea8189048a094412b8b1f0d1909163eb80530e9e05943478051095e147c291818f11da075c136858d0b16173443d877d08620594238868e83130ebc02985d50e9e12bc29681650d1e014428f8523045609541228a9907720ec40f284710c1e286c2c881890ec909162ea822b00a61d3c12a83af095e14b40b2868f00a2147c29182450eda0794238860f143616443b581898a82131c258818916c109162ea822b00a61d3c12a83af095e14b40b2868f00a20ecc3ba81e508e2286c0c4876b0b8a09120c4c1890f2a26ec41e8511109109162ea83b30eea014c3a7822b04aa059434784af11d62c043b5842315fe075c029874f02ca1a3c4a88471141e0a3c520422b8cca1a420e4c6a907721aaa0bcc4f50a46096429987970c21014e02982b504ae174c34385230756183c0b3c58b10f61dca029c16702f2014c1ab41798d0e059c33783ab0a3e05e434a864509de14242fa8541098a0c842e98465051e0cd20b3c1790d2a19141d586870ba6147c0b3835709da1f0c443828f082e0bca0b3c1790d2a19141d586870ba60ebc25689d3083607240f0835502ce0e944ea40538d0e174c20e805283931a1c2e9851f150612c4165896082f30eac12281e502f20d5c23884fd0d0e174c1d7822f0456146442185270392254447882cb05e10916117817907560d5c11581750b7908ae337824506aa08ac3398a1a848b28fc337422b8d0e0d342e94179875e174c34389d3075605e4122822f0455091625684fd143a106c14b8ab884570eac0f2866f096611ac4348893108505e61d78687095a14b427e84770a1e14443378a1b04a219cc0fd81791499079e2b7822a8213127c08441db8942050c54a888283a7091434441c78ef2276a0dec341043506b630a896b03aa09a20c5c1f504cd05be0fa81c6825f11340e9412984f20b5c1608ab30091027626e84df013903761e481e71395033e1a882a6804724f4158885f0886208a008c1290e9a004432281390ca2118456989470056129c0b081ad0bc50046094874d119617e42ca801101ba05bc0c5812f0d060f440b28251025e1a0c12a870104ae1b740fd8241029e090c06786510f8a008c09686c2831705bc094874d119617e42ca8a91087905be06e81290e9a232c2fc85950bda21ec327813902de1c0447b8b89118e09540ed810b0af20c2c2ae8589097210fc0de416f82521d34097868301ba00441e888cb0bf21654328816f0d721b0c548812d04a2008c00e833c82df14fc094874d025e1a0c09c8269096215e206ec01102521d3446585ef09da04bc34185210a46092412687010d7205943a2813902de1cb41c484d1051e2abc507888100a210341fe80dd1352142c39b416f83ea17bc2e6860c802304a43a688cb0bde173409786830e7e14e40b78521049a1ae459681650e421d14008872d07aa02b45958a1e82df04a43a688cb0bde05bc39f85f90b2a059409b86c282df04a429c873f025e1a0c3a2839b165a1c82097c1290e9a093c097873f077a04d40b78a57031623bc29f842e825f04a43a6824f01c2193c12d825d08c219142c08ad308da1b7409783c107860a6c396425d84b604a43a6824f01c2) (ReplayFast.packedGroup 6 0x20842dd854880b700d446a854f00b6076402340998002026407880b70f59025e0418023104a20b403f882907de20ac08a83690f99016601287fd010200c43c68083105a025c02c81c903a62094001c003104d025e03f8829010620b417e80310f1a00943fe808110360f7c2df85c30a9616c402381e1065101f616c8ab512690096041882d00fe20a41f8812d00621e345bc80c110560da4012882480630004030807d00f6206c3fe80cf0062025c4e340cf80f62de2065c00109be136c2708063032e066406540838106208c000807f1052035441280ff012e0d944a5882b043a166441080cf0f1903fe041882300fe20a406a882516e616742a5806500c2018c5bc84cf0f1a0b640c2408380fe20a404182fb104a03561b083730ea9032e11f88128107020c000806100c607d40f9825e8107020c4158001017e024610387ac8107208402e806500c6020c3fe84d9103606cc067878d006a00041b08365104a1f34089855d016e168c3d68b2902a2024430f88268107020c06540cf80fa01ec40d826b0ff900c61358820800300c441580010f1a01ec07f4001806220ac000807f1052033c41187550b320622067c05d000200c44158755017e1eb4046837506de0cb201dc0db0fd500c606a878d00622094000806500c2018c02e80830ffa0fec26c881b007627240bc8823019e209c1f3839505d505e63fe807f105206140bc854c830b0174032806309b2206c03f88290096078440a859a82f3167c5b940cf84fe0fec015843b14fa246406782a514220d941ad83e480770174032800100c6035404187fd09b2206c3c6807f10520b4416a82d90076209a06ac00100f6059a041c36516ed00c61b0800180fe20a4032882d00020fc41f787fd1056020440d8023104a27241b3835d135d008e030806300ca01fc414882d07e21ff4267878d0102206c011882700620b4416c803b904609fc4ec89c88063008c413806100c6019403f882907e21ff4267878d006a020440d80310332204c247883107ba0c02018c06100c6019403f882907e21ff4267878d0102206c17e804b0a9a167c4e48b730562208c21f843b08f5008e03f882907e21ff4040881b00c2018c03284cf0f1a0bf413d8023167e23ca011c07f10520b5415f85970b560784193400180fe20a441681dd104a00043c680250ffa020440d8003104e074c0ec85ea8007020440d802300fe20a417e8003064a16b42a581790095000e040881b006a01fc41482fd00ca018402e82d105b2123c2458823102609fc4f281b1000623642ba88ff0ab604443e6802b0fd602541d44003833206c40c281490006187c29d8039022204543f580950f990096085807f10520bf403280250b5e170419282d105aa0b644138823121e2792012c12d00fe20a4030805d0b3e03045bc80bd00e220ac3d6808d0a060d7c01882750c81008e03f882905fa008c413827b05aa19d2011c831004a206c04087fd00fe20a401184b50bba16bc25b859f0e81008e3fe810b006a01fc41482fd0dc2155c2d5859f01820c9405e882b05a21eb4011802906a60a8a012c03500fe20a417e806500c2075c0da84130b5a16ac2a58553022e08ec08a88210fd6074c3e68827012a035416882d9016a208c1108af902a6187a000c1dd104a20b403f882900fa01ec40d87fd0002209c01d8025106206d426081fc804b209c03f8829105a020c0128822810706ac2d685a717050096413807b0ffa042c03e881b00fe20a401288130362020c2f34025804a01f40d08a3d08762b7a000c07b0ffa042c03e881b00fe20a417e8001064a130c20982d1105e20c42478813007206f42cf81f0837b09dc4118025037907c603f882900fa206c20988310bb2020e21f87e8800301ec3fe807f10520bf42d785ab0b3e020c00086e0810701f404141dd905a07740f840838106206a0eec1f9104e0774041c1b50362020c41841f980fe20a417e81f90b5a169c10281dd903602040ee4205836a075c56f883100fe20a43f78b83104507e603f8829064a0b54169878d104601f440d81b503f107c60e4878d00f607763fe80c116f2073e1b4882a839301fc414882d05fa00d40e787cd022a07220e7c07f105220b417e806500c601740e787fd1032206c0e98827050a077411d81f10fd507e626188310fde20ba0f8c05d012a256c281836906e220ac32080bf0f59077603f88290b560c9420989c905b220c43f7882283a7206c01a807f10520bf403182d50bd60c940cb81990b56204c11d811713721fac11e8820839f20b4085803500fe20a417e81c98aa62aa42d58395064a0b4416a837f104d06f613f892283130dcc41241798332020e247881280ff01fc3c6803501061ff4042881b01822de405e882b0f5a02341b4836506be0dac4128307105a042c02e8641002209d40ee88d282cf0d945bc413b86c220b2011cb7906d2008c41240ff81821ff206ac04b0092066407089c51025032e060882a80e31ff45bc80bd0ad61eb2029c7170952032c038819700a6148c07f80d504ae13d43eb845102f209b44fc86e50b1a12c421185771596124a07fc0ff0276032c038852304561a3c12984f503be20cc0f689f88277032c07f822b04a604ec57880c301961c5c27a842d095201c40cb8053075e148c0ef89f909622b14384413b819601c42c2858d16a9)) (q (ReplayFast.packedGroup 6 0x2400187fd01e61fac07b87ad017e20ac1fd882d08160fa4009882707320af2009c0030ffa002407d852d01ee03cc17180568017002419080030ffa002c00987ad16ae03dc46784af0be61d5400c82e10a5a006e20581408033233c5ab85db1249002e00480030ffa000400587ad002702dc05f81cf0f99002e13e80f7119e04f408d875506a6059410740098062208c00487cd0026019c03a8755016e1eb40148353001609f410788a505720d7420d85c680171e3400187fd002604643f5811f105a209400d8827023a208400580670046006441087eb091e0bbc409401b85aa195a009c00900261d5200cc52f1061004e00580090f9a1e3400187fd000202dc3d68945104204f4581806f01c203e41fd840b0fd614b4416808b05fa1b442af88270912204a004c0030ffa046c015856b0f5a00241b480bf105500263c680030ffa046c015856b0f5a256c3f580e7001602d40098023104a00f400187fd023615ac3d6895b0fd6039c05a80870036002400c80391042043c2af8813038615640124039823602d400987af09a900ae3c680311046002c01c803b01c21eb400187fd017e20ac1b4882516ce209c021827f128a00ac0f3403b80061ff408d8001027900e600187fd0236002c01888230f1a0004022803b007200fc02080430fd6204c413804701c204f2023c305018e1534418859f0fde2ca441240458062208c00580030ffa20bc003803900770a041418aee807300a44a281e6801700c4411878d00061ff400580e1007220ac3aa80bf0f5a24b4022803b15bd01162e7827d104e2d9c412403b801600c44118039105602fc3d6843b015a083a01cc03b001600c4411881b0072209c021827f139200ac21d87a712ad00e600580e10f1a00c4411881b05aa0be418280390a9a130456f859f106210ec3f7847b104a10fc488403b80761f3400580e10f1a00c4411808d00520dac1b4835f02a620942dc803d96ce209a01dc00b01c200c441180b70f5a2b7c1a9860b0f1a209421d891908f609fc21f86e3104d002e00080030ffa002c44e875480172b5c41780010062208c00187fd0876002c3d680b7113a1f3201cc663009100c63c682d9051e0c8400187fd006200ec4a280388077000c3fe802305b200ec0cb89530aa216cc19283e90cd100ee00187fd128a20840118035000200ec07089350a92165c0f5890b035e070c2a981170226043c4168b830f9a1fac41380950746256a01dc0030ffa2514410802305b200d4000803b0b5a16ac2d381eb035e154c08b8113021e20b45c187cd0fd628ac413403b864a0fa42134039904200fc020804304061fac40982ed046a18da018c81b0f1a00e416c828f064200c402182ed0c7900e616c854d0b5216bc025891b033220c4409848f102e209a018c81b05b200d400187fd0b3e272401887ad004e2dcc4128039125a140c06a837106d2054c22a879080731f343aa8039060220c451a8289040e1f0201cc115027500c605f80b710561f345b983691049008e17f82fd106217ec416402185b20a4a001c12d01822de44158369000604b4060882b02ce20b405e87ad16f220941838031007200840a383531046049c41087eb006e042c524802311b6242c4dd878d032e06e4072890c804709dc01b810b103606cc4694021824e01cc033882d02160234070835f06d60cb44118307104a02341af836b00461e34010821a807300c409680c11056059c1838003105a042c05e87ad16f20234038850306be2b9c01d878d007a0084210803d104a054c45c892f034a188c409881b10461fcc01c403b811a2b9c1af85030fd620b409680e5007601143f580a9166e011c08080170086001c1eb8827105e04a421a82a91045011e0a986410c460a344118129104d00ee01d8147105a0d4c1c681ca807728ec0a34031825a03044158167060e000c416810b017a1eb45bc808d000200fc090895b16fa00ec3c68035006203840998a6501b227141ca807910262aa41ef81bb0b8620c42d888e3063220a441382d5064900ee01f83e301ea27a403c82c300a900c61af895b011a140c01f882502a6009c3888623125e208c0cb8a211279009601a8195091e065c41880470382235a011c821006a000449e859d0b3e152c2ab80470366065c0f5881a800702f40484001800200c43c64001810620b400087fd00fe20a41f882fd00060c942d6854b0092008c3d680010ffa009403080e101ca00ea001c07f10520b640018822804701fc4148083105a00043fe83f105fa03ac03e882300062ad40244003804a01fc414806505a20b544f288268003020c416800100ca018403184cf01021e3440d80590f5a000c2b08023032e066406588130fd604440ad819501ce0224064402380061534030806300ca133c3c6802500fe20a44a988f30096208c41382d113c9000e02c87ad00c2018c03284cf0f1a020c416859f016e02fc3e6882b06d220940118b29000501661038000804b0e5401280590fd6016c3c680e70f5a009c0008395004a01643f5805b0f1a039c3d680831476038426f84db0209016e041800109c20e5402c83ad0fd6009402e807b0ffa038c3d6802103ed0166000802501c2190a012c07f1052020c41682fd00621e3401a80250ffa020440d805907de008c4158825012e0da43e6805b16961fac0658099008e) (ReplayFast.packedGroup 6 0x1cec014840f116a19fc30b88b70b92281c3944029805207d400981390e8e004436c825714361d0c27c800b0e760a7c1a084568017004c09c87470db2095c008800b0cfe00bc3948b7b07822c7424d8023091900be00986d904ae00a4008864703ea286c31887428017004c09c8747116e00a40fa8b7b0e52004c36c825709ea00a40088a1b0e861c5435a814300160ecc1df84b10f1e1cca009c02f073a00bc01481fb00221cec027822f0cf2004c57e86b502c6057c04f80330cfe093c4ff858d0ace03bc061897a806708bc57e809f09fa07ec32388b700661ca44f083870ba21ccc3198696805f00a40fd80110e8e13942768645005e142439d8539009e17e42f88679009616540238a2503ca181435a89930cfe1164164402980221bf412a8249008601143a3864504b600a44778a5707da1cec01b80550cfd011602186fd008a00dc33f40458086011429b86fd0022015432f848c808b010c37e8255002219e411781e5006e05044038801120623ea021c6fd0492095436c876f008a0164021873b116e014c5bd81370c05010e37e876f0db2011402140598db2011433f80590e76010e0218ad480b3092412a840f086e04d414f858316f50116008849b091a011433f80590e86108c1458733018a008c39d4045802212342178249167a1cec0f289fb01a20a7a01bc25500220114217848d00521d1c1178aa3006e0e9a022c24904aa0044022874709da191428480498b6e17e2022c04500860122022c0111546014c02240558086092412a805900aa1d0a02cc25500af286c00840558846015456a874680ab19141318b3114ae12c438e83b714261cca027c1fb0e76191c02983b1077a0eec399867f0e3a034c19d8787165a1a7c05582c7048e05740524049845e172a017c01103f613b4322802f0096011c02485fc8097191427685090bda21ec272825104c6270c2588743028614f435a402f8022191427685090bf216542f6887b03f6148c017804b04a2098c4e184b10e86092c136402f8c8e19fc3f883c1076e1ca43998505006a00ba025c6471586090c06682410e660ecc1da87290e3a013c0c8832a809307ec126896b0d69011e4b5842e8087004423080430d6a078c47b858f0be2232c3a3853703d2011c1c888c2808f23dc2c5887b0b1a1614124825504661b641308b41141a071c061839710ea1cca021c0110902010c1d783cd008b2dec01540438956262a01cc5090bde17d42bb8541007100f63e980b70f6d00d601a81f50fbe00f40af8163031e25ec4c2808f058a007a01ec035004207d43ef803d004212041048aa115bd00f620e84a7041218ec01e8adf0dce26441e9403d883a07d401a87df0c76138c27f847e806b082401a403b83ca004201ac02103ea00f401a88c900761f54049875b0f3607d443b403b8076053c01381f50fbe1a9418f81f5006a2324010879a806b00f401d814f004e07d43ef8035028e010c3524035804207d401a8a7b0f3500d601e803b029e009c01081f50fbe107c21f850109d6089c057805f02ea0b34082841b08a6160445c893b10d2210c3c987db10ba21843fb81b5006a09dc08682dc807b00ec0a780270fbe110401e8043829e00840fa8043156e1e6a021c1f5156e107a01ec03b029e1f7c013844103ea232401081f5063e1e6a01dc027004207d44b3865b048e27a4047803b007a232413381d5164a1d6a01ec0210fbe1c443ae403b8ae600860fa87df03d2240c01e8afd013e009c0d2819f02ca057c123816f09021604047803b0f26007c43182750086011406d80e1166e0a8442e8723069600844cd8718808b2bf401387df02be023c00f81f501a60b12021cafd03ea091c047815f004e18943ea831108f100f60f486bf120607d43ef8231007a02040218241042e05942408581041202e2021c18f03d100f603c868a80771afc481808512a224541f940398bae07b43ac403789fa07cc4da4031896611a4541402b83ca18a2014c645119617e42ca8521097e15e2012c2af088605c42d04023879e262a00cc4b113f1004e11781e3049a065c0f4877703b5002e12681df0013095c4fc400380ce049404e801e8003000400187fd00261d5408d81450002000c3fe80130eaa046c41580bf0f5a0234496806f0fd6140c005878d001220a41ff840d105a21d409e80e1112200641038af3128a099440d87110c7e26d44188823036a04a43ff8827104a0b6c14282ce8033101420683ff071a0ce4172806b0661004e00187fd001220a4204814100061ff400488290812002c3c6800101c20ccc19782f7061e0c341688825104e012413d85490b2e0afa005c0030ffa002c07b87ad016e1f3405f882b0012237c414400b801220a400187fd0002002c09f840910561d5405f85f30f59002e004882905ce208c00187fd020e046408f811d02361fac41688210f9a00dc05b87ad03522d5c40d82d105be06cc41382790606155416040098002004c00187fd001604f400187fd02361f340048755016e102c3d68b571102233a005c00b104a000c3fe8001002604fc08d87cd02321fac01b811d1042041c45386f505f6002405b87ad16ae2554168881b060206cc4188557097a167c44a40138012000c3fe800101ee1eb405b87cd0236051400480030ffa03dc3d680bf105603ec000840b0a5a004c17488228027))) (q (q (ReplayFast.packedGroup 6 0x26b2014c02109f2009400081f51192149c22e8516804b12ac253800b002211c401d81e9004200041b18261107a21240c685150f6602fc4234021804a09340128521006a00440108029007600c432481f502c205a425385e30d6d00d60008139004100a6000802902ca01d43b74029804a0084000862f0e4a00a2012c021004a000409c40258042004423a88cb009211d40b2800109da095c01c86a08043004400086df03ca13d412b802d0e960094342824f0012183c258858d0846161401a8b25030621c4381802112da066c35d403580021b7c0088257005a1d2c0f280250d0a093c21184f5001212c424085810ede25b41188094804b0004012824d04921aec03a8702804b000436f801104ae00b43a584f503ca00242588423004a1dbc0fa88c916c5009600880010dbe095c307858d0b0a13d40f28009096200b43a584a7164a060c438870303ea064c0b485e28043004400f84a10d75007e008849d0051006e2718acf00d20c6a00bc38f130d004e0b68ad0801b11dc56a40078836056422d40038dee1bea000c001045e022c0034001801a001c00188c50152028c097814d0002010400b801316c20222000c00d03e6000c0a688c5014602a4000800706121c44224847c8007140c0068001000e231400d8165000611f40b184490209006e462800d03e6004c00d8027029a021c43e401b8026231400681f312fe02cc01387110ae1004e01f80410fbe099431a8621160a077c009400d83e6140c1128265069e000400387110901000600381f309fa00041058165004e057c0068229044a0234132801f157611ea006c00102be07cc1058027000e00343ef801b083d0036000800702be07cc105802702ca003429386f1003611ea006c001001a019c0f9820b004e057c0038073139a006e2248308801b13f40f9800d11ea089a006c4fd0a3600040f98165000e087c038844908f500060f4800d000e083400d823315fa009c51e816b0ae20524000847b007610fc41c89df036e061c2b4401b8076003400d84fd03e6008411481d10ae22b6401387a48043003400e88e5003624c4189878509fa001c0f9821f024e2534000896f03aa20e40a58021089e2114106884102e600943118277107d008623d80068037003427e81f30c5a0892009c7f5107208d441e400d83d200ec02587df04ca003441e40078022004c238800b02ca05840b4800703e6006c117808715a5006e008801308e2002c003804a802700440f980590a0a0084009809502ca082c0058035093a18e404d8377012a236c481819f0f26265c47d87f7107603a433840138022079402c801b02ca002c24e88e90042004c54185f90962165423788f70d0214f4338401b8412008402c801103d200ec01e87b7011e02fc10b8219100a213c0be814108060fec00d88510a5a126c2978a828043016428280910022079401088c51086025401380a3006a150c35f890302be23ec57989cf038a0d1c026402180b2141404883d1041201ec0f481a712060694010815f02c614b44af810311f6102c2008897038a01fc514878880ff0ab406f407b841200440f280590a0a02441e8803d0f6e023c10b8219017e20140be850d00fe17d420583fb0a8214b4428849b1201016600881e500b201ec04883d103e6024c1048097007a1edc0478217043202fc402817d00fe134c20589670a5a121c573409787a207a40d38903034a0084296895f09a623ec20587bb017e21aa049c05900f6231442180351206134c47d885680f707cc27e822f0b9616f428c8095004e028c30e815f0c66086a02cc05901261a1202cc01101c2024c0f2824f026209cc02c858d0b1e165400585770ada05940c081e9012a1aec0b6807b041212840ce852501da181a02cc011093a03840498131049e079432a8055078209cc1d783b70e5e163439c833b0b9a26dc219874b00b20252049c22f0b96024a02ac49d09ce079402a409583d200ec4214093845e050430c880c8123024c04888b30715024e1c985030672000c4838123157d0246433820901fa1a741c2821914be279c40c807e811f02f43db408b83e6120423f816902c210e42f1408994ba05da036cb4d00d9021e3b4841b02d502162358758810710740f782b30ec502063bb88010b4a0504283805280ff01fc0bd817f106d01fe365884e80fb068c51e406f849a01ba03dc4e700160594273800b09d21cbc0f986bb03be07a4376847f15a61dea03cc4e7146501d60fa81ac808b02b41ea8aa50f4614e415540038956140c19c81f302c62bbc1cf842b083a10a403a87a3008a01ec05981ff0006284403c822d00fa12545ae896e80fb075446880d714d901e64e882f5092901d619c8aef02c612ac03c404586722bbc214841d03e60e7c0b184ab0a0601140598a6105720c7403a8b5d13a225bc116404586722bbc0b184ab008901ee10d8699150d01e6053804480e32b9c4bf406f8832119c14e406b92b60e841bc406995d202d2032c73d070e1caa031c341062a0c5c1bc405f8846112c3c5405d811a226c56e405b840202c2012c1bf004901660f988c509d61f6202ac24f120a11ba027c4e71151012e3e38156808f0d0c1434045884601a2021c215044610ec0194037893a0042019c209005f2a942948b808053059400540138c8a232a005c0130db204e412b87470016) (ReplayFast.packedGroup 5 0x6c02940138042139c274800b00861c9a001c017026e095c007800304de162c43d8007002229a425880050032108c4b08013004a0b2c32c401384ae09bc2c5887b14d212c42c7857f0b1a0084301804f0996002c4558477002500660078005002e04dc12b800304de162c43d8a6909622d7c2118021000e22dc01d815500a62234568847716f5000e09b801709ea095c0108523049a000c3178649116e04ac35786b1070e0e0a001c00f000618e40fa8714800705940058017049204dc12b8007000a004437881e508e209c42c8858b0a8221ec54e84c9163212c403a800300a21be200bc0170032093c124866b00ea1b3a00cc6d7026e00640088007003e1b4c27485a50b1a27fa00fc019002e004400d866b02ca0154005401b916e008200cc01700a60114330401783d2004435081e3049a1b5c003800f000a008409b87510b1a16440408541002e118423b8759001612c41f040178042005c0298661015a00ba00bc24d0042169427480330da5001e0038011093a128400581650d41001e290800f004213e412b84f5003e10bc23b803b0032001a007c01b001600dc00e86db0e7a006c005800f002e095c2738437008a1a0200bc25709ce13d400e80210d6e093425284370f421a0400b8734801f014c00e86db04ae006c00584e70e7a13d401386b7006e10dc014868104921bfc0078735026e01941c1402980762232013c4e7094a1b0200dc021003a192c27d80270a5200a41c7833912fa2a0432e829900ba108400d4029803a1b6c12b801100a61cac27481430051009e0108011003a1b6c39e8257004e21fc5c0823908c221cc014c1650d6d009e008801d0e5613a402986db04ae008427d84f50e7a001409b806513420f641ed873513e2037434081090e3d007600e8057000209444b48362803b007421f8005004200a40088027049a078c27984b30012161c04284e90106177c43d853107b2299c00086d280530074005806f004f000401386a0803b0074013c01104ae00b2012c731077a19da00ec3af000a0084000852d0a6e014c45b8660800b00440108527094e001423d889f001611c41c78ad5095612a40f4803b05420cbc425884d05221dc41918a3f0d590016253802503ea000401084f90052001426e8447003a14540e6837c803b1f7c0fa8afd084a18ac013807d078d00162538029004213e401281f509c60004464852b095612a40f4803b003a145455d81cd00c600c45248005090a259a002c3410fbe07d424c8a730322064c15b8769000a018443c80a900b50016002806c806300043b3836d00d9007600081f515fa221456e818b003a009c03b84bb0d36)) (q (ReplayFast.packedGroup 3 0xde2004c001004213ec0018391001a00140118ad503ea00240e684dd0686018c2488a3506f201ac52a8a488017000401084fb00060e44006800500462b541288363149207d400481cd00d613741a1806316b50026000802109f6000c1c88ad503ea138c0e6837b0d7a011c5c240078042000c006833f003a1cd433d80090262002c0038010801b000c002899500410026001800d0041000e0008002800f27fc2ca80788007000c009867d049e005c27a8257000e003c002801103ca183c004858d09621614203842316be1c9c0c182370df607d400a40138022000c00b8013000e006412b86c10d6600ac03a86fa8033) (ReplayFast.packedGroup 2 0xd0042000c19f800509f60e444cf83f715aa008c0048639000e002c000842300be0f142714001801a000400e872b0dfe1a0436d80a10ac9002e000800904c2002c01080030722001401185370a5a2b5426e83430022018c5ad800e802300841a28003072200041b78927082202d2007c0bb07f2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16464 : (runProg 6 (evenMask 217) (s16464,get4 s16464 0) p16464).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  intro h4 h12 h20 h28 h32 h63 h64 h76 h82 h84 h90 h94 h96 h100 h107 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u2 := (R u20 (R u12 (R u4 Z155 4) 12) 20)
  have u8 := (R u20 (R u12 (R u4 Z158 4) 12) 20)
  have u36 := (R u20 (R u12 (R u4 Z161 4) 12) 20)
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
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
  have good : Claims4 f s16464 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z7434 u28 28),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u121 Z1279 121),Z2490,Z3874⟩,⟨(R u71 Z368 71),(R u65 Z1694 65),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R Z4997 u36 36) u100 100)⟩,⟨(R Z702 u94 94),(R u7 Z1990 7),(R u121 Z3059 121),(R (R (R Z5529 u36 36) u100 100) u120 120)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u28 28),(R u107 Z2241 107),Z3579,Z6901⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7588 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1386,(R u121 Z2542 121),(R (R Z4208 u36 36) u100 100)⟩,⟨(R u12 Z453 12),(R Z1759 u100 100),(R u62 Z2787 62),(R (R Z5210 u36 36) u100 100)⟩,⟨(R u71 Z742 71),Z2030,(R u62 Z3192 62),(R (R (R Z5660 u36 36) u100 100) u120 120)⟩,⟨(R u82 Z1108 82),Z2334,Z3649,Z7059⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z7690 u28 28),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R (R Z1495 u94 94) u125 125),Z2623,(R (R Z4482 u36 36) u100 100)⟩,⟨(R u12 (R u4 Z564 4) 12),(R Z1895 u53 53),Z2888,Z5269⟩,⟨(R (R Z807 u76 76) u96 96),(R u121 (R u107 Z2121 107) 121),Z3335,(R (R Z5691 u36 36) u100 100)⟩,⟨(R u7 Z1149 7),(R u62 Z2367 62),Z3753,Z7179⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z7752 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1601 u96 96) u127 127),Z2666,(R Z4722 u120 120)⟩,⟨Z652,Z1959,(R u121 Z2963 121),Z5454⟩,⟨(R u90 (R u82 Z899 82) 90),(R u107 Z2220 107),Z3445,Z5761⟩,⟨(R u20 Z1195 20),(R u107 Z2428 107),Z3827,Z7288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7445 u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u90 (R u82 Z1328 82) 90),Z2498,Z3878⟩,⟨(R u1 Z392 1),(R u65 Z1701 65),(R u117 Z2755 117),Z5005⟩,⟨(R u7 Z707 7),(R u7 Z1996 7),(R (R Z3093 u28 28) u64 64),Z5543⟩,⟨(R u117 Z1053 117),(R u12 Z2258 12),Z3613,Z6934⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7592 u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1391,(R u121 (R u117 Z2550 117) 121),Z4316⟩,⟨(R u90 Z483 90),Z1763,(R u126 (R u117 Z2806 117) 126),Z5225⟩,⟨(R u71 Z749 71),(R (R Z2055 u8 8) u36 36),(R u126 Z3202 126),(R (R Z5666 u36 36) u100 100)⟩,⟨Z1118,(R Z2345 u125 125),Z3665,Z7080⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u8 8),Z7703,(R (R Z269 u2 2) u8 8),(R (R Z269 u2 2) u8 8)⟩,(R u62 (R u32 Z1504 32) 62),Z2643,(R (R Z4494 u36 36) u100 100)⟩,⟨Z620,(R u117 Z1903 117),(R Z2904 u64 64),Z5285⟩,⟨Z811,(R u121 Z2128 121),Z3372,(R (R (R Z5699 u36 36) u100 100) u120 120)⟩,⟨(R u71 Z1165 71),(R u126 Z2382 126),Z3762,Z7193⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z7768 u28 28),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u32 Z1608 32),Z2671,Z4930⟩,⟨Z661,Z1969,(R u62 (R u57 Z2971 57) 62),Z5467⟩,⟨(R u90 (R u82 Z910 82) 90),(R u107 Z2224 107),Z3500,Z5768⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z2454,Z3832,Z7320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z7484,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1363 u28 28),Z2502,Z3882⟩,⟨(R u65 Z421 65),Z1729,(R (R u117 Z2766 117) u125 125),Z5016⟩,⟨(R u7 Z720 7),(R u71 Z2012 71),Z3115,Z5559⟩,⟨(R u117 Z1064 117),(R u107 Z2274 107),Z3617,(R Z6995 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z7596 u28 28),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z2582 u18 18),(R Z4358 u120 120)⟩,⟨(R Z488 u76 76),(R (R (R Z1790 u3 3) u36 36) u43 43),Z2825,(R (R Z5250 u36 36) u100 100)⟩,⟨(R u32 (R u12 Z770 12) 32),(R (R Z2079 u100 100) u120 120),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5680 u36 36) u100 100)⟩,⟨(R u7 Z1132 7),(R u62 Z2351 62),Z3692,Z7105⟩⟩,⟨⟨⟨Z293,Z7730,Z293,Z293⟩,Z1553,Z2649,(R (R (R Z4504 u36 36) u100 100) u120 120)⟩,⟨Z632,Z1924,(R u57 Z2945 57),(R (R Z5443 u36 36) u100 100)⟩,⟨(R u82 (R u65 Z845 65) 82),Z2164,Z3380,Z5710⟩,⟨(R u71 Z1172 71),(R u126 Z2390 126),Z3780,Z7244⟩⟩,⟨⟨(R u71 Z329 71),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u20 Z2679 20),(R (R Z4967 u36 36) u100 100)⟩,⟨Z679,Z1974,(R u57 Z3022 57),Z5488⟩,⟨(R Z943 u3 3),(R u107 Z2230 107),Z3519,Z5817⟩,⟨(R u57 Z1248 57),Z2463,Z3860,Z7326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7575,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1375,(R u57 Z2509 57),Z3886⟩,⟨(R u65 Z430 65),Z1746,(R (R u117 Z2771 117) u125 125),Z5036⟩,⟨(R u71 Z733 71),(R u71 Z2019 71),(R Z3119 u122 122),(R (R Z5655 u36 36) u100 100)⟩,⟨Z1079,Z2310,Z3633,(R Z7043 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7633 u28 28),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1470 u61 61),(R u82 Z2599 82),Z4392⟩,⟨(R u12 (R u4 Z551 4) 12),(R Z1814 u100 100),(R Z2848 u53 53),(R (R (R Z5255 u36 36) u100 100) u120 120)⟩,⟨Z788,(R u121 (R u107 Z2112 107) 121),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R Z5685 u36 36) u100 100)⟩,⟨(R u7 Z1143 7),(R u62 Z2360 62),Z3713,(R Z7133 u28 28)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z7742 u28 28),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u63 Z1566 63),Z2660,Z4686⟩,⟨Z646,Z1937,(R u121 Z2956 121),(R (R Z5448 u36 36) u100 100)⟩,⟨(R u65 Z853 65),(R Z2187 u122 122),Z3386,Z5725⟩,⟨(R u20 Z1183 20),Z2401,Z3823,(R Z7253 u28 28)⟩⟩,⟨⟨(R u71 Z333 71),(R u1 Z1666 1),(R (R Z2714 u84 84) u120 120),(R (R Z4992 u36 36) u100 100)⟩,⟨Z691,(R u7 Z1981 7),(R u121 Z3046 121),(R (R Z5524 u36 36) u100 100)⟩,⟨(R Z967 u84 84),(R u107 Z2237 107),Z3531,Z6497⟩,⟨(R u121 (R u90 Z1271 90) 121),Z2484,Z3864,Z7367⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z7440,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u121 Z1280 121),Z2493,Z3875⟩,⟨(R u71 Z369 71),(R u65 Z1695 65),(R u117 Z2746 117),(R (R (R Z4999 u36 36) u100 100) u120 120)⟩,⟨(R Z703 u94 94),(R u7 Z1992 7),(R u121 (R u107 Z3060 107) 121),(R (R Z5530 u36 36) u100 100)⟩,⟨Z1023,Z2242,Z3589,Z6919⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z7589 u28 28),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,Z1388,(R u121 (R u117 Z2544 117) 121),Z4234⟩,⟨(R u90 Z472 90),(R Z1760 u100 100),(R u62 Z2789 62),Z5212⟩,⟨(R u71 Z745 71),Z2044,(R u62 Z3193 62),(R (R Z5661 u36 36) u100 100)⟩,⟨(R u82 Z1109 82),Z2336,Z3651,Z7070⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z7695 u28 28),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R (R Z1496 u94 94) u125 125),Z2632,(R (R Z4486 u36 36) u100 100)⟩,⟨Z599,Z1899,Z2897,Z5270⟩,⟨(R Z808 u96 96),(R u121 (R u107 Z2123 107) 121),Z3337,(R (R Z5693 u36 36) u100 100)⟩,⟨(R u71 Z1158 71),(R u62 Z2368 62),Z3754,Z7185⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z7761 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1602 u96 96) u127 127),Z2667,(R Z4724 u120 120)⟩,⟨Z653,Z1960,(R (R (R u121 Z2964 121) u122 122) u125 125),Z5457⟩,⟨(R u90 (R u82 Z907 82) 90),(R u107 Z2221 107),Z3446,Z5762⟩,⟨(R u32 Z1197 32),(R u107 Z2438 107),Z3828,Z7294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7449 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R u90 Z1337 90) u94 94) u122 122),Z2499,Z3879⟩,⟨(R u1 Z398 1),(R u65 Z1703 65),(R u117 Z2757 117),Z5013⟩,⟨(R u7 Z714 7),(R u7 Z1997 7),(R (R Z3094 u28 28) u64 64),Z5544⟩,⟨Z1054,(R u12 Z2261 12),Z3614,Z6937⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z7593 u28 28),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,Z1392,(R u121 (R u117 Z2551 117) 121),(R (R Z4322 u36 36) u100 100)⟩,⟨Z484,(R Z1764 u100 100),(R u126 (R u117 Z2807 117) 126),Z5228⟩,⟨(R u71 Z751 71),Z2058,(R u126 Z3207 126),(R (R Z5667 u36 36) u100 100)⟩,⟨(R u82 Z1121 82),(R Z2346 u125 125),Z3689,Z7096⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),Z7710,(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,(R u62 Z1510 62),Z2645,(R (R Z4496 u36 36) u100 100)⟩,⟨Z621,(R u117 Z1905 117),(R u57 Z2937 57),(R Z5295 u120 120)⟩,⟨(R u1 Z823 1),Z2136,Z3373,(R (R Z5700 u36 36) u100 100)⟩,⟨(R u71 Z1167 71),(R u126 Z2384 126),Z3763,Z7200⟩⟩,⟨⟨⟨(R u71 Z326 71),Z7792,(R u71 Z326 71),(R u71 Z326 71)⟩,(R u32 Z1614 32),(R u20 Z2673 20),(R (R Z4954 u36 36) u100 100)⟩,⟨Z663,Z1971,Z3018,Z5468⟩,⟨(R (R u82 Z913 82) u84 84),(R u107 Z2225 107),Z3505,Z5769⟩,⟨(R (R Z1231 u84 84) u120 120),Z2455,Z3854,(R Z7322 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7568 u28 28),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1364 u28 28),Z2503,Z3883⟩,⟨(R u65 Z422 65),(R (R Z1734 u2 2) u36 36),(R (R u117 Z2767 117) u125 125),(R Z5018 u120 120)⟩,⟨(R u7 Z722 7),(R u71 Z2013 71),Z3116,Z5566⟩,⟨(R u117 Z1067 117),(R (R Z2294 u76 76) u100 100),Z3618,(R Z6999 u28 28)⟩⟩,⟨⟨⟨Z194,Z7602,Z194,Z194⟩,Z1447,(R Z2586 u18 18),(R (R Z4374 u36 36) u100 100)⟩,⟨(R u107 Z535 107),(R u107 Z1802 107),(R u63 Z2830 63),(R (R Z5251 u36 36) u100 100)⟩,⟨(R u12 Z771 12),(R (R Z2081 u100 100) u120 120),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5681 u36 36) u100 100)⟩,⟨(R u7 Z1137 7),(R u62 Z2354 62),Z3696,Z7119⟩⟩,⟨⟨⟨Z294,(R Z7733 u28 28),Z294,Z294⟩,(R u32 Z1554 32),Z2652,(R (R Z4506 u36 36) u100 100)⟩,⟨Z635,Z1925,(R u57 Z2946 57),(R (R Z5444 u36 36) u100 100)⟩,⟨(R u82 (R u65 Z847 65) 82),Z2177,Z3382,Z5711⟩,⟨(R u71 Z1174 71),(R u126 Z2391 126),Z3782,Z7246⟩⟩,⟨⟨(R u71 Z330 71),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u20 Z2681 20),Z4969⟩,⟨Z680,Z1975,(R u63 (R u57 Z3029 57) 63),Z5489⟩,⟨Z958,(R u107 Z2233 107),Z3522,Z5818⟩,⟨(R u121 (R u90 Z1265 90) 121),Z2467,Z3861,Z7329⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7578 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1378,(R u121 Z2535 121),(R (R Z4074 u36 36) u100 100)⟩,⟨(R u65 Z431 65),Z1755,Z2772,Z5037⟩,⟨(R u71 Z736 71),(R u71 Z2021 71),(R Z3120 u122 122),(R (R Z5656 u36 36) u100 100)⟩,⟨(R Z1098 u18 18),(R Z2316 u61 61),Z3641,Z7051⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7650 u28 28),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1485,(R u82 Z2602 82),(R (R Z4470 u36 36) u100 100)⟩,⟨(R u12 (R u4 Z555 4) 12),Z1871,(R u117 Z2864 117),(R (R Z5256 u36 36) u100 100)⟩,⟨Z799,(R u121 Z2115 121),Z3322,(R (R Z5687 u36 36) u100 100)⟩,⟨(R u7 Z1145 7),(R u62 Z2362 62),Z3735,Z7143⟩⟩,⟨⟨⟨(R (R u7 (R Z317 u3 3) 7) u8 8),(R Z7743 u28 28),(R (R u7 (R Z317 u3 3) 7) u8 8),(R (R u7 (R Z317 u3 3) 7) u8 8)⟩,Z1590,Z2661,Z4688⟩,⟨Z647,Z1952,(R u121 Z2957 121),(R (R Z5449 u36 36) u100 100)⟩,⟨(R u65 Z854 65),(R u107 Z2216 107),Z3388,(R Z5729 u120 120)⟩,⟨(R u32 (R u20 Z1187 20) 32),(R u63 Z2404 63),Z3824,(R Z7255 u28 28)⟩⟩,⟨⟨(R u71 Z362 71),(R u1 Z1672 1),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R Z4994 u36 36) u100 100)⟩,⟨Z693,(R u7 Z1984 7),(R u121 (R u107 Z3047 107) 121),(R (R Z5525 u36 36) u100 100)⟩,⟨(R u20 (R u4 Z976 4) 20),(R u107 Z2238 107),Z3534,Z6525⟩,⟨(R u121 Z1274 121),Z2487,Z3866,Z7412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z7442,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u90 (R u82 Z1316 82) 90),Z2495,Z3876⟩,⟨(R u71 Z370 71),(R u65 Z1698 65),(R u117 Z2749 117),(R (R Z5000 u36 36) u100 100)⟩,⟨(R Z704 u94 94),(R u7 Z1993 7),Z3071,Z5532⟩,⟨(R Z1046 u53 53),Z2254,Z3591,Z6920⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7590 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1389,(R u121 Z2547 121),(R Z4242 u120 120)⟩,⟨Z473,(R Z1761 u100 100),(R u62 Z2790 62),Z5215⟩,⟨(R u71 Z746 71),(R (R Z2052 u8 8) u36 36),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z5664 u36 36) u100 100)⟩,⟨(R u82 Z1114 82),(R Z2342 u125 125),Z3661,(R Z7072 u28 28)⟩⟩,⟨⟨⟨Z247,(R Z7696 u28 28),Z247,Z247⟩,(R (R Z1497 u94 94) u125 125),Z2635,(R (R Z4490 u36 36) u100 100)⟩,⟨Z609,(R u117 Z1900 117),(R Z2899 u64 64),(R Z5274 u120 120)⟩,⟨(R (R Z809 u76 76) u96 96),(R u121 (R u107 Z2125 107) 121),Z3339,(R (R (R Z5695 u36 36) u100 100) u120 120)⟩,⟨(R u71 Z1161 71),(R u126 Z2377 126),Z3756,Z7191⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7763 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1603 u96 96) u127 127),Z2668,(R (R Z4925 u36 36) u100 100)⟩,⟨Z654,Z1962,(R u62 (R u57 Z2966 57) 62),Z5465⟩,⟨(R u90 (R u82 Z908 82) 90),(R u107 Z2222 107),Z3451,Z5763⟩,⟨(R u32 (R u20 Z1200 20) 32),(R u107 Z2440 107),Z3829,Z7295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7451 u28 28),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1341,Z2500,Z3880⟩,⟨(R u65 Z415 65),(R u65 Z1704 65),(R u117 Z2758 117),Z5014⟩,⟨(R u7 Z716 7),(R u71 Z2007 71),(R (R Z3097 u28 28) u64 64),Z5545⟩,⟨(R u117 Z1056 117),(R u107 Z2269 107),Z3615,(R Z6961 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z7594 u28 28),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1393,Z2560,(R (R Z4324 u36 36) u100 100)⟩,⟨(R u90 Z485 90),(R (R (R Z1787 u3 3) u36 36) u43 43),(R u126 Z2815 126),(R (R Z5247 u36 36) u100 100)⟩,⟨Z758,Z2071,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R (R Z5669 u36 36) u100 100) u120 120)⟩,⟨(R Z1126 u94 94),(R Z2347 u125 125),Z3690,(R Z7097 u28 28)⟩⟩,⟨⟨⟨Z287,Z7725,Z287,Z287⟩,(R u62 (R u32 Z1515 32) 62),Z2646,(R (R (R Z4502 u36 36) u100 100) u120 120)⟩,⟨Z628,(R u117 Z1914 117),(R u57 Z2939 57),Z5296⟩,⟨(R u82 (R u65 Z840 65) 82),Z2157,Z3375,(R (R (R Z5705 u36 36) u100 100) u120 120)⟩,⟨(R u71 Z1169 71),(R u126 Z2386 126),Z3776,(R Z7217 u28 28)⟩⟩,⟨⟨(R u71 Z327 71),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u20 Z2675 20),Z4956⟩,⟨Z670,Z1972,(R u63 (R u57 Z3019 57) 63),(R Z5470 u120 120)⟩,⟨Z917,(R u107 Z2226 107),Z3510,(R Z5771 u120 120)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z2458,Z3858,Z7323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7569,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1370,Z2505,Z3884⟩,⟨(R u65 Z424 65),Z1743,(R (R u117 Z2769 117) u125 125),Z5019⟩,⟨(R u7 Z723 7),(R u71 Z2016 71),Z3117,(R Z5569 u120 120)⟩,⟨Z1070,Z2295,Z3619,Z7037⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z7603,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1461,(R u82 Z2590 82),(R (R Z4376 u36 36) u100 100)⟩,⟨(R Z540 u76 76),(R u107 Z1805 107),(R u63 Z2834 63),(R (R Z5252 u36 36) u100 100)⟩,⟨(R u32 Z774 32),(R (R Z2082 u100 100) u120 120),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5682 u36 36) u100 100)⟩,⟨(R u7 Z1139 7),(R u62 Z2356 62),Z3708,Z7124⟩⟩,⟨⟨⟨Z295,(R Z7734 u28 28),Z295,Z295⟩,(R u63 (R u32 Z1557 32) 63),Z2655,(R (R Z4508 u36 36) u100 100)⟩,⟨Z641,Z1928,(R u57 Z2947 57),(R (R Z5446 u36 36) u100 100)⟩,⟨(R u65 Z849 65),(R Z2183 u122 122),Z3384,(R Z5714 u120 120)⟩,⟨(R u71 Z1175 71),(R u126 Z2393 126),Z3783,(R Z7248 u28 28)⟩⟩,⟨⟨(R u71 Z331 71),Z1659,(R u20 Z2684 20),Z4972⟩,⟨Z683,Z1976,(R u63 (R u57 Z3031 57) 63),(R Z5491 u120 120)⟩,⟨(R Z964 u84 84),(R u107 Z2234 107),Z3524,(R Z5820 u120 120)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z2477 u64 64),Z3862,(R Z7343 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7579,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1379,(R u121 (R u117 Z2538 117) 121),(R (R Z4076 u36 36) u100 100)⟩,⟨Z436,Z1756,(R u62 Z2783 62),(R Z5039 u120 120)⟩,⟨(R u71 Z739 71),(R u71 Z2022 71),(R Z3121 u122 122),(R (R Z5657 u36 36) u100 100)⟩,⟨(R Z1102 u18 18),(R Z2318 u61 61),Z3644,Z7055⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z7688 u28 28),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1487,(R Z2607 u122 122),(R (R Z4472 u36 36) u100 100)⟩,⟨(R u12 (R u4 Z557 4) 12),Z1893,(R (R Z2876 u120 120) u127 127),Z5258⟩,⟨(R (R Z805 u76 76) u96 96),(R u121 Z2117 121),Z3326,(R (R Z5688 u36 36) u100 100)⟩,⟨(R u7 Z1146 7),(R u62 Z2364 62),Z3737,Z7168⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z7746 u28 28),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1591,Z2663,(R Z4698 u120 120)⟩,⟨Z649,Z1953,(R u121 Z2961 121),(R (R (R Z5451 u36 36) u100 100) u120 120)⟩,⟨(R u65 Z856 65),(R u107 Z2217 107),Z3390,Z5732⟩,⟨(R u20 Z1189 20),(R u63 Z2411 63),Z3825,Z7261⟩⟩,⟨⟨(R u71 Z363 71),(R u65 Z1689 65),(R (R Z2716 u84 84) u100 100),(R (R Z4995 u36 36) u100 100)⟩,⟨(R Z699 u94 94),(R u7 Z1986 7),(R u121 Z3048 121),(R (R Z5526 u36 36) u100 100)⟩,⟨(R u20 (R u4 Z980 4) 20),(R u107 Z2239 107),Z3572,Z6889⟩,⟨(R u121 Z1276 121),Z2488,Z3868,(R Z7413 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z7444 u28 28),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u90 (R u82 Z1322 82) 90),Z2497,Z3877⟩,⟨Z387,(R u65 Z1700 65),(R u117 Z2752 117),Z5002⟩,⟨Z705,(R u7 Z1995 7),(R Z3092 u64 64),Z5535⟩,⟨(R Z1049 u53 53),(R u12 Z2255 12),Z3596,Z6923⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z7591 u28 28),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,Z1390,(R u121 Z2548 121),Z4246⟩,⟨(R u90 Z476 90),(R Z1762 u100 100),(R u126 (R u117 Z2803 117) 126),(R (R Z5223 u36 36) u100 100)⟩,⟨(R u71 Z748 71),(R (R Z2053 u8 8) u36 36),(R u126 Z3201 126),(R (R Z5665 u36 36) u100 100)⟩,⟨(R u82 Z1115 82),(R Z2344 u125 125),Z3663,Z7073⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u8 8),Z7701,(R (R Z268 u2 2) u8 8),(R (R Z268 u2 2) u8 8)⟩,(R (R Z1498 u94 94) u125 125),Z2642,(R (R Z4492 u36 36) u100 100)⟩,⟨Z615,Z1902,(R Z2900 u64 64),Z5275⟩,⟨(R (R Z810 u76 76) u96 96),(R u121 Z2126 121),Z3341,(R (R Z5696 u36 36) u100 100)⟩,⟨(R u71 Z1163 71),(R u126 Z2380 126),Z3759,(R Z7192 u28 28)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z7764 u28 28),(R u71 Z324 71),(R u71 Z324 71)⟩,(R (R Z1604 u96 96) u127 127),(R u20 Z2670 20),Z4927⟩,⟨Z657,Z1963,(R u62 (R u57 Z2970 57) 62),Z5466⟩,⟨(R u82 Z909 82),(R u107 Z2223 107),Z3452,(R Z5765 u120 120)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z2451 u127 127),Z3830,Z7298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7457,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1358,Z2501,Z3881⟩,⟨(R u65 Z418 65),Z1712,(R u117 Z2761 117),Z5015⟩,⟨(R u7 Z719 7),(R u71 Z2010 71),Z3114,(R Z5548 u120 120)⟩,⟨(R u117 Z1058 117),(R u107 Z2271 107),Z3616,(R Z6993 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z7595 u28 28),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u90 Z1424 90),Z2581,Z4340⟩,⟨(R u90 Z486 90),(R (R Z1788 u3 3) u36 36),(R u126 Z2818 126),(R (R Z5248 u36 36) u100 100)⟩,⟨(R u32 Z761 32),(R (R Z2077 u100 100) u120 120),(R u63 Z3231 63),(R (R Z5670 u36 36) u100 100)⟩,⟨Z1129,Z2348,Z3691,Z7103⟩⟩,⟨⟨⟨Z291,Z7728,Z291,Z291⟩,(R u62 (R u32 Z1516 32) 62),Z2647,(R (R (R Z4503 u36 36) u100 100) u120 120)⟩,⟨Z631,Z1919,(R u57 Z2940 57),(R (R Z5419 u36 36) u100 100)⟩,⟨(R u82 (R u65 Z843 65) 82),Z2159,Z3376,Z5709⟩,⟨(R u71 Z1171 71),(R u126 Z2388 126),Z3778,Z7223⟩⟩,⟨⟨(R u71 Z328 71),(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2677,Z4959⟩,⟨Z675,Z1973,(R u57 Z3020 57),Z5481⟩,⟨(R u20 Z926 20),(R u107 Z2228 107),Z3517,Z5772⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z2459,Z3859,Z7325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7572,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1373,Z2507,Z3885⟩,⟨(R u65 Z427 65),Z1744,(R (R u117 Z2770 117) u125 125),Z5029⟩,⟨(R u7 Z725 7),(R u71 Z2018 71),(R Z3118 u122 122),(R (R Z5653 u36 36) u100 100)⟩,⟨Z1076,Z2299,Z3620,Z7042⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z7628,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1469 u61 61),(R u82 Z2596 82),Z4380⟩,⟨(R u12 (R u4 Z548 4) 12),(R u107 Z1808 107),(R u63 Z2843 63),(R (R Z5253 u36 36) u100 100)⟩,⟨(R u32 (R u12 Z777 12) 32),(R u57 Z2089 57),(R u126 Z3302 126),(R (R (R Z5684 u36 36) u100 100) u120 120)⟩,⟨(R u7 Z1141 7),(R u62 Z2358 62),Z3710,Z7126⟩⟩,⟨⟨⟨Z296,(R Z7739 u28 28),Z296,Z296⟩,(R u63 (R u32 Z1560 32) 63),Z2657,(R Z4684 u120 120)⟩,⟨Z644,Z1931,(R u121 Z2955 121),(R (R Z5447 u36 36) u100 100)⟩,⟨(R u65 Z851 65),(R Z2185 u122 122),Z3385,Z5715⟩,⟨Z1182,(R u126 Z2394 126),Z3787,(R Z7249 u28 28)⟩⟩,⟨⟨(R u71 Z332 71),(R u1 Z1663 1),Z2694,(R (R Z4991 u36 36) u100 100)⟩,⟨Z689,Z1977,(R u57 Z3033 57),(R (R Z5521 u36 36) u100 100)⟩,⟨(R Z966 u84 84),(R u107 Z2236 107),Z3528,(R Z6493 u28 28)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z2480 u64 64),Z3863,(R Z7360 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z7584,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1384,(R u121 Z2541 121),(R (R Z4206 u36 36) u100 100)⟩,⟨Z440,Z1757,(R u62 Z2786 62),Z5040⟩,⟨(R u71 Z740 71),(R u71 Z2023 71),(R u62 Z3191 62),(R (R Z5658 u36 36) u100 100)⟩,⟨(R u82 Z1103 82),(R Z2320 u61 61),Z3645,Z7056⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z7689 u28 28),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1490,Z2613,(R (R Z4474 u36 36) u100 100)⟩,⟨(R u12 (R u4 Z561 4) 12),(R Z1894 u53 53),Z2882,Z5261⟩,⟨(R Z806 u76 76),(R u121 Z2119 121),Z3328,(R (R (R Z5690 u36 36) u100 100) u120 120)⟩,⟨(R u7 Z1148 7),(R u62 Z2365 62),Z3752,Z7173⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z7747 u28 28),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1600 u96 96),Z2665,Z4702⟩,⟨Z651,Z1954,(R u121 Z2962 121),(R (R Z5452 u36 36) u100 100)⟩,⟨(R u90 (R u82 Z895 82) 90),(R u107 Z2219 107),Z3443,Z5736⟩,⟨(R u32 (R u20 Z1193 20) 32),(R Z2423 u43 43),Z3826,Z7262⟩⟩,⟨⟨(R u71 Z364 71),(R u65 Z1692 65),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R Z4996 u36 36) u100 100)⟩,⟨(R Z701 u94 94),(R u7 Z1987 7),(R u121 (R u107 Z3058 107) 121),(R (R Z5527 u36 36) u100 100)⟩,⟨(R u20 (R u4 Z989 4) 20),(R u107 Z2240 107),Z3575,Z6892⟩,⟨(R u121 Z1277 121),Z2489,Z3873,Z7421⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16464 ok16464)
