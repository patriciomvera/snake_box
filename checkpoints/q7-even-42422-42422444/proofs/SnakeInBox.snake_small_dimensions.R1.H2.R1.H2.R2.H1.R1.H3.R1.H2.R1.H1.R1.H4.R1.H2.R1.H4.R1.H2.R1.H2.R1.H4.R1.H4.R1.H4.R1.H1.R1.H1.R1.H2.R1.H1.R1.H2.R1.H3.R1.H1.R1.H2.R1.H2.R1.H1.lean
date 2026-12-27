import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s42364 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195211) (lf 8781442902787499622436) (lf 57349)) (node (lf 15235080355) (lf 15435874328) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 8412634141893413404744) (lf 13490495625) (lf 13490495625)) (node (lf 1108016365720846502) (lf 6124994647185017716744) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1663115) (lf 3219847) (lf 936856481612562500) (lf 1663115)) (node (lf 97318390292621) (lf 8634058096983858167836) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 126458467762266) (lf 7449731147) (lf 7449731147)) (node (lf 1076488969238724782) (lf 738667307118788620) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3422773267) (lf 981884783653765174) (lf 3422773267) (lf 3422773267)) (node (lf 105015777091735) (lf 8634103141776224976940) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441748119) (lf 138001460477972) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153058410315055288) (lf 720660604922314772) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 18143888236565) (lf 918820090991050776) (lf 18143888236565) (lf 18143888236565)) (node (lf 1859779) (lf 1117002666804314170) (lf 1859779) (lf 1859779)) (node (lf 14832853197) (lf 1130507971483648042) (lf 14832853197) (lf 14832853197)) (node (lf 3277079) (lf 7969849206241004863510) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597573) (lf 3359063) (lf 936849888703545382) (lf 1597573)) (node (lf 3691372583) (lf 8633850931400998748188) (lf 3691372583) (lf 3691372583)) (node (lf 58829979607107) (lf 136352864600136) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076801067) (lf 6125057697579801018376) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 7526974222789667537028) (lf 85763786211335) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 900814488306401324) (lf 4228243499) (lf 4228243499)) (node (lf 1513254010252525584) (lf 137999045009434) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 974947) (lf 7674521151578461880332) (lf 974947) (lf 974947))) (node (node (lf 30238247673875) (lf 128652189450298) (lf 30238247673875) (lf 30238247673875)) (node (lf 16711622839) (lf 954863182198341686) (lf 16711622839) (lf 16711622839)) (node (lf 48934106505241) (lf 1130534358420930582) (lf 48934106505241) (lf 48934106505241)) (node (lf 140754267504860) (lf 972865486348091412) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 120956816408716) (lf 1026915279751708696) (lf 120956816408716) (lf 120956816408716)) (node (lf 125907571876035) (lf 15301640250) (lf 125907571876035) (lf 125907571876035)) (node (lf 122610177917086) (lf 138002266783818) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244321) (lf 7231844337501482516506) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 855785095679164458) (lf 4630683653)) (node (lf 3288637449) (lf 981870486714007580) (lf 3288637449) (lf 3288637449)) (node (lf 8634058124478159274122) (lf 8412697194487219961932) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941613) (lf 828759097586614280) (lf 1941613) (lf 1941613))) (node (node (lf 1433739) (lf 85771235573788) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 1053936877918748716) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 1130507969201946632) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 7231844329804901122060) (lf 1728691) (lf 1728691))) (node (node (lf 117659959279767) (lf 1026932874555457612) (lf 117659959279767) (lf 117659959279767)) (node (lf 4094009373) (lf 112162400469046) (lf 4094009373) (lf 4094009373)) (node (lf 1117012018962530504) (lf 1130496975696117792) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3285391) (lf 118759604551700) (lf 3285391) (lf 3285391))) (node (node (lf 14966595743) (lf 128649974464536) (lf 14966595743) (lf 14966595743)) (node (lf 8412634141899923931268) (lf 13690830912) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772442787) (lf 1130522267282505802) (lf 15772442787) (lf 15772442787)) (node (lf 3522861) (lf 738678306798600224) (lf 3522861) (lf 3522861)))) (node (node (node (lf 79791760533807327459983364) (lf 3309935) (lf 1071961177267748926) (lf 79791760533807327459983364)) (node (lf 783720904639398026) (lf 7822320292945868685340) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130305886871693) (lf 126458065109076) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906480301) (lf 7453367386077380771848) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436219409) (lf 94562295316491) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 8043735273822407524396) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726248130400518164) (lf 1130496974353940492) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712130775) (lf 855785093665898508) (lf 16712130775) (lf 16712130775))) (node (node (lf 50031738740763) (lf 15435874315) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015575691422) (lf 136351656640566) (lf 105015575691422) (lf 105015575691422)) (node (lf 122610245066955) (lf 1130517866685792292) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293453) (lf 720658410730946582) (lf 3293453) (lf 3293453))) (node (node (lf 88521290514576) (lf 963882476215304216) (lf 88521290514576) (lf 88521290514576)) (node (lf 126458200178882) (lf 14630469696) (lf 126458200178882) (lf 126458200178882)) (node (lf 125909249589412) (lf 7231754255613330292744) (lf 125909249589412) (lf 125909249589412)) (node (lf 3350935) (lf 7453340377673756033056) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548869) (lf 3178833) (lf 936838889426518052) (lf 548869)) (node (lf 1351717) (lf 1053968763756265496) (lf 1351717) (lf 1351717)) (node (lf 119311039013061) (lf 8412670170690432434248) (lf 119311039013061) (lf 119311039013061)) (node (lf 66527500755017) (lf 7674521149379438624776) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 80999653353768227677749252) (lf 3441021) (lf 972891875701358672) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 136349911810076) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966989007) (lf 8634103167064992415834) (lf 14966989007) (lf 14966989007)) (node (lf 17248936113) (lf 101164465160204) (lf 17248936113) (lf 17248936113))) (node (node (lf 14161207443) (lf 4295442443) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 100059853570102) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384919) (lf 1130488178931875862) (lf 14564384919) (lf 14564384919)) (node (lf 2056411) (lf 101165404733460) (lf 2056411) (lf 2056411))) (node (node (lf 15944730714125) (lf 10469212184) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412128323) (lf 1053954470104891450) (lf 46734412128323) (lf 46734412128323)) (node (lf 14832738461) (lf 1130525563669954602) (lf 14832738461) (lf 14832738461)) (node (lf 3522841) (lf 7969876227838769135638) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335443) (lf 3227993) (lf 1071957877524906022) (lf 1335443)) (node (lf 127005875364007) (lf 7527091322972686172188) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 9150620998433449492552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355938164705535279146) (lf 738665112659066888) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 139275) (lf 4295163911) (lf 139275) (lf 139275)) (node (lf 7449600047) (lf 1026915279751823404) (lf 7449600047) (lf 7449600047)) (node (lf 14027448525) (lf 138001460928574) (lf 14027448525) (lf 14027448525)) (node (lf 811059) (lf 828747003226963980) (lf 811059) (lf 811059))) (node (node (lf 47832447049751) (lf 125353654517824) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638576115739) (lf 1026920777310011446) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426865689) (lf 765696606900404250) (lf 66526426865689) (lf 66526426865689)) (node (lf 7449862207) (lf 855774093314916372) (lf 7449862207) (lf 7449862207))) (node (node (lf 2214846487) (lf 100059450884120) (lf 2214846487) (lf 2214846487)) (node (lf 117111747322053) (lf 1053967664244621370) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913040483) (lf 1130511271360757822) (lf 6913040483) (lf 6913040483)) (node (lf 3260711) (lf 828753601236353050) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221568645) (lf 3457381) (lf 972870984980430890) (lf 13221568645)) (node (lf 1333122667527847972) (lf 1116978477548388380) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 59928820162635) (lf 126457528238156) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315693645) (lf 792708308187611144) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695919) (lf 981870490002604060) (lf 1695919) (lf 1695919)) (node (lf 4362477585) (lf 7896107278036934131756) (lf 4362477585) (lf 4362477585)) (node (lf 14698602707) (lf 1130522262853320712) (lf 14698602707) (lf 14698602707)) (node (lf 958549) (lf 7010501415318493364236) (lf 958549) (lf 958549))) (node (node (lf 48929945346069) (lf 1026937272601968724) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362592315) (lf 116560447045686) (lf 4362592315) (lf 4362592315)) (node (lf 51133398212635) (lf 1130511269347491872) (lf 51133398212635) (lf 51133398212635)) (node (lf 3514795) (lf 999903577189629972) (lf 3514795) (lf 3514795))) (node (node (lf 12819095703) (lf 117653516058648) (lf 12819095703) (lf 12819095703)) (node (lf 14430052547) (lf 1117004865827602496) (lf 14430052547) (lf 14430052547)) (node (lf 59930430971973) (lf 1130525566220091472) (lf 59930430971973) (lf 59930430971973)) (node (lf 3424567) (lf 747685506053357600) (lf 3424567) (lf 3424567)))) (node (node (node (lf 109960827576452) (lf 3391859) (lf 972891881070067792) (lf 109960827576452)) (node (lf 1053937981793255562) (lf 112160655638556) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 130306155323533) (lf 8634103163766457532500) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960527) (lf 7674755336560062316552) (lf 7449960527) (lf 7449960527))) (node (node (lf 14026940557) (lf 11543085067) (lf 14026940557) (lf 14026940557)) (node (lf 1507506) (lf 8043744281021662281772) (lf 1507506) (lf 1507506)) (node (lf 990910679573217476) (lf 1130514566540247052) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16577650871) (lf 7969903243938975268876) (lf 16577650871) (lf 16577650871))) (node (node (lf 85232590957989897477251082) (lf 15704612970) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1441187619047604256) (lf 109955995140154) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9224371956933029675162) (lf 1130496976098770982) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244303) (lf 7010510428015306260502) (lf 3244303) (lf 3244303))) (node (node (lf 10805805200) (lf 1035940071326973976) (lf 10805805200) (lf 10805805200)) (node (lf 44535120437257) (lf 1117012562409111616) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029942616103) (lf 675614712372822024) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473729) (lf 7969876233336327274528) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 286731) (lf 3293521) (lf 828759099599880230) (lf 286731)) (node (lf 15369281699) (lf 774704902110019612) (lf 15369281699) (lf 15369281699)) (node (lf 972891882211803272) (lf 117661166649416) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 8121032805) (lf 7674539163777948139528) (lf 8121032805) (lf 8121032805))) (node (node (lf 95118293082253) (lf 3359103) (lf 1071975465952804952) (lf 95118293082253)) (node (lf 1062944631225090188) (lf 819749694476828716) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714443) (lf 136354743648356) (lf 16040714443) (lf 16040714443)) (node (lf 140753462198480) (lf 936825693675880460) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 46730922074131) (lf 117653516009483) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015642742935) (lf 981884780365168694) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967038103) (lf 1130496975025029142) (lf 14967038103) (lf 14967038103)) (node (lf 761917) (lf 738678302235164692) (lf 761917) (lf 761917))) (node (node (lf 85837127663781805736280076) (lf 94561892663320) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 55531042054213) (lf 14362001466) (lf 55531042054213) (lf 55531042054213)) (node (lf 6376087631) (lf 1130507971886301232) (lf 6376087631) (lf 6376087631)) (node (lf 3277083) (lf 972859989864153110) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1089541) (lf 3391835) (lf 855775195645329446) (lf 1089541)) (node (lf 126456052433063) (lf 100066027552796) (lf 126456052433063) (lf 126456052433063)) (node (lf 129206375243971) (lf 116561923440716) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411962059) (lf 7010510420318724866056) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385055) (lf 196619) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 900814488306450476) (lf 16040468655) (lf 16040468655)) (node (lf 14027432081) (lf 1130485978969063432) (lf 14027432081) (lf 14027432081)) (node (lf 2023651) (lf 7969687071156861091852) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546408279848181766) (lf 954873081494143048) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11584834534455804051482) (lf 7527172402059630149686) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 12691900403601361141784) (lf 1130507970409906202) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 210014103650366) (lf 909818389160312852) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 4228112411) (lf 1026920777309929496) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853765) (lf 1117021358502264890) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504023779) (lf 1130522266477199422) (lf 15504023779) (lf 15504023779)) (node (lf 3522857) (lf 8781415875692177211418) (lf 3522857) (lf 3522857)))) (node (node (node (lf 882795696314450053) (lf 3408231) (lf 855780693203468336) (lf 882795696314450053)) (node (lf 1400875) (lf 963856087936139292) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 8634103159368411021388) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726117) (lf 936849886690279432) (lf 15906726117) (lf 15906726117))) (node (node (lf 2214731789) (lf 1035913685531148316) (lf 2214731789) (lf 2214731789)) (node (lf 97318457409680) (lf 9150485875051465343020) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698569875) (lf 76973665845260) (lf 14698569875) (lf 14698569875)) (node (lf 8121147479) (lf 7453232280287582666764) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619751945) (lf 14630871130) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228341815) (lf 117659958689846) (lf 4228341815) (lf 4228341815)) (node (lf 12765570287955625001034) (lf 137999447556128) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3211529) (lf 999917870841004052) (lf 3211529) (lf 3211529))) (node (node (lf 1318945) (lf 126450682822680) (lf 1318945) (lf 1318945)) (node (lf 15503909065) (lf 1026937269984591936) (lf 15503909065) (lf 15503909065)) (node (lf 107598678076773038304280612) (lf 138003205652568) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391803) (lf 792721502327144480) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1138699) (lf 3375481) (lf 122058139566174) (lf 1138699)) (node (lf 59926672416811) (lf 8412670146501176623132) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854109071898132620) (lf 8412697199984778100822) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503516619794991923246) (lf 8191327221019652587528) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 11879587985) (lf 1116987274916986924) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 8412697176895033917484) (lf 34638307581975) (lf 34638307581975)) (node (lf 120960776315076) (lf 1130534357749841932) (lf 120960776315076) (lf 120960776315076)) (node (lf 1693419988264583272) (lf 972854492306014220) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 120407060603027) (lf 1035953267949748324) (lf 120407060603027) (lf 120407060603027)) (node (lf 5570650179) (lf 119852807749690) (lf 5570650179) (lf 5570650179)) (node (lf 1810525) (lf 1130514568285077542) (lf 1810525) (lf 1810525)) (node (lf 3178773) (lf 7453250300183650320406) (lf 3178773) (lf 3178773))) (node (node (lf 3422904355) (lf 1035944469373550616) (lf 3422904355) (lf 3422904355)) (node (lf 57730333810761) (lf 16643981376) (lf 57730333810761) (lf 57730333810761)) (node (lf 13208400242012188368934) (lf 792708304429285384) (lf 13208400242012188368934) (lf 13208400242012188368934)) (node (lf 3178821) (lf 828753601907441700) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 792724800862027814) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 8043555121041219354652) (lf 15369281669) (lf 15369281669)) (node (lf 50032947060803) (lf 9150566955237920948296) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030211084363) (lf 828750301493461000) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 112710479093893) (lf 3473791) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719399) (lf 100067101294636) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 9150621013826612281444) (lf 1712209) (lf 1712209)) (node (lf 140753461969072) (lf 1071933684510261260) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 83418980732527781374738436) (lf 475147) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651925142) (lf 1053942375476838454) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603593) (lf 1130514567211335702) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056413) (lf 101165807435796) (lf 2056413) (lf 2056413))) (node (node (lf 121506840682637) (lf 954857684640038936) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681115941660810297348) (lf 14630469690) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 122610245099679) (lf 1130522265537675312) (lf 122610245099679) (lf 122610245099679)) (node (lf 3440925) (lf 6125039693076896153626) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3244383) (lf 8191327237512327004198) (lf 4630585349)) (node (lf 7046750245) (lf 85766202408988) (lf 7046750245) (lf 7046750245)) (node (lf 8043708269824413548682) (lf 8043744298613848326220) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9224444023324234498250) (lf 747672311913824264) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1302673) (lf 128652189450264) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 981879282807078956) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 1130494775062216712) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 6125039685380314759180) (lf 2056403) (lf 2056403))) (node (node (lf 118209782210711) (lf 981896878281670732) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124077) (lf 8633977046484216512566) (lf 4094124077) (lf 4094124077)) (node (lf 136903762026697) (lf 137999044902938) (lf 136903762026697) (lf 136903762026697)) (node (lf 3219847) (lf 855780690384781332) (lf 3219847) (lf 3219847))) (node (node (lf 6375858207) (lf 117653516009496) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311429) (lf 1035937872303685696) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772475619) (lf 1130514570298343492) (lf 15772475619) (lf 15772475619)) (node (lf 3260715) (lf 8191210137324945391642) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122313) (lf 3391851) (lf 1071953475720249392) (lf 1122313)) (node (lf 90068884532267570048622602) (lf 1035913683047809052) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510062301387) (lf 8412679184486756958292) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941709) (lf 7674701293364533772296) (lf 1941709) (lf 1941709))) (node (node (lf 3288473609) (lf 819749693805658123) (lf 3288473609) (lf 3288473609)) (node (lf 3959840787) (lf 8486421102795223040044) (lf 3959840787) (lf 3959840787)) (node (lf 48933972254741) (lf 720652914045222924) (lf 48933972254741) (lf 48933972254741)) (node (lf 974903) (lf 7453250294686092181516) (lf 974903) (lf 974903))) (node (node (lf 10330573015638421438472) (lf 15301640199) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12819284142) (lf 8486484158687564480566) (lf 12819284142) (lf 12819284142)) (node (lf 122610379350219) (lf 1130500274499485732) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178765) (lf 6493974572352735019030) (lf 3178765) (lf 3178765))) (node (node (lf 10625473221738958618640) (lf 954873077803057176) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 117661570236610) (lf 981902372551442496) (lf 117661570236610) (lf 117661570236610)) (node (lf 125909316706469) (lf 138004682096744) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522875) (lf 936849888300892192) (lf 3522875) (lf 3522875)))) (node (node (node (lf 614411) (lf 3473785) (lf 936853183077679166) (lf 614411)) (node (lf 90673421238059478307651596) (lf 117658213859356) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436465227) (lf 128657222615126) (lf 5436465227) (lf 5436465227)) (node (lf 16040911055) (lf 1071931485487693832) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 100059853537291) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503480342) (lf 126455380754476) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 103367511432038939215151126) (lf 137999715434516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775325369) (lf 101165136265236) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 981871590655615114) (lf 819740897712504856) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 14161584323) (lf 128649974513722) (lf 14161584323) (lf 14161584323)) (node (lf 6241820749) (lf 137999850209318) (lf 6241820749) (lf 6241820749)) (node (lf 3326229) (lf 855785094336987158) (lf 3326229) (lf 3326229))) (node (node (lf 12013838499) (lf 1026940568519524376) (lf 12013838499) (lf 12013838499)) (node (lf 12101532535098123517960) (lf 1117019159478976576) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16577847527) (lf 972852292208459784) (lf 16577847527) (lf 16577847527)) (node (lf 3342661) (lf 7010528450110397169700) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90117) (lf 3260747) (lf 101166076461092) (lf 90117)) (node (lf 12013887651) (lf 15704342552) (lf 12013887651) (lf 12013887651)) (node (lf 14564335817) (lf 8486421118188385828936) (lf 14564335817) (lf 14564335817)) (node (lf 66527500755045) (lf 6493929528659879837704) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155085) (lf 3375485) (lf 972885278631592004) (lf 1155085)) (node (lf 95119232770189) (lf 125354795368476) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 128657491050586) (lf 7449862223) (lf 7449862223)) (node (lf 16040960209) (lf 747674506507747340) (lf 16040960209) (lf 16040960209))) (node (node (lf 5570256915) (lf 12214255623) (lf 5570256915) (lf 5570256915)) (node (lf 135802505339063) (lf 9150611975841031946284) (lf 135802505339063) (lf 135802505339063)) (node (lf 14967054551) (lf 138002265882644) (lf 14967054551) (lf 14967054551)) (node (lf 136905708208312) (lf 738675003700232212) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 18143888236557) (lf 954848888546885656) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 981896874993221690) (lf 14161633475) (lf 14161633475)) (node (lf 14832853149) (lf 1130514568553513002) (lf 14832853149) (lf 14832853149)) (node (lf 3293463) (lf 8191210135125922136086) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204363) (lf 3424599) (lf 972878685722574886) (lf 1204363)) (node (lf 6912663591) (lf 9150359765465805717532) (lf 6912663591) (lf 6912663591)) (node (lf 99739700883462732043010058) (lf 8486529204579442917448) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 6493992579054663139336) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7527046280383705464964) (lf 85771235328024) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 918828887084318764) (lf 7449468971) (lf 7449468971)) (node (lf 1513254010252492816) (lf 137999716098084) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 974931) (lf 6051225687487578062860) (lf 974931) (lf 974931))) (node (node (lf 30238650343447) (lf 136348770959418) (lf 30238650343447) (lf 30238650343447)) (node (lf 16644513974) (lf 963870381587300406) (lf 16644513974) (lf 16644513974)) (node (lf 66526426882073) (lf 1130491477735243802) (lf 66526426882073) (lf 66526426882073)) (node (lf 7986864223) (lf 87967909806100) (lf 7986864223) (lf 7986864223))) (node (node (lf 120957017759884) (lf 1035922479140667416) (lf 120957017759884) (lf 120957017759884)) (node (lf 117111747289283) (lf 15435874362) (lf 117111747289283) (lf 117111747289283)) (node (lf 122609909481630) (lf 138003608961118) (lf 122609909481630) (lf 122609909481630)) (node (lf 3277089) (lf 7453205266386399789082) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630814725) (lf 3375461) (lf 7453340383171314171946) (lf 4630814725)) (node (lf 7046832165) (lf 10469457948) (lf 7046832165) (lf 7046832165)) (node (lf 1679437) (lf 8486484170782192386124) (lf 1679437) (lf 1679437)) (node (lf 7315742821) (lf 7010555456314998652936) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695883) (lf 85771235622940) (lf 1695883) (lf 1695883)) (node (lf 3288719405) (lf 1116987273641459756) (lf 3288719405) (lf 3288719405)) (node (lf 14698586323) (lf 1130511267736879112) (lf 14698586323) (lf 14698586323)) (node (lf 1126035161941164210) (lf 7453205258689818394636) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 963870386419851410) (lf 1053954472319729740) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564735) (lf 8412634131997808754742) (lf 1564735) (lf 1564735)) (node (lf 136354006221000) (lf 1130500274231050272) (lf 136354006221000) (lf 136354006221000)) (node (lf 3293443) (lf 882809985133166612) (lf 3293443) (lf 3293443))) (node (node (lf 10671579287) (lf 109955995140120) (lf 10671579287) (lf 10671579287)) (node (lf 8412670170696942895236) (lf 1026932871938015296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8634112179769926238370) (lf 1130525565817438282) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3309873) (lf 6494001599448057430048) (lf 3309873) (lf 3309873)))) (node (node (node (lf 110510650499205) (lf 3342703) (lf 936856486981271620) (lf 110510650499205)) (node (lf 8633859947400709554314) (lf 109961632350236) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510062301381) (lf 128657088397396) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 7674728314962298044424) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 94567328645164) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 116559775957036) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237843) (lf 792710508083281932) (lf 121510599237843) (lf 121510599237843)) (node (lf 16712130743) (lf 101164465848332) (lf 16712130743) (lf 16712130743))) (node (node (lf 50031738707987) (lf 15436177510) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356162593) (lf 8486529194683838267446) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245001371) (lf 1130525563267301412) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326221) (lf 7010501420816051503126) (lf 3326221) (lf 3326221))) (node (node (lf 10805821596) (lf 981896874993221656) (lf 10805821596) (lf 10805821596)) (node (lf 1646665) (lf 1026940568519524416) (lf 1646665) (lf 1646665)) (node (lf 1062975421309026468) (lf 7453115184498247565320) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3375425) (lf 7969849211738563002400) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155655) (lf 3211601) (lf 1071946878650482724) (lf 155655)) (node (lf 6778363941) (lf 1117021358502264856) (lf 6778363941) (lf 6778363941)) (node (lf 114912455598217) (lf 8486457146985404858440) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121032807) (lf 7969669054559328321544) (lf 8121032807) (lf 8121032807))) (node (node (lf 81000833945388945089052676) (lf 3473789) (lf 999913473465630800) (lf 81000833945388945089052676)) (node (lf 792728653582860428) (lf 8486529180390187106332) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040730831) (lf 9150639022727563657306) (lf 16040730831) (lf 16040730831)) (node (lf 16040730801) (lf 855760899175251980) (lf 16040730801) (lf 16040730801))) (node (node (lf 12013756563) (lf 9328656442) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841255) (lf 900819985864540214) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967038163) (lf 1130491477466808342) (lf 14967038163) (lf 14967038163)) (node (lf 958573) (lf 855768595756695572) (lf 958573) (lf 958573))) (node (node (lf 18143888187405) (lf 1026906483658555416) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042021443) (lf 981901273039798330) (lf 55531042021443) (lf 55531042021443)) (node (lf 995415378645057692) (lf 138000118644778) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3162395) (lf 882787997316579350) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597587) (lf 3277145) (lf 7231979452087373643814) (lf 1597587)) (node (lf 100067236438178) (lf 7822239228152575868956) (lf 100067236438178) (lf 100067236438178)) (node (lf 120410416455883) (lf 9150639012831959007304) (lf 120410416455883) (lf 120410416455883)) (node (lf 13355929156955920744490) (lf 8781388844198808289288) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 253969) (lf 9328656408) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 1035922479140782124) (lf 11879702699) (lf 11879702699)) (node (lf 14027448521) (lf 138003608412254) (lf 14027448521) (lf 14027448521)) (node (lf 679987) (lf 7010456379322219577356) (lf 679987) (lf 679987))) (node (node (lf 84022336846697872777953286) (lf 128652189450304) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638576050203) (lf 1035927976698970166) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426767385) (lf 1130496975293464602) (lf 66526426767385) (lf 66526426767385)) (node (lf 210014640652382) (lf 792724797103849492) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 4228128799) (lf 100059853537304) (lf 4228128799) (lf 4228128799)) (node (lf 125907840344261) (lf 1117018059967332410) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181475939) (lf 909831586185822270) (lf 7181475939) (lf 7181475939)) (node (lf 3309863) (lf 828755800259641370) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3506533) (lf 855785096081817648) (lf 11074117765)) (node (lf 1333122666856742920) (lf 900805692213428252) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 44535388921869) (lf 128656551526476) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693613) (lf 8781442887394336833544) (lf 7315693613) (lf 7315693613))) (node (node (lf 927837191354318986) (lf 10469212171) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11215908654132681342992) (lf 109962706092076) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134467) (lf 1130525561388253192) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 7453223273088327909388) (lf 2023543) (lf 2023543))) (node (node (lf 18143619768329) (lf 1035944471856726100) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356211759) (lf 8412670160794827784246) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232909905947) (lf 1130514567882424352) (lf 52232909905947) (lf 52232909905947)) (node (lf 3547567) (lf 104460584468500) (lf 3547567) (lf 3547567))) (node (node (lf 14966579351) (lf 119852807749656) (lf 14966579351) (lf 14966579351)) (node (lf 15503794371) (lf 963886874261880896) (lf 15503794371) (lf 15503794371)) (node (lf 57731139018789) (lf 138002668781648) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473719) (lf 7010528447911373914144) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13422895236) (lf 3506547) (lf 114361558171728) (lf 13422895236)) (node (lf 1417261) (lf 8412634117704157593628) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 9150611997831264501844) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960495) (lf 7969903241739952013320) (lf 7449960495) (lf 7449960495))) (node (node (lf 10805715081) (lf 11543863340) (lf 10805715081) (lf 10805715081)) (node (lf 1458340) (lf 117659287601196) (lf 1458340) (lf 1458340)) (node (lf 120960776315090) (lf 1130517865075179532) (lf 120960776315090) (lf 120960776315090)) (node (lf 1117028512710705334) (lf 8191264172823892541452) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 85232590957989897410068490) (lf 16643981319) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1441187618913386528) (lf 112155286831162) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 9224371956933029609626) (lf 1130500274633703462) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260687) (lf 7969741119849947774998) (lf 3260687) (lf 3260687))) (node (node (lf 1335331) (lf 981901273039798296) (lf 1335331) (lf 1335331)) (node (lf 57730333745221) (lf 15301640256) (lf 57730333745221) (lf 57730333745221)) (node (lf 13208400242012188368994) (lf 693629111150739464) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3506497) (lf 8191327234213792120864) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 286739) (lf 3342673) (lf 7010555472807673069606) (lf 286739)) (node (lf 11611185285) (lf 7379472334386467536924) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 8634040106774604464200) (lf 1663051) (lf 1663051)) (node (lf 7047258185) (lf 6051252706886319079432) (lf 7047258185) (lf 7047258185))) (node (node (lf 112710479126669) (lf 3383707) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062946280693858444) (lf 7379517379178834346028) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1827023) (lf 128658296356966) (lf 1827023) (lf 1827023)) (node (lf 140753462198448) (lf 972854491231715340) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 46731190542357) (lf 117657073008698) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505322647) (lf 12214288438) (lf 135802505322647) (lf 135802505322647)) (node (lf 16577650839) (lf 1130500273559961622) (lf 16577650839) (lf 16577650839)) (node (lf 1711431637323710524) (lf 747685501624123412) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 85837127663780156267462668) (lf 94562295316504) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 55531042086981) (lf 1026938369496236090) (lf 55531042086981) (lf 55531042086981)) (node (lf 6376087583) (lf 1130511270421233712) (lf 6376087583) (lf 6376087583)) (node (lf 3293467) (lf 8781623039076013375510) (lf 3293467) (lf 3293467)))) (node (node (node (lf 872488965) (lf 3490139) (lf 7674728331454972461094) (lf 872488965)) (node (lf 1035927981531652258) (lf 8412535038512355262492) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129207314784459) (lf 8412670172889455689804) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411962027) (lf 7674593206973476683784) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647199) (lf 1138712) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 918828887084367916) (lf 11745452199) (lf 11745452199)) (node (lf 14027399313) (lf 1130488177992351752) (lf 14027399313) (lf 14027399313)) (node (lf 2023635) (lf 8191048000041778364428) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546408279781031942) (lf 13422362631) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11584834534455803985946) (lf 7822320307239519846454) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 119311441764553) (lf 1130514567479771162) (lf 119311441764553) (lf 119311441764553)) (node (lf 2105593) (lf 972868784883023892) (lf 2105593) (lf 2105593))) (node (node (lf 6375596059) (lf 1035927976698888216) (lf 6375596059) (lf 6375596059)) (node (lf 125907571875973) (lf 918844280247222336) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772459235) (lf 1130525565012131902) (lf 15772459235) (lf 15772459235)) (node (lf 3162411) (lf 972878684917268506) (lf 3162411) (lf 3162411)))) (node (node (node (lf 73735) (lf 3424615) (lf 8191327243009885143088) (lf 73735)) (node (lf 58827831877675) (lf 981870486714056732) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388872717) (lf 9150611993433217990732) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726093) (lf 972878683709308936) (lf 15906726093) (lf 15906726093))) (node (node (lf 3288473613) (lf 1053928084040663068) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 8043699245025388494892) (lf 1466419) (lf 1466419)) (node (lf 8043744303020015894674) (lf 137998104690700) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147447) (lf 747674510937079820) (lf 8121147447) (lf 8121147447))) (node (node (lf 48930482233365) (lf 1026940571136852058) (lf 48930482233365) (lf 48930482233365)) (node (lf 4228309039) (lf 8412679167994082541622) (lf 4228309039) (lf 4228309039)) (node (lf 12765570287955625000986) (lf 1130534359092019232) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3227913) (lf 118754235842580) (lf 3227913) (lf 3227913))) (node (node (lf 35736342749209) (lf 128649974513688) (lf 35736342749209) (lf 35736342749209)) (node (lf 14430101699) (lf 1035944469373550656) (lf 14430101699) (lf 14430101699)) (node (lf 107598678058756990325784612) (lf 1130534362850115672) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3440955) (lf 855785095008075808) (lf 3440955) (lf 3440955)))) (node (node (node (lf 106507) (lf 3408249) (lf 7674728344649111994430) (lf 106507)) (node (lf 24741897609229) (lf 8634031075386093895708) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 8634058128869695373398) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943847) (lf 972852293282758664) (lf 16040943847) (lf 16040943847))) (node (node (lf 14027071633) (lf 100059450884103) (lf 14027071633) (lf 14027071633)) (node (lf 11437260579116744491030) (lf 8486484153190006341676) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1761367) (lf 137998775795732) (lf 1761367) (lf 1761367)) (node (lf 1693419988264583256) (lf 693636807732150292) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 120407194820755) (lf 1053967666459263076) (lf 120407194820755) (lf 120407194820755)) (node (lf 6644392003) (lf 524346) (lf 6644392003) (lf 6644392003)) (node (lf 6241869909) (lf 1130517866820010022) (lf 6241869909) (lf 6241869909)) (node (lf 3195157) (lf 7010555464011580047382) (lf 3195157) (lf 3195157))) (node (node (lf 6644129827) (lf 1053958868151468056) (lf 6644129827) (lf 6644129827)) (node (lf 48933703852041) (lf 1035953265466703936) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911075) (lf 101164196724744) (lf 16040911075) (lf 16040911075)) (node (lf 3195205) (lf 7010510435711887654948) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 855785095410728998) (lf 1138821)) (node (lf 1026915284114751620) (lf 94568469331996) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829040083011) (lf 125357748158536) (lf 58829040083011) (lf 58829040083011)) (node (lf 61030211084331) (lf 7010483398720960593928) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 112711552835717) (lf 3506559) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259887) (lf 8412535047308448284716) (lf 4228259887) (lf 4228259887)) (node (lf 44535523156041) (lf 137997837049864) (lf 44535523156041) (lf 44535523156041)) (node (lf 140753327751344) (lf 5682272791614206427148) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 10182981044251920580612) (lf 1138746) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076626847213796245654) (lf 1116992771199549494) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882133) (lf 1130517865746268182) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105581) (lf 855771894291628052) (lf 2105581) (lf 2105581))) (node (node (lf 87971467575436) (lf 963864884028997656) (lf 87971467575436) (lf 87971467575436)) (node (lf 97926681115943860034904068) (lf 1026940568519524410) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 122610177982670) (lf 1130525564072607792) (lf 122610177982670) (lf 122610177982670)) (node (lf 3490077) (lf 6272613645666841002010) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3277151) (lf 972868785957175334) (lf 1409392645)) (node (lf 3288653833) (lf 900805692213379100) (lf 3288653833) (lf 3288653833)) (node (lf 8634004080183119200394) (lf 117661435084876) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224444023324234498218) (lf 8781397851398063046664) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1433745) (lf 136348770959384) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 11543248940) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 1130496974085505032) (lf 6107603027) (lf 6107603027)) (node (lf 2056371) (lf 6272613637970259607564) (lf 2056371) (lf 2056371))) (node (node (lf 100066162565266) (lf 13690830855) (lf 100066162565266) (lf 100066162565266)) (node (lf 4094124061) (lf 9150485880549023481910) (lf 4094124061) (lf 4094124061)) (node (lf 1117012018962530504) (lf 1130534358689366042) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3227907) (lf 972874282441244692) (lf 3227907) (lf 3227907))) (node (node (lf 10805829787) (lf 119852807700504) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182341) (lf 1053952271081603136) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007363) (lf 1130525565414785092) (lf 15504007363) (lf 15504007363)) (node (lf 3309867) (lf 8191327230915257237530) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1677860873) (lf 3457387) (lf 972881985465417790) (lf 1677860873)) (node (lf 90068884532267569981440010) (lf 1053928081825726492) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082829) (lf 119860995244116) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941677) (lf 7969849198544423469064) (lf 1941677) (lf 1941677))) (node (node (lf 5435957257) (lf 94561892663303) (lf 5435957257) (lf 5435957257)) (node (lf 1499315) (lf 8633995055385167888428) (lf 1499315) (lf 1499315)) (node (lf 102762974726248130400632900) (lf 1130491476795719692) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986798647) (lf 8191120057635816423436) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 15301640203) (lf 1269787) (lf 1269787)) (node (lf 12819284126) (lf 125356540198966) (lf 12819284126) (lf 12819284126)) (node (lf 122610379350171) (lf 138001058660388) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195149) (lf 828750302432985110) (lf 3195149) (lf 3195149))) (node (node (lf 10625612834976808796176) (lf 981894675969933336) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 126457663258818) (lf 14362001472) (lf 126457663258818) (lf 126457663258818)) (node (lf 130307497435301) (lf 630578715964833800) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244351) (lf 972878685319921696) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1155211) (lf 3506553) (lf 8191327250706466537534) (lf 1155211)) (node (lf 90673421238057828838834188) (lf 119857237147676) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6376005711) (lf 136353804124246) (lf 6376005711) (lf 6376005711)) (node (lf 16040911023) (lf 675616911396077580) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 100064886784054) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 128654404042796) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104419557713788950) (lf 137999849668628) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141303956054201) (lf 855766396733407252) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 981870491076804746) (lf 85765799510040) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15235326147) (lf 136347495432250) (lf 15235326147) (lf 15235326147)) (node (lf 6241820701) (lf 1130534359494672422) (lf 6241820701) (lf 6241820701)) (node (lf 3162391) (lf 972878684648833046) (lf 3162391) (lf 3162391))) (node (node (lf 15235063971) (lf 1035947767908483096) (lf 15235063971) (lf 15235063971)) (node (lf 99135754527527676485861384) (lf 1117021358502264896) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 135805726941351) (lf 999873890375335944) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408201) (lf 828759099465662500) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 7969849213937586257956) (lf 155653)) (node (lf 15235113123) (lf 16643981336) (lf 15235113123) (lf 15235113123)) (node (lf 14027399305) (lf 9150503904843137646664) (lf 14027399305) (lf 14027399305)) (node (lf 57731273498697) (lf 828744803935240200) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 24740152582149) (lf 3391869) (lf 999906876395864132) (lf 24740152582149)) (node (lf 130303739125901) (lf 126454307012636) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448523) (lf 136354072559706) (lf 14027448523) (lf 14027448523)) (node (lf 16040960177) (lf 765688905285664780) (lf 16040960177) (lf 16040960177))) (node (node (lf 10403111059) (lf 12214255627) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 8634112148975479734316) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653084887) (lf 138003608223764) (lf 135804653084887) (lf 135804653084887)) (node (lf 140754200232120) (lf 747682203089190932) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 33537319477275) (lf 963856087935844376) (lf 33537319477275) (lf 33537319477275)) (node (lf 15235375299) (lf 13690830906) (lf 15235375299) (lf 15235375299)) (node (lf 14832804045) (lf 1130517867088445482) (lf 14832804045) (lf 14832804045)) (node (lf 3326231) (lf 855766399552307222) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335435) (lf 3490135) (lf 999900283486847014) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 819740897981153308) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291179273090748661770) (lf 8634103157169387765832) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 58830516477995) (lf 828752500516749320) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 7527046286980976582794) (lf 94567328481304) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 981879282807029804) (lf 4228243495) (lf 4228243495)) (node (lf 1513254010118275088) (lf 138000118751274) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 974899) (lf 6125012663782550487052) (lf 974899) (lf 974899))) (node (node (lf 47832447000599) (lf 117653516058635) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638710399003) (lf 981884780365217846) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526426865737) (lf 1130493676758532122) (lf 66526426865737) (lf 66526426865737)) (node (lf 7986864191) (lf 765702099425329172) (lf 7986864191) (lf 7986864191))) (node (node (lf 1302559) (lf 1053936877918584856) (lf 1302559) (lf 1302559)) (node (lf 125907840311491) (lf 15704342586) (lf 125907840311491) (lf 125907840311491)) (node (lf 1004422578034032798) (lf 16845832296) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3326241) (lf 7969714100451206758426) (lf 3326241) (lf 3326241)))) (node (node (node (lf 9463472261) (lf 3391845) (lf 7969849217236121141290) (lf 9463472261)) (node (lf 7046733833) (lf 1026906483658801180) (lf 7046733833) (lf 7046733833)) (node (lf 44535388921925) (lf 8634058123372137234508) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742797) (lf 7969786148149640167432) (lf 7315742797) (lf 7315742797))) (node (node (lf 1433759) (lf 900805696709787676) (lf 1433759) (lf 1433759)) (node (lf 4362477615) (lf 7527172396562072010796) (lf 4362477615) (lf 4362477615)) (node (lf 14295916739) (lf 1130514566271811592) (lf 14295916739) (lf 14295916739)) (node (lf 991349) (lf 7969714092754625363980) (lf 991349) (lf 991349))) (node (node (lf 18143619768341) (lf 1117004867103031372) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356244535) (lf 8486421108292781178934) (lf 35738356244535) (lf 35738356244535)) (node (lf 136354006204616) (lf 138001058627616) (lf 136354006204616) (lf 136354006204616)) (node (lf 3318163) (lf 909831583300042772) (lf 3318163) (lf 3318163))) (node (node (lf 12819095707) (lf 112155286831128) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 1035940071326974016) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 138002266128458) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 828753601639006240) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9664798852) (lf 3482023) (lf 972885284000301124) (lf 9664798852)) (node (lf 1053937981860438154) (lf 9150485866255372320796) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 114912724033677) (lf 136353669906516) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960551) (lf 7969876220142187741192) (lf 7449960551) (lf 7449960551))) (node (node (lf 10805715085) (lf 981879282806915079) (lf 10805715085) (lf 10805715085)) (node (lf 12416606373) (lf 8634031084182186917932) (lf 12416606373) (lf 12416606373)) (node (lf 119311307530437) (lf 1130500272888872972) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781975) (lf 7453340366678639755276) (lf 16577781975) (lf 16577781975))) (node (node (lf 85231410240267290920763402) (lf 15704342535) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1441187619047702576) (lf 8634103147273783115830) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 120410684874907) (lf 137999715991588) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162383) (lf 6494001593950499291158) (lf 3162383) (lf 3162383))) (node (node (lf 88521290514576) (lf 13690830872) (lf 88521290514576) (lf 88521290514576)) (node (lf 48933703852101) (lf 1035947767908483136) (lf 48933703852101) (lf 48933703852101)) (node (lf 129757741613220) (lf 7674476113383164837896) (lf 129757741613220) (lf 129757741613220)) (node (lf 3408193) (lf 8191210140623480274976) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548871) (lf 3244369) (lf 828755801064947750) (lf 548871)) (node (lf 11611185315) (lf 6715389547731715719196) (lf 11611185315) (lf 11611185315)) (node (lf 119310502109321) (lf 8634031099575349706824) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274569) (lf 675614717875765256) (lf 7047274569) (lf 7047274569))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 1071971067906293840) (lf 81000834017446539126980612)) (node (lf 1062946280693907620) (lf 8634103132980131954716) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1695947) (lf 126459138850916) (lf 1695947) (lf 1695947)) (node (lf 15906513073) (lf 882782497342128140) (lf 15906513073) (lf 15906513073))) (node (node (lf 14161240211) (lf 112159514787898) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 918834384642457654) (lf 105015642841239) (lf 105015642841239)) (node (lf 14430134423) (lf 1130493676490096662) (lf 14430134423) (lf 14430134423)) (node (lf 893021) (lf 882790193923571732) (lf 893021) (lf 893021))) (node (node (lf 51129505521677) (lf 1053928081825431576) (lf 51129505521677) (lf 51129505521677)) (node (lf 46734412161093) (lf 14227767354) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 1130534359763107882) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 8781532967083465801750) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597603) (lf 3342681) (lf 7674701309857208188966) (lf 1597603)) (node (lf 126455515504802) (lf 7896026204447548293148) (lf 126455515504802) (lf 126455515504802)) (node (lf 129206509478091) (lf 7896161338824648720460) (lf 129206509478091) (lf 129206509478091)) (node (lf 13355938164155175485482) (lf 6494001586253917896712) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 385041) (lf 116557561364504) (lf 385041) (lf 385041)) (node (lf 11879702695) (lf 1053936877918699564) (lf 11879702695) (lf 11879702695)) (node (lf 14027432137) (lf 1130480481410842632) (lf 14027432137) (lf 14027432137)) (node (lf 13651122103079349665842) (lf 7231817308207136849932) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 84023517438318590189256710) (lf 136348770959424) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 32439015923739) (lf 1053942375476887606) (lf 32439015923739) (lf 32439015923739)) (node (lf 12691760790363645214744) (lf 1130500273828397082) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 210014640652350) (lf 101166210138132) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 6375612447) (lf 981884780365135896) (lf 6375612447) (lf 6375612447)) (node (lf 112713432342661) (lf 1053968763756265530) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778806307) (lf 1130514569895690302) (lf 6778806307) (lf 6778806307)) (node (lf 3408169) (lf 7010528444612839030810) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13221601413) (lf 3539301) (lf 101166881767472) (lf 13221601413)) (node (lf 1333122667527847944) (lf 918820090991345692) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 42336231399437) (lf 136353133035596) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 855785093397463048) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187857) (lf 10470121500) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 8412616112101741101100) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 137997836943368) (lf 14430134419) (lf 14430134419)) (node (lf 991351) (lf 738667311682322444) (lf 991351) (lf 991351))) (node (node (lf 48930482233367) (lf 14362435670) (lf 48930482233367) (lf 48930482233367)) (node (lf 4362592311) (lf 9150539923744552026166) (lf 4362592311) (lf 4362592311)) (node (lf 52232909840411) (lf 1130517866417356832) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 972885277557686292) (lf 3383707) (lf 3383707))) (node (node (lf 14966841503) (lf 524312) (lf 14966841503) (lf 14966841503)) (node (lf 14430101705) (lf 981901273039798336) (lf 14430101705) (lf 14430101705)) (node (lf 59930162274341) (lf 1130534362313244752) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522871) (lf 828759099197227040) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13422952585) (lf 3539315) (lf 118759604682840) (lf 13422952585)) (node (lf 26941055131685) (lf 8043735265026314502172) (lf 26941055131685) (lf 26941055131685)) (node (lf 8117504253868195217548) (lf 9150639019429028773972) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449927759) (lf 7969930263337716285448) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456905) (lf 1026915282369413164) (lf 11879456905) (lf 11879456905)) (node (lf 1507492) (lf 9150548925446248644652) (lf 1507492) (lf 1507492)) (node (lf 118761551708356) (lf 1130525561656688652) (lf 118761551708356) (lf 118761551708356)) (node (lf 2039929) (lf 909804097522712588) (lf 2039929) (lf 2039929))) (node (node (lf 87421711769747) (lf 16643981323) (lf 87421711769747) (lf 87421711769747)) (node (lf 1597507) (lf 116553870213178) (lf 1597507) (lf 1597507)) (node (lf 9224362949183415074970) (lf 138001058676774) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293455) (lf 747680008495218710) (lf 3293455) (lf 3293455))) (node (node (lf 2885984291) (lf 14227767320) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 15435874368) (lf 48933166948361) (lf 48933166948361)) (node (lf 108203214782563847118798886) (lf 720650709317615624) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522881) (lf 972865487422292000) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548883) (lf 3375445) (lf 7969786164642314584102) (lf 548883)) (node (lf 15369347237) (lf 7527046286976412385308) (lf 15369347237) (lf 15369347237)) (node (lf 50033081294923) (lf 119860189937736) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121032777) (lf 6125039683181291503624) (lf 8121032777) (lf 8121032777))) (node (node (lf 112711552868493) (lf 3408255) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 7527091331768779194412) (lf 1433647) (lf 1433647)) (node (lf 1958095) (lf 136354877866086) (lf 1958095) (lf 1958095)) (node (lf 130857723101360) (lf 999876089398591500) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 46730922074117) (lf 119856096297018) (lf 46730922074117) (lf 46730922074117)) (node (lf 7010591510958326464662) (lf 1026920777309962294) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 138001058545686) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105595) (lf 765699900402040852) (lf 2105595) (lf 2105595))) (node (node (lf 88521223397517) (lf 900814488306286616) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042021381) (lf 1053959967663112250) (lf 55531042021381) (lf 55531042021381)) (node (lf 12913148743045081579550) (lf 1130514568956166192) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3326235) (lf 999881587628425238) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1409359877) (lf 3162463) (lf 7969903258232626429990) (lf 1409359877)) (node (lf 3288653861) (lf 8633895967397272535068) (lf 3288653861) (lf 3288653861)) (node (lf 129207314800843) (lf 8486457149184428113996) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411765419) (lf 7969741112153366380552) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81605370723245044590002182) (lf 125353654517784) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 954857684640202796) (lf 12819226795) (lf 12819226795)) (node (lf 941365585509941392) (lf 1130491476527284232) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023603) (lf 8781343810401557757964) (lf 2023603) (lf 2023603))) (node (node (lf 100615985488019) (lf 13422362635) (lf 100615985488019) (lf 100615985488019)) (node (lf 11584834533905444192282) (lf 7896107283534492270646) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 136903762043093) (lf 1130517866014703642) (lf 136903762043093) (lf 136903762043093)) (node (lf 3187075) (lf 91266444738580) (lf 3187075) (lf 3187075))) (node (node (lf 4228112407) (lf 1053942375476805656) (lf 4228112407) (lf 4228112407)) (node (lf 125908377247941) (lf 954873077803057216) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 138001460822078) (lf 15369789635) (lf 15369789635)) (node (lf 3195179) (lf 7453340374375221149722) (lf 3195179) (lf 3195179)))) (node (node (node (lf 188423) (lf 3457383) (lf 972874283515314224) (lf 188423)) (node (lf 90067113590792198824411146) (lf 10469507100) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132458639373) (lf 8634112166567665778764) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726061) (lf 101164197412872) (lf 15906726061) (lf 15906726061))) (node (node (lf 5435957261) (lf 1116978477548142599) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 112161729380396) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 1130485979237498892) (lf 1744981) (lf 1744981)) (node (lf 974951) (lf 828755799320117260) (lf 974951) (lf 974951))) (node (node (lf 48929945329673) (lf 1053962168901124186) (lf 48929945329673) (lf 48929945329673)) (node (lf 96111964126363120197550110) (lf 119858981978166) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12765561280206010400794) (lf 1130494776941264932) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3260681) (lf 122052770775060) (lf 3260681) (lf 3260681))) (node (node (lf 35736342732825) (lf 136347495432216) (lf 35736342732825) (lf 35736342732825)) (node (lf 15503909059) (lf 1053958868151468096) (lf 15503909059) (lf 15503909059)) (node (lf 107598678076771388835266596) (lf 138003608305758) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473723) (lf 882806692772347936) (lf 3473723) (lf 3473723)))) (node (node (node (lf 221195) (lf 3424633) (lf 7969876249829001691198) (lf 221195)) (node (lf 26941055082509) (lf 9150539909450900865052) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 125358687682646) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943823) (lf 8781623031379431981064) (lf 16040943823) (lf 16040943823))) (node (node (lf 14027202705) (lf 100059450884107) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503578662) (lf 8634058105779951190060) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232775720983) (lf 137999044263956) (lf 52232775720983) (lf 52232775720983)) (node (lf 1693419988130267224) (lf 720658405899026452) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 711654513434574986) (lf 1117021359777448042) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1614019) (lf 125351036977210) (lf 1614019) (lf 1614019)) (node (lf 6241869901) (lf 1130522264866586662) (lf 6241869901) (lf 6241869901)) (node (lf 3227925) (lf 7969786155846221561878) (lf 3227925) (lf 3227925))) (node (node (lf 11208532131) (lf 14362001432) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874249) (lf 1053967664244621376) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407143526567) (lf 855758700151996424) (lf 131407143526567) (lf 131407143526567)) (node (lf 3227973) (lf 747687705076613156) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 882806693175001126) (lf 1204357)) (node (lf 1368103) (lf 8412490002516081475612) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 126457259802696) (lf 58829979623499) (lf 58829979623499)) (node (lf 59930564976683) (lf 7969714090555602108424) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 112711552966797) (lf 3539327) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 8633895976193365557292) (lf 7449485359) (lf 7449485359)) (node (lf 12396576851988690042896) (lf 137998105485324) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974965) (lf 7231799293808627335180) (lf 974965) (lf 974965))) (node (node (lf 10182981046451145187332) (lf 125353654517818) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 9076653869361651826838) (lf 900819985864589366) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603545) (lf 1130525562327777302) (lf 48934106603545) (lf 48934106603545)) (node (lf 2105565) (lf 882793492458504212) (lf 2105565) (lf 2105565))) (node (node (lf 120957017759898) (lf 981879282806915096) (lf 120957017759898) (lf 120957017759898)) (node (lf 112713432342723) (lf 1053962166686400570) (lf 112713432342723) (lf 112713432342723)) (node (lf 1004422578034032798) (lf 138000521297968) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3178785) (lf 828750302701420570) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 1071947978162110502) (lf 2483134469)) (node (lf 7046832167) (lf 918820090991296540) (lf 7046832167) (lf 7046832167)) (node (lf 8634058124478226456714) (lf 8412679180088710447180) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 9224444023324234301610) (lf 7674611221371986198536) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1695889) (lf 774704907143184412) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 1026915279751872556) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 1130500272620437512) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 828750301761896460) (lf 1859795) (lf 1859795))) (node (node (lf 117658348609682) (lf 13690830859) (lf 117658348609682) (lf 117658348609682)) (node (lf 4362575917) (lf 7896125297933001785398) (lf 4362575917) (lf 4362575917)) (node (lf 119311374647496) (lf 1130493677161185312) (lf 119311374647496) (lf 119311374647496)) (node (lf 3252619) (lf 96764002959380) (lf 3252619) (lf 3252619))) (node (node (lf 10805829783) (lf 475160) (lf 10805829783) (lf 10805829783)) (node (lf 8412670172896167502018) (lf 1117002666804314176) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007331) (lf 1130534361507938372) (lf 15504007331) (lf 15504007331)) (node (lf 3391789) (lf 972862188887408666) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40133852274697) (lf 3211631) (lf 999903583229689918) (lf 40133852274697)) (node (lf 129204361732267) (lf 1116978477548437532) (lf 129204361732267) (lf 129204361732267)) (node (lf 121509793849541) (lf 8412697198885266473044) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906676941) (lf 8191210127429340741640) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288604689) (lf 94561892663307) (lf 3288604689) (lf 3288604689)) (node (lf 1466531) (lf 9150503889449974857772) (lf 1466531) (lf 1466531)) (node (lf 102762974726248130400632852) (lf 1130493675819008012) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986667575) (lf 7010555458514021908492) (lf 7986667575) (lf 7986667575))) (node (node (lf 50029725442067) (lf 15301959780) (lf 50029725442067) (lf 50029725442067)) (node (lf 12819218590) (lf 126456051843126) (lf 12819218590) (lf 12819218590)) (node (lf 121510733439179) (lf 1130507971080994852) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244301) (lf 7010483406417541988374) (lf 3244301) (lf 3244301))) (node (node (lf 10625612834976808763408) (lf 13422362648) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 126458200129730) (lf 1026938369496236096) (lf 126458200129730) (lf 126458200129730)) (node (lf 129757741859012) (lf 5682227753418909384712) (lf 129757741859012) (lf 129757741859012)) (node (lf 3277119) (lf 999900283084193824) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1269899) (lf 3539321) (lf 972881980096708670) (lf 1269899)) (node (lf 90673421238059478307602444) (lf 8412697168098940895260) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7449747535) (lf 8634103164865969160278) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994831) (lf 693631310173995020) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1812111379) (lf 918834388870463542) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957911) (lf 136350985551916) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104422856248672278) (lf 138000118136852) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140754200477912) (lf 972859988789870612) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 981871590588432522) (lf 85766202163224) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1663171) (lf 13422362682) (lf 1663171) (lf 1663171)) (node (lf 6241755165) (lf 1130500274902138922) (lf 6241755165) (lf 6241755165)) (node (lf 3211543) (lf 7231979443291280621590) (lf 3211543) (lf 3211543))) (node (node (lf 11476983971) (lf 1053962166686400536) (lf 11476983971) (lf 11476983971)) (node (lf 14027399365) (lf 8043699260418551283784) (lf 14027399365) (lf 14027399365)) (node (lf 16040911015) (lf 74773770174472) (lf 16040911015) (lf 16040911015)) (node (lf 3424585) (lf 7010555471708161441828) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 855774096133701668) (lf 286725)) (node (lf 8338730055520019054755) (lf 1035953265466703896) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270217) (lf 116561655005256) (lf 14564270217) (lf 14564270217)) (node (lf 7047274597) (lf 7010438362724686807048) (lf 7047274597) (lf 7047274597))) (node (node (lf 42334217805837) (lf 3416479) (lf 972888577166475338) (lf 42334217805837)) (node (lf 97318390243469) (lf 128653330300956) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712335) (lf 8486529214475047567450) (lf 1712335) (lf 1712335)) (node (lf 17248936145) (lf 792710503452540940) (lf 17248936145) (lf 17248936145))) (node (node (lf 12013723795) (lf 1053942377691824182) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 9150638997438796218412) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577667287) (lf 138004682096660) (lf 16577667287) (lf 16577667287)) (node (lf 2056427) (lf 765696601867108372) (lf 2056427) (lf 2056427))) (node (node (lf 51129505521691) (lf 981870486713761816) (lf 51129505521691) (lf 51129505521691)) (node (lf 1613893) (lf 1035940071326974010) (lf 1613893) (lf 1613893)) (node (lf 14832803997) (lf 1130522265135022122) (lf 14832803997) (lf 14832803997)) (node (lf 3424537) (lf 7674728322658879438870) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597579) (lf 3211609) (lf 101166210678822) (lf 1597579)) (node (lf 127005875298467) (lf 819740898383806492) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385855918090) (lf 9150611991234194735176) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13355938164705535475786) (lf 7010501413119470108680) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 7527046286980775231620) (lf 9328607256) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 11543199788) (lf 7449468967) (lf 7449468967)) (node (lf 114912858317001) (lf 138000521404464) (lf 114912858317001) (lf 114912858317001)) (node (lf 811091) (lf 6272586616372495335436) (lf 811091) (lf 811091))) (node (node (lf 47832446984211) (lf 524299) (lf 47832446984211) (lf 47832446984211)) (node (lf 33539064422427) (lf 12214337590) (lf 33539064422427) (lf 33539064422427)) (node (lf 48933972287513) (lf 1130494776270176282) (lf 48933972287513) (lf 48933972287513)) (node (lf 7986733119) (lf 792723697592205332) (lf 7986733119) (lf 7986733119))) (node (node (lf 2214846491) (lf 1116987273641295896) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182403) (lf 16643981370) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859683) (lf 138004682702958) (lf 1859683) (lf 1859683)) (node (lf 3227943) (lf 720660609754202138) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074084997) (lf 3424613) (lf 936842187961401386) (lf 11074084997)) (node (lf 7046832137) (lf 1053928081825677340) (lf 7046832137) (lf 7046832137)) (node (lf 51132727140427) (lf 125358016593996) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315742765) (lf 8191147077034557440008) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695903) (lf 954848892238331932) (lf 1695903) (lf 1695903)) (node (lf 4362477613) (lf 7822320301741961707564) (lf 4362477613) (lf 4362477613)) (node (lf 14295916691) (lf 1130517864806744072) (lf 14295916691) (lf 14295916691)) (node (lf 958565) (lf 720652913172807692) (lf 958565) (lf 958565))) (node (node (lf 13745439023113) (lf 14228217940) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356244527) (lf 8043735279319965663286) (lf 35738356244527) (lf 35738356244527)) (node (lf 1794139) (lf 1130507970812559392) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 972881979022753812) (lf 3449251) (lf 3449251))) (node (node (lf 14966579355) (lf 116553870213144) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172896167501956) (lf 1053954470104891456) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 59930162520133) (lf 1130534361910591562) (lf 59930162520133) (lf 59930162520133)) (node (lf 3408183) (lf 7010510433512864399392) (lf 3408183) (lf 3408183)))) (node (node (node (lf 109960827576452) (lf 3359091) (lf 107764488405060) (lf 109960827576452)) (node (lf 1053936882281627786) (lf 8043699236229295472668) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 121510062301325) (lf 8486529211176512684116) (lf 121510062301325) (lf 121510062301325)) (node (lf 61030076833871) (lf 882780300735184904) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 11879456909) (lf 11543085063) (lf 11879456909) (lf 11879456909)) (node (lf 12349489316) (lf 9150539918246993887276) (lf 12349489316) (lf 12349489316)) (node (lf 121510330785989) (lf 1130507969470382092) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577781943) (lf 7453367388276404027404) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590831888008332066826) (lf 15704342539) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1441187619047702560) (lf 9150639002936354357302) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 9224371956933029675210) (lf 1130534359360454692) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211535) (lf 828753600967917590) (lf 3211535) (lf 3211535))) (node (node (lf 10805821584) (lf 1026932871938015256) (lf 10805821584) (lf 10805821584)) (node (lf 57729796874309) (lf 1053962166686400576) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 630578721601978376) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 855771897110446112) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155659) (lf 3260753) (lf 7453250308979743342630) (lf 155659)) (node (lf 125905692565667) (lf 774704901707366428) (lf 125905692565667) (lf 125905692565667)) (node (lf 119311039013001) (lf 9150539933640156676168) (lf 119311039013001) (lf 119311039013001)) (node (lf 66527500738633) (lf 5903651732698609958920) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000834017453136398098442) (lf 3539325) (lf 999917871512141912) (lf 81000834017453136398098442)) (node (lf 1062946280693907596) (lf 819749694074175532) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972619) (lf 128658162139236) (lf 14966972619) (lf 14966972619)) (node (lf 17248690353) (lf 909804095509004300) (lf 17248690353) (lf 17248690353))) (node (node (lf 945853788618670227) (lf 116557561364538) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 100617327796375) (lf 963870381587251254) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577716439) (lf 1130494776001740822) (lf 16577716439) (lf 16577716439)) (node (lf 892989) (lf 972862187813158932) (lf 892989) (lf 892989))) (node (node (lf 85837127663781805736280084) (lf 1116978477548142616) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 55530505183301) (lf 1053958868151468090) (lf 55530505183301) (lf 55530505183301)) (node (lf 6376087639) (lf 138001058758704) (lf 6376087639) (lf 6376087639)) (node (lf 3244315) (lf 936831192845123606) (lf 3244315) (lf 3244315)))) (node (node (node (lf 873787397950750852) (lf 3359067) (lf 7969849215037097885734) (lf 873787397950750852)) (node (lf 126456052375714) (lf 8043600157037493141532) (lf 126456052375714) (lf 126456052375714)) (node (lf 120410282221763) (lf 8043735291414593568844) (lf 120410282221763) (lf 120410282221763)) (node (lf 130307900137643) (lf 828753600028393480) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 647185) (lf 196615) (lf 647185) (lf 647185)) (node (lf 12819243183) (lf 1116987273641410604) (lf 12819243183) (lf 12819243183)) (node (lf 114912724066449) (lf 137997836255240) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056439) (lf 7453178237092054122508) (lf 2056439) (lf 2056439))) (node (node (lf 84023517546404981246148614) (lf 954873077803057159) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11584834534455804051498) (lf 1116992771199598646) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 12691900403601495359512) (lf 138001058578458) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 210014640521278) (lf 855775192826560532) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 2080595991) (lf 12214255640) (lf 2080595991) (lf 2080595991)) (node (lf 125908377215173) (lf 1117019159478976570) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181492323) (lf 1130517868430622782) (lf 7181492323) (lf 7181492323)) (node (lf 3457321) (lf 8191120065332397817882) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221798021) (lf 3359079) (lf 7969849220534656024624) (lf 13221798021)) (node (lf 1333122667527831560) (lf 954848888547180572) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 51132458688525) (lf 8486529206778466173004) (lf 51132458688525) (lf 51132458688525)) (node (lf 1941739) (lf 882806691161735176) (lf 1941739) (lf 1941739))) (node (node (lf 1140957193) (lf 1026906486276390940) (lf 1140957193) (lf 1140957193)) (node (lf 11879686289) (lf 8633977040986658373676) (lf 11879686289) (lf 11879686289)) (node (lf 14698569923) (lf 1130534357481406472) (lf 14698569923) (lf 14698569923)) (node (lf 8121147495) (lf 828753600296828940) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945346057) (lf 14630469643) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638576148527) (lf 8043744286519220420662) (lf 34638576148527) (lf 34638576148527)) (node (lf 50033349713947) (lf 1130525562998865952) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178761) (lf 936859778536783892) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140627843104918) (lf 125351036977176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503843529) (lf 14227767360) (lf 15503843529) (lf 15503843529)) (node (lf 107598678076773038304280644) (lf 1130525566756962392) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359035) (lf 7010555469509138186272) (lf 3359035) (lf 3359035)))) (node (node (node (lf 109960827576452) (lf 3252619) (lf 1071975470918910040) (lf 109960827576452)) (node (lf 26941055131661) (lf 116558702215196) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707800064226900869260) (lf 119861129461846) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927727) (lf 936823496263729160) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940553) (lf 1053936880133685292) (lf 14026940553) (lf 14026940553)) (node (lf 1499191) (lf 119858310889516) (lf 1499191) (lf 1499191)) (node (lf 120960574963908) (lf 137998105378828) (lf 120960574963908) (lf 120960574963908)) (node (lf 13872496543863466164312) (lf 8781559983183671934988) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 120407194837147) (lf 16644137080) (lf 120407194837147) (lf 120407194837147)) (node (lf 5033730115) (lf 117653516058682) (lf 5033730115) (lf 5033730115)) (node (lf 9224371956382669815962) (lf 1130507971215212582) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326223) (lf 7010528442413815775254) (lf 3326223) (lf 3326223))) (node (node (lf 2886000675) (lf 1026937269984591896) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 15704342592) (lf 57729259970569) (lf 57729259970569)) (node (lf 13208400238713586335782) (lf 747672307484491784) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3547567) (lf 6494001601647080685604) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3391829) (lf 8191147093527231856678) (lf 548899)) (node (lf 125905692565637) (lf 7895981168451274506268) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829174317131) (lf 8634058121173113978952) (lf 58829174317131) (lf 58829174317131)) (node (lf 1925227) (lf 6493974564656153624584) (lf 1925227) (lf 1925227))) (node (node (lf 95118293049477) (lf 3441023) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719403) (lf 8043600165833586163756) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 136355146301546) (lf 16040845519) (lf 16040845519)) (node (lf 1153052362329948336) (lf 76972793430028) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 10182728842672787832836) (lf 475143) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651925158) (lf 1035927976698921014) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 1130507970141470742) (lf 1777753) (lf 1777753)) (node (lf 2056429) (lf 792721498568917012) (lf 2056429) (lf 2056429))) (node (node (lf 121506572230797) (lf 918828887084204056) (lf 121506572230797) (lf 121506572230797)) (node (lf 97926090784102505085681668) (lf 1117010363385823290) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122610245099727) (lf 1130517867491098672) (lf 122610245099727) (lf 122610245099727)) (node (lf 3391773) (lf 6051252716781923729434) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3211615) (lf 936839988938145830) (lf 2483101701)) (node (lf 2617548809) (lf 9150404801462079504412) (lf 2617548809) (lf 2617548809)) (node (lf 129207314768067) (lf 9150539935839179931724) (lf 129207314768067) (lf 129207314768067)) (node (lf 129207851638955) (lf 8191102041038283653128) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187979) (lf 126453166161944) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 963864884029161516) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1130493675550572552) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 6051252709085342334988) (lf 2056419) (lf 2056419))) (node (node (lf 118209782145171) (lf 13422911560) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575931) (lf 109963377180726) (lf 4362575931) (lf 4362575931)) (node (lf 136903762043081) (lf 1130525562596212762) (lf 136903762043081) (lf 136903762043081)) (node (lf 3195139) (lf 792726996127137812) (lf 3195139) (lf 3195139))) (node (node (lf 6375596055) (lf 4295442456) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289221) (lf 13422362688) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789603) (lf 1130534361105285182) (lf 15369789603) (lf 15369789603)) (node (lf 3244331) (lf 7674701303260138422298) (lf 3244331) (lf 3244331)))) (node (node (node (lf 319495) (lf 3539303) (lf 8781623053369664536624) (lf 319495)) (node (lf 90068884478223274941366282) (lf 1026906483658850332) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082885) (lf 117661971955796) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941733) (lf 7231979435594699227144) (lf 1941733) (lf 1941733))) (node (node (lf 2214731785) (lf 1116978478823964700) (lf 2214731785) (lf 2214731785)) (node (lf 3959840803) (lf 8412634126500250615852) (lf 3959840803) (lf 3959840803)) (node (lf 51132995625029) (lf 1130488178260787212) (lf 51132995625029) (lf 51132995625029)) (node (lf 974935) (lf 7010528436916257636364) (lf 974935) (lf 974935))) (node (node (lf 48930482233353) (lf 1117012563684425818) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015575691422) (lf 8412697182392592056374) (lf 105015575691422) (lf 105015575691422)) (node (lf 12765570287405265141786) (lf 1130496975964553252) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326217) (lf 5903651740395191353366) (lf 3326217) (lf 3326217))) (node (node (lf 87045020344130017658339344) (lf 918844280247222296) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15503909071) (lf 1117009263874179136) (lf 15503909071) (lf 15503909071)) (node (lf 107598678076773038304034852) (lf 1130534363252768862) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3506491) (lf 909828290536620064) (lf 3506491) (lf 3506491)))) (node (node (node (lf 352267) (lf 3449251) (lf 882809987549134910) (lf 352267)) (node (lf 90673421238059478307651620) (lf 8043744272225569259548) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1695823) (lf 126458199326806) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 999873891047030792) (lf 16040943791) (lf 16040943791))) (node (node (lf 7674638256168252833928) (lf 100064886734902) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512784544503578646) (lf 125355869110316) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12618104422856315822162) (lf 137999446966292) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 141303956299961) (lf 792716001010696212) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 8043492070650799079562) (lf 774704900767711256) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624713411) (lf 126450682822714) (lf 13624713411) (lf 13624713411)) (node (lf 6241869853) (lf 1130525563401519142) (lf 6241869853) (lf 6241869853)) (node (lf 3277077) (lf 792716004769005590) (lf 3277077) (lf 3277077))) (node (node (lf 11476967587) (lf 14630469656) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745161) (lf 1117018059967332416) (lf 57730333745161) (lf 57730333745161)) (node (lf 15504007335) (lf 909801896485748744) (lf 15504007335) (lf 15504007335)) (node (lf 3260741) (lf 8781397866791225835556) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3539285) (lf 909828290939273254) (lf 1335429)) (node (lf 3691307043) (lf 8486276978811053899804) (lf 3691307043) (lf 3691307043)) (node (lf 58829979639883) (lf 128656283091016) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076801099) (lf 720650714149552136) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 6346382602072256233604) (lf 85771235328007) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 94562295431212) (lf 3154468903) (lf 3154468903)) (node (lf 12396576851988690042896) (lf 137998776573974) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958515) (lf 7453160222693544607756) (lf 958515) (lf 958515))) (node (node (lf 1237015) (lf 128649974464519) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 918834384642506806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882121) (lf 137998776467478) (lf 66526426882121) (lf 66526426882121)) (node (lf 1941725) (lf 909815090625380372) (lf 1941725) (lf 1941725))) (node (node (lf 990879889489084556) (lf 11543085080) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111478853827) (lf 1117012562409111610) (lf 117111478853827) (lf 117111478853827)) (node (lf 122610177982622) (lf 1130534360165761072) (lf 122610177982622) (lf 122610177982622)) (node (lf 3211553) (lf 7010483408616565243930) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630618117) (lf 3342687) (lf 7010555475006696325162) (lf 4630618117)) (node (lf 7046750217) (lf 954848888547131420) (lf 7046750217) (lf 7046750217)) (node (lf 8634058123378647646346) (lf 119860458373196) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9224435015574619766954) (lf 8781415865796572561416) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1302667) (lf 819740903416971292) (lf 1302667) (lf 1302667)) (node (lf 8781505959783715651750) (lf 1035922479140831276) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839151123) (lf 138001058430984) (lf 5839151123) (lf 5839151123)) (node (lf 1859763) (lf 7010483400919983849484) (lf 1859763) (lf 1859763))) (node (node (lf 117659959222418) (lf 13691347020) (lf 117659959222418) (lf 117659959222418)) (node (lf 4362575901) (lf 8043699250522946633782) (lf 4362575901) (lf 4362575901)) (node (lf 136354006221012) (lf 1130494776672829472) (lf 136354006221012) (lf 136354006221012)) (node (lf 3260675) (lf 104465953177620) (lf 3260675) (lf 3260675))) (node (node (lf 12819112095) (lf 125351036928024) (lf 12819112095) (lf 12819112095)) (node (lf 7822338331541218279556) (lf 981896874993221696) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772442819) (lf 1130517869235929162) (lf 15772442819) (lf 15772442819)) (node (lf 3457325) (lf 6125057710773940551712) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4899151881) (lf 3285391) (lf 104465953521726) (lf 4899151881)) (node (lf 129204227498147) (lf 7527172387765978988572) (lf 129204227498147) (lf 129204227498147)) (node (lf 112713566560397) (lf 125358553464916) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 855758702970912776) (lf 15906676909) (lf 15906676909))) (node (node (lf 5436088337) (lf 94567328596012) (lf 5436088337) (lf 5436088337)) (node (lf 1466515) (lf 7896161321232462676012) (lf 1466515) (lf 1466515)) (node (lf 102762974726246480931749908) (lf 1130494775330652172) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712130791) (lf 7453277316283856453644) (lf 16712130791) (lf 16712130791))) (node (node (lf 50031738724379) (lf 15435874311) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015575691422) (lf 128655075131446) (lf 105015575691422) (lf 105015575691422)) (node (lf 121510733373595) (lf 1130514568150859812) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260685) (lf 7969714098252183502870) (lf 3260685) (lf 3260685))) (node (node (lf 88521290514576) (lf 954875276826345496) (lf 88521290514576) (lf 88521290514576)) (node (lf 126458200178888) (lf 1117010363385823296) (lf 126458200178888) (lf 126458200178888)) (node (lf 129757741858980) (lf 5903588682303826657288) (lf 129757741858980) (lf 129757741858980)) (node (lf 3309887) (lf 101165808025632) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1400971) (lf 3187075) (lf 7969930296323065118788) (lf 1400971)) (node (lf 97318390292645) (lf 8486484144393913319452) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 125358956118106) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994799) (lf 720652908340871180) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1812127763) (lf 981884780365135883) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091751) (lf 8486529189186280128556) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384979) (lf 138000520839188) (lf 14564384979) (lf 14564384979)) (node (lf 140754200477880) (lf 82470351585300) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1286173) (lf 900805692213133336) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 1053952271081603130) (lf 1728707) (lf 1728707)) (node (lf 14832853205) (lf 138001058709546) (lf 14832853205) (lf 14832853205)) (node (lf 3227927) (lf 7674701301061115166742) (lf 3227927) (lf 3227927))) (node (node (lf 12013854883) (lf 15301640216) (lf 12013854883) (lf 12013854883)) (node (lf 14564270277) (lf 112163608428616) (lf 14564270277) (lf 14564270277)) (node (lf 16577781927) (lf 5903633718300100444168) (lf 16577781927) (lf 16577781927)) (node (lf 3162443) (lf 792723701350400036) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p42364 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec6d3828d0e6a1c24383801f005200b48ce8d5b0172031c0d281cd037e028c04f8441088605fc3a081c923711d06014919d03d6007c38b82b91b4e0a3403b82a3239201543a08d8f1a5a366c6ca80ff0906153431184272362059a8e1c85f0f21363e120826d0e7201946624739854601dc38487070902188c57a82570f6a1ce43b380b501ba348c2a68d4e8e8335646928d3d1ac6357c07f80dd0e81356e15c836105fe470c0328d5b1b1e090465f51c98e2e0ae46d3828d238e0d8417f83111a29471e014919d005a1c2438380c7039a07242208d131a1a342468c8d1d04da188c2a68af4a37346e468851c585fe0b9a8e1c0b906b946e66a08d7d1a5636246c180dd053a01d407f8741890615343a04da78e0e07f413447358e6a45546d3519787fa0f028c3c1ed00ee119422d8dbd1b8e010c1b78018a2ab0bfc1ac4735a2aa359c39a915f1af608dc8c3517185de0d628aac73522e20a1c6cf804b22be45548cb8d7aa2ab0ae40fa91550455468e0d7812aa2f306548d647358e6a02fc8e1473599e245c48df91b51aa6034415780730e6a36348dc91c3039a07240e28dd71a4234ec0c19179028a341a8bcc0ff00aa45b48bc91a3016a0a7c6bd822b05de04ac8d0d1a10ef5470e8b891b3237d46e68b891bf055e0d746789171237e46d46a98029233a34ec0c187351b1a1c5c14881f51af60a7c02b802d01a245e403987090e0e031c0e681c90882375c6908dc722da03fc2a691b8a38322043c6473599e245c48df91b51aa603448bc82af00e609ac384870704fe09a46b38029005a00f48ce8d3b030602243ac87350f160d7406381cd039211046eb8d211b8e03fc2a68166a37f1c5c383828f052601fc15a91baa2bf02e48af51bd852646ee0fb8268a373059c05a91b78f1a200e44087668e83059c3c687910e721d043b38803016a003421151b5837e46ce157835ca2e345c46d351b18f22217c40151afa2e61e728d6c709235701f40bc51a981720b428d3c1bf06b9469605a91a38eca468639a879d03b1467e11d8d7aa33b07148ac519b8f02217c3d451998ef621fc3a75171a33245c48c78d8d0e320d7405c80bf038a06fc1688d9f04da09bc6b38cf10096067404f519986b20bfc6bd9171231e363405d82af1b3e09b41378d6719e2012c8cbc0650476333a8cac79f232722043b95171a2e20d7405d82b9055e35ec6cf823b046a333c6b39191808e01928b8c7090e0e07340e281bf1bae45c48b5518f8e0e45fe03f917ea31b116c21e50f1810243c28c5c7450f5546262a6916aa30f333c8c2c04500c921664438858a3070c0409d51818f5602d43a2876ca2eb1c248ba517f856a09928bec30106b145ee206806aa2f3069438481a7035234ec690917780fa45d6082817ca2e721fc3b251719a76354c8b787190e1215340ce8a18a2df0604683516d8e121c1c23f916ba20a371a8b4d1631acd459e05c80bb06c1459615c916383ea08aa8b0c1f50459457e05d835ca2bb1b34396909f0ddd456e02490c6a2b31c248abc07d02f9428e36690a2a2ab0bfc6d3435b819216821acc35b018a0d628a9c0c706b945461d487cd8b0a13a23a5c74b0f99453e0ff82010d85453629c86fca297137440e86f30e931d2443d51498fc60d9a0c7c15f031d1d36438874d1122451e366872ea23b44743e7474790ea1d1c3f38364a28b0b6c174512b839a44ac1ae47018dc61ccc1908700a2871fac1b351418e661bf289fd0f5005d44f63a687e2a2771f8c3a68891226944e60fb804b043544de260853509d544d636c872ea2671304898c58709d544be1b382f7225b1f8c3e2c8930f8944ae06485a2a2531b1437951278b021c82892c12505ed448e2c486590e411e663cc881990ee2062890c83310821f5a88fc815105f224c417511d912621c288dc0f105a120864498820a23300a401585c2a22f049427c5115856a0982889c65322231604219846aa21f177438f84e8a21b1b641a682f4a217007401583bea2131444285810ea20f03b403250d386fa434a882c081091a0df42204c33986e18446195103817202f42d051018a22167287fc0bd018e078287ec3db0dca0f6287dc85f0f0143e6061802ea1ef1c4c4238877111143d60fc81fb0d8543ce24683d8a1e3123c22050ef8dc2166a876c6fd0dbe1b841f050eb81e6103c03350e98d221a6c15890e7892e032a872c6b10d7a1452871c1c10b391c0e36f8702a1c311e425050df81d606f40f050dd81d6019241ac0eb081a019a0f4c87f1069078e0f480b903c5436e3308720a1b303140f250d781da01a286ac87f1011434e040848d08714346662854d19952e563838b94a19f07040f050c581020ddc86250cd890e0ff42cfc37507b5166e2cf80c70b35432e0e084890b414326243840507b5431e077840b00cd431622b84850871430e243840507b143063898365110a221c3f250bf8432084401750bd8cc21ae485dc5890e4142e62ba841d0c8a42de2a88713105e42d64498882a1670adc13250b183fa0982857c6c50de21744856c873108b221c42250ab8e261efc432888aa1531b0435981c3038a0c62853c575083a1552852c6c105d1428e37890a18e5a427e438909d9126224284dc6c50da61bca84cc4c5098e00ba84bc2d5068a425619b832ea12712f42a8424984460922377c6c50ddd) (q (ReplayFast.packedGroup 6 0x2f5429484bb0ae61bcc3a484daa5570cf4163836aa54f1c1c95352a980fa1c64384801d009605ec0be81bb03454a9e4e0928b13a60ce41b3525f8e0e2ab492f8ac1066e0d9a952c4870d214a8e19b834906c94a8638b870705260a4494fc2ab04d14a1e3839286a53b225494dc8870fa14a6602980d70352075c0959297a3aa1e82949c85f0f7149c60a88d0a99eb3284938917519ea45d4685814719ed33d60a8814b19e532866508cf4a4ef1abc38386b924ed4a3e40987e10ec54a2e383928a8ec31eec41e8760a51334948fac0e7050e0b42697c07b01ce0a1c8fa4ca19a5e4a3c6928707194232cc9448047243e019486e9223017602e452d8a4706ba0d246984ca199421f3c3838321252627044e98a0b06920cdc69882ff1a4e08ec11f836524f24a5693587e6a527051c0a88d091a4606f41828d27047634b4948c0f103cd4a3e35d928d84120baa945c9c10692274a944c7190342479c90f528783fa0acc13447438f76006441e8742a50b1ca46905283855a08aa940c6f124ff1c4c439888711091ebe43287aea4fb011c1755275803a011492cc1a302f51f3e93a92590f9d452e36284bb0a5215cc8a547498e92207293dc2ad22c549d63838ba4a4db1c6406280b9037649d416847cf8e0e1f3c35d82eb06b2499c680926d138149e636686f08f9f1f3c939835924ce1c1c680926d13a549de27a858d0a2a31e293ac28703451cf639e8d6aa4e71aec175526f912a20c64438830a4db49bc0a3804719811f3e936835924e20cdc16a83310f9e224c3f1926706ce051468052718e0e280a937c145028e351c86e8cc0a4db1c1c5af5149a49a1f3c4499148a4d721dc43a52698eda02d2933cd3122ea345a932d1b5237d226e41288411135498e4438816a4c309a46c052578e0e496492b525d8e0e497292fc707155a0d24560525da4b22de292dc7291a6d49661a8870706922cb289ec365227a1f3a92bc34d163149566d684811b6d494e03e870704ce099401480c522b149460dd9178a49f180c8575175838645d2926c2d506a20cc2925c029003a478e10d82ea8ee71dcc44087509b4b34ac3118d3293230b048f18739132235b411e8da4a1a3434465951e3857a478c1ae52498e2a1c5c865869aa3c70af44c88707018e072434085fd23c5491624580caa487125c2d049918582264439e92432489491e23f9218a48b0af492291a7248e0bfc2fe8230a48f1c640ce8d0f1a7e349c67d8145030225da922c1c906020d82921c2c10e7a490615e923f838a0d7291ec2411aa9488e911923d19a6060466b523d8316060c67a522399ee348c0c48cda99f3037466d4991a47a48dc15e91a7058248fc00e8047244646748c18991046a33e40a28d0c932308d44c8523f8e2a1c5c03280ef0d3526464c88709133a011c8f38d2502be25da91ed23d247e460e0e49182a47f48f48ce9237057a469c11d8cb5196232cc91f8145195d48fe38c8709133a26440af819d12ed48f635d86b9247a07240e2810ea47b48dc91dc2bd06b948069008d09034e342a91cc0570ed61ea405a866d044948de16091fea46b095c912c0b510061ed23d9c87f0f6533769128cdd19c148ce3848707220a360a918c033011548be43787a6a45b344467e8cbb2457051c095522981b2034c6565227846a08ec65b522584ea09bc6ab5223808e485e11a8d3ca4271e84905c86f0ea5477e3848707220a331239ed17d0e72477c90587170e2a1c24687873d035206dc90b8d3ea3bf1c1c038807500ee349c6b481c523bd482e06692128e7b1ce468780550e6a486c14e80b50ed21cf43bf920b1a7e48860df91a70176079a905d20b028a33ea905d20b00aa45c4095521f81c6019290ec14b03ad486e3848707090248668828d70a42f47346bb521580aa02d48e98132a42703640698cb9230a337a905c0f901fe482a908c0e10169483e44987cea41b03cc0f3520ba33a349a904c0c706c1481e38487072209481606e80d91969480e0df81e6a40306a40d78d22a3ff1c5c38a869298e713d46394cdd84da33728fec8810eb542d63568713216a219a8fdc72f11231c4c85a8890a3f347846e451f781d247d6025809ea3e722043da51f1880a019a8f0c49323c147be0d38183016a022c8f6c76510fe1d628f5c07b008a027a8f4c06723cf1c6402281a0a31b12148c651e58ed202d28c6c07b0e121c1c8c651e38d761abc18d8358a3c31c2488051dfa2b20ad48eec02904d1476e8bc8d42a3b31c243838481220a36528bac07d22e91d068828d328e731cd43a087392389471e070847d0f85363e0408d5b890a032a39cd1bf231e0ae438c87090e0e0bfc8d3916706c208ac05f80c7034a07340e2801f005a07ac0fa819f0882356c39c8d431a5a33946ac8d7d1b3636540c1854d04e6286239cc055238e363c39c826d04de33726c7c0551b1e357a8e3c719033e1c246708d571a5635046c18d8904ea060c2a68a189ab7072405f918f238e34423a0c2b90e8207d46ad91c4a3af474c05a51d1a3a202d28eac86f0efd474e3bf886f0ed147463b590fb0255473e65f82471b491f0e05a876d05961d163a287c2a39b432c34b51cb8c4634628e4c07500ee34aa8e2c6bb05d146e643f877a8e831d0415c86bb238a08aa8d8c055234945ce05a91730e9d369e15c8d5b85fe08aa3a0c7170572) (ReplayFast.packedGroup 6 0x1dfc42f886f0ed61e3c0b28167243201d40d286bb0d5e15346bb81cd063e35bc92b8347083e02d220dc0c7018a02fc3848707038a071c0dd841b250a4b8c67b92511ade35dc69f92f525ee35a4929826904d600a4016817b088205fc6b8807924e60d8c6b592d92562217c66f875f011149ce0a5929924e633ea67bc0c7018a1c1c93292fd1a7a4bc467b4d3d80ee01e49194cf7a4ca06ec0e281a500a634f46c08d4101ae4b2467b80b4a593499406380c50e0e0aa49648d8c99ef4a140dd92651a82052c06b92e3034a02fc02987090ed221bc3bf812b01f205ec0bf8cf69a7b4a140dd91751a7a4bac9719285038a069406280bf00a61c24972817b005203e4095878110be1dac05a82a1054608b42fe8db6a5d706ec02c80d7240a033c9758d42a5cb06ec02c92ff25ca071497f930102fe06940298cf701694c0615082971b214bfe0bf81c5034a031c06280530e0e4bfc9758cf7016a0a8415192c91b6d33de97192850376069402987650ed221fc437879d0efe04ac07d81d919ed4bae0ad86f30376035c06d8d4d19b646349758d4aa5ff06ec38c808303454bf693292e3250a06ec0e381c5034a014c6d98d4f1b12035c0a5807705424bf405a876910de1dfc09580fb1a094bf60e387090e0e4b9e97392fba20a370a973c0c7018a1c1c24092c91bad4b8e97181c705de106c6bb92e71ac609146ea52f98c46370a971d285083606ec0e281a5018e031405f80530e121c1c97192511ade34fc0a5924725ea4bdc6b4925304d209ac014802d03ee05ec2208d5502fe35c403c92f911021d6c0448cdf256209046b552f98ece1e7c05a834b03ad4bde20d92f5248e4a140dd8d3f029607146b7925102b61bcc0d2805300ee0a8405a876510fe1d3c9038d710c4635ec6bc8061048e0fd46b5868b1ae54bd601a8cfaa5e7014c01c83ef00c1491e3848707248d4b8e06380c50e0e4b8c978c483259245b2977c2a91b194bae311868b1aa54b8e97192eaa5db44146d652eba4ca0bbc94281bb038a069406380c5017e014c3848707045600a4016817b088205fc6a58dad1b06035c0a58077054202d43b2887f0f3a0d340eb52e3a4ca0bbc0ad86f325c6188c97392e99aae09146c552e7818a458a971c2ef25c545a617780c522d14b8e062822b046207d42fe8d67048a3762942d175038e34740e28d170836343c94292d3818e0314965c707259317f4340441b8376071c0e29175034a031c06280530e0e106c9698d0b1a2e347406b82a525924b8c96580b50ed221bc3d382371a1a369c68881ef044a179c3409284a5c745d4969823b1a254b4e0dd805925a64b8c972c0d7240a350a971d2d30836056c37981bb038e069406380c500a608ec11b8d43256a4b0442f92d89a7b34f40a58cf6a5c3120c8b652d3818a06ec11b823f25a6106c0ad86f3038e0694063805325ae4b0442f81bb25b2354296fc70925bb0d2458852dba20a352a96cc7a30f02069405f80530e12052c09580f902f605fc0ec52d79aca4b566d38d8aa5a7035c6a8441b838a106c17892d1847e36d28d7c0b5235e077220dc1c522ea106c967c23b258549b61a88908883745d49368cd50066071c68e92c9038a345c15281bb1a16035c0d28053018a4b2c05a876711021cdc3b2887f0eb2056c37980b9017e1c2410f841b02f605fc04492cd84d60b4220dd1750376342c06380bf0e121c1c01580f9088200646798d190836062c045526da2ea08dc686926d1a5d4b2e03b80731a224ac466a52c98e121c1c23f91051a314b1e23f80b4a58b11fc9038daca58736441788d12a4db45d49368d0ca5830a7c0f780770e0e1dac3d480b5044a179c333868122da375a95fc0ff035e01dc19582f102ca2ec495ed1d50f1d4aee92b8b789007006405a88030e6d4ae63b68255256f20f43dd52b58e0e35646be91bb80fe46ea959c2b10d01369e0fb8da68fbf06c403a87de8feb21bc3fa52b180f61c1c14082648fbf0d540b287df107a1e4a957d1ed01694ab644092a98ece02d28dbc32b016a46dc0b252a788f64a9605a90d5894643543b2528b85621a4293cc03500a6035c0c080610ee6045a928c0d7019e34fc9288cdea4e703f407d8d2722ea343a938cd7d06563642932c07f250d497e07382d09b4f1c1c03f827f04cd34f60a3927099eb07d46d34c6d80a6033c6364c8b81ae033c6a18d3d1a5e336a636c08900c22fee905875c976303fc0954b0786560952504c0f11411282e0e291b2941306ec8ac802922ea01f435d86af236a282418f487580ee0952379c7cf19421bcc939887519ea45d403e86bb0d5e1c5c0dd917924ca0c7c943828f01e2282615680cb0fa208b240bc6c524f11f4633c87150e2e4a920bcc07d0e321c2415682d10172039c0d181788de749cc65091750f9e1c2435d86b70e2e1c1c954887504361bcc67a81d105d20c845058bfb1762322c583805f255a0cf4955834918561f9444387d1102e0cc434f86ab0bba0e1c1d78c6d0ae6136a43ad1750d761abc01481f5233a0c7a379ccf519421b3436291750f9e1aec35b871703a20ba42ee8a090fce21dc43a92790de6091c11f91b505fe35aa504d2a724bd1bce35d86af063e1b34362870724f21bcc123860b255a4a2c5048d910452446a956c155029e33ca953c3870d8a1c2438392a700be4aac5f38bbb075e))) (q (ReplayFast.packedGroup 6 0x42d2989c2a10656005400b816b0842096a987c7291b354b6e24092daa5f71c2438392faa5b71c2438392db09064c3a988c7291b114c3e0e092faa61b36cc0e58d16a6171d9405a52f7a31a36b2969c36306562a7a8c4c7150e2e0d1c349516da6020a6c6c04347a5a6061e8c492d7068e06f48c48d3f01ae106c693807522da069402992f71aee491c05a876510fe20240c3868b1af235cc984c3f509454c1688284791b8546268c492f725c54a1606c80db1a861a2c6a65189a312106c11d8237047e34e46ce87070e1235948828da71b8a362c2a6925186562e628c4c34703924b428b6c347039245b415292d0a2db0d1c0e48d6f05420a6c6b48d6b1b4e4a120c3c3470392061c691cd23054e0aa46b74d239af60a946db41879a460d1c0de81c925ee031405f8707030e35ec6a98db71bae45b46c6826903ee08dc6b3516d883634ec03a81a500a645b405a876711021e343848707065645bc8c48168830f348c1a381c925ee106c3848707030e35dc6d98d3724a236241959305260f120497d5305a4a236240f7841b1a6e01d40d280530e121c1c05a876711021ed412d92b58c464bea928c0c5017e1c1c134866783ee08dc6b14187868e072492881870cce031411d82372569061e928841b030e4c0e693823b1a59494620d87090e0e49443798d27260644146d253038836369c11b8d24a4a30d1c0de81c924a21ca46a352518906348c0d2805300ea02d40c3876510fe1d641a381c90e5201d406280bf0e0e360413292b104d6494467352618e5236020c3c4831a4606940298075016a1d9c44088010f6a1e341a381bd03921c24383910500ea120c0d287090e0e35443948d6f24c232a46d6854d0c462e7412b842708520c9c1968723030d354638487071aa2351a97fc6231739348e1a381bd03924bdc20d80c50e121c1c06b80d9019e036c6918d471a9e354c6a18cdb1a9a4ac48c68d411aa3352c19586230a9a2e721a3c3471aa1061e326801506e20dcc85a818702cd4bde1a381cb1aa3343c11f8d1e8ef7031405f870703d607bc1348d10868f1aec357811f0ef635441a38343063e4bda96dc7090e0e120496d52fd84d6099297bc2f1164d4bc63118d80a5bf07040e68d469aa34b7c1a3c77b068e031411f8db5234e3542975c88710d21ab296fc77b023e1aec3578343063e4b7a971c23f1ba94b7e1788cfb86922c4a3bdc347023e106c06287090d761abc3838d271a7e469c0e0831f1ade35dc67d877b25b12c3e1a68b0ea5b30d3496f4cfb868e34fc0e08d77018a047c8d38d6f0d761abc18f841b1a4e031c05f87090e0e33ec6b48269005a11046b8854d24331c24592835116e133ee1a38d3f038235dc06291a71ade106c69387090e0e0cac5b8877b8a9a4862333c7291add0d1e67d9171068e33ec333841b1a4e052c06b81a500a62ec43bd887f0f3a077296bcd6b259f091c6bc52c1a40e365295fc23b253308fc6ce4667a2e2199a92bc75310de1e840ee4cfb99f6495c3334cfba4ae106c1a3814b1a4e03fc67d929886ab0cac1aa525783a2047c20d81cf068e495c6938d6f257e33ee0c08cfaa57f4afc66f841b1a4e052c0d280c5017e014c3839289065635a413492b103ee48f46b552bf8836349c03a83470296035c0d280c5017e014c383818303ae4a243d1832b10be35a43af826504d600cc044528981fe01d49608164a4af074408f841b039e052c06b81a500a61c241788d3101fe495c0bf92bf03ad495e178811f25110d1e08f834705de0d6492b82f125b24a269189289006600dc6738d5d1a5e4b3a944c41b1a6203fc0e8811f039e052c06b81a500a61c24030874f10fe1dec9445261818a02fc38381eb03de4982918c1d1023e106c0e7870907c64b5c6d792311b520fb46d885030b354b5e1f992d70a0636c2918c41b1a6203fc03a81d1023e073c0a580d7034a031c05c805325c604b43bd887f0eb24b9425a844308ca48c467352e583023402971c70924e54b6620d82ef06b20bc469880ff03a2047c0e7814b01ae0694029870902fe076495fd2bf0f414b5e1f180c707d236a4964c37507b14b06384878f257f21bc3bf9289825a49ce279859aa4af0d1c1778359069a35ba1a3c14b01ae047c20d81a500a60d1c3338d2700ea2ec43bd878110fe217c3ac876b24ae02d493992859aaa09146bc52738836349c03a80d7017203141628d6b1a5e0b4466f826b24a300cc92852578e121aec3578707248e35dc0e6831f1ade4b7c92b841f2431199e20d866719ef08fc69c4667834a08ec0a580d700a601d45d8878110be1dac3d48667046e33da333c667046e08fc96b5251830602226abcd8d1b4e359a333c053029606945d8878110be1ee43d4876b00ea035c06380b9018a1c1c0f7829f016a08942f382d10d0209ac12b82552582199c19581cd1b6d33de0d280c7018a1c1c95a81ef053e02d411291d90bce1a046cf434783a2106c38c819f068e494403a871903a2106c0cf8053029606949288bb1046e08ec3bf886f0f1e03fc0bf80c519ee059c0b2854d1aae4ad46cd8251039a49c26abc0c5256247d46b18d57039a4afc6ae52518836031411d823724a133de0e88cf6a4a34a246964cf78e32106c0cf80c5047608dc9038d5f23ea36521a3c41b02fe052c06b811f034a014c38487071a4e01d407f8bb10f02) (q (ReplayFast.packedGroup 6 0xcac97f4c178e861c245cc8b7f018a031c0c392cb0e86481c1a381c1037e06f438486af0e0e1ae41958d171b6e36b43118c170a2a31cc6d84c17868e06fc06280c7030e058c06d92cb16fe0cac6db80cf240e36b43118ce71b5e1d0c05c87090e0e100c60b84b508ca36a41f78db496ff0314063818725960d1c0e081bf24ca4c6a3a1c0c7240e0d1c0e081bf030e031499d92cb19e64b7c1a381c1018a031c0c38163019e036c9658cf324ca4ce40df933b065606f43a187070a9a188c5bf8dcf029e27025bfc16301b607046e480cf19da031c05c870708062dfc25a84651b760fbc6ea4c8ba5be371a5d8cdb31b5e339c2a692f68e87341466a918d1a350d1e0b180d7030e0d1c8aa8d44868f058c06b80cf19b6036c6a6918d1a96061c9328d41068e354c31187090e0e351c3a1832b06de2e746a4841908ca2e223a1c16301ae033c66d80db1a9a46346a5818724ca35041a38d530c460364056841b23921c646a38d510656353c0e58d0b01fe1d0c0ce8c8a8e87014c01b81ed0e86096a1a3c16301ae4a120b1c187018e0314384870702c64414965932882c7106c0c392652392069406380c500a6058c1a381bd037e07048e592e7016a1d9c440878d0f6a20049658bb102ce35fc99b4bb18e0e1c24882931b0e76368407f816b06760cac1968ca91b6636b43119323084e005c1b883730afa1c8c99582568e7734846db80ff065605aa1a3c1630836061c93291c9034a031c06280530e121c1c68a81cd0396472c1a3873b220a2ec46bf878d11021d9c05a930d24aa0cac5ce92e90cd2354a6bfc16702d203fc1958d16976303140638187039a472c20d92652392069402992b5251202d239dc3471a2a072c0e681630836061c93291c9034a014c384870702fe35fc8b79105261a495407f832b173a05ac334878f1aa645ac4378183029611e420b873b0efe33c45d88dcd1706461c8b4516f82fe35fc1a380c5018e061c68a81cd2396072c0b1841b24ca47240d280530e121c1c05a87650ece21fc440874f0f1a1ed4400916f220a368407f816b0656351c6d6923102964c8c00480609b43345c68c9313264535fe1a380c5018e061c68a81cd2396499495a91889a2b061c9328d15068e031406391cb0e6a0a8c8aa8d7e9a2b0d1c0c392e702c6106c93291c9034a014c05a92e522aa072439a841b030e49948e481a500a602d43b388811002058c3848707263e441468a801501fe4c8c68c4d15a63e35143838709220a106c0c392652392069402980b50ed221bc3bf8767110220043b2887f0e9e058c68a932f029613cc99693231b414cb6063805306da00241ec83e300c14c7e0c392651afd4b963b3888110021e348e481a50e121c1c972816902ce005498d832b1b6e44149918daca5cb4c6c8b7931f25ca351a98fc7090e0e0cac5ce910525f31ca497c516fa2de354a98dd3311b011dbe3b780b482c7106c0c392652392069406380c500a61c243838163037a06fc0e0933b23964ce4973832b016a1d9c440878d0f6a20041a3910519e6341498d80ff02c94c6e96d92df8e52370a96dc5770656188c2a6854f2626096412d842519561c941a0932c9a0b34742a68d1899e7375c2a6916a82c7061c0d280c7018a1c243838d05039a072c67991cb02c64b7c88292cb24aa0cac98692e925b54c3669084811a314ba6029931aa5bf499496592b4a397472c15082a3259636da8e5d2651b024b2c977416399e634140e5841b030e49948e481a5018e031402987090e0e02d43b388810f1a1ed488292cb2512058c0b2801301fe096c8e58d2082c7341467992890ed221bc3bf81cd0b1a0694384816306564c346a352898ed221bc3bf876510fe1e740e6818724ca36049448d4099e733cc1a392df25b74b6c6a952df830245bc24092071a054ad691984811b1933ce68281cd030e49941a38cf324e74bbc99a4cf39a0a07341a3815f02fe106c0c392652392069405c80bf00a61c2438380b50ece1da4440886f0f1a1ed4400877f231244146798d5325be352c9898623084a0964221808704d6029466d4cf382ba072c0d28709030249cc67951898836061c93291c9034a014c05a876910de1dfc3b2887f0f3a46246c08d8d263e34bc9744d058836061c93291c9034a014c99c92e7256a073c1a38735054602d43b4886f0efe341468e93331a9d3416682818724ca4ce420d92b5039e0d1c39a82a325ce47240d287090e0e15348828d4b1a32052c8d84d059a0a1c24383854d220a352c0c08d02a56b061c97392652672106c8e481a500a61c2438381c926760cac15080b5267e1d9c440878d0f6a0d1c0b2801304b64cf495a8dd6a5cf031c06287090e0e4b2c97092e6a67f07241a3933f1a0b353c0c08d04a67f4cec99ec54d0e5245ae384870722d54cee38487071b6644142a68daca67348cc2a68d88a66f03fc68853359b020a8c6db530da61a49ce939932ea667052c8b88bb0a6634c446c6532f80a6052c096532d83e607c4995c64d21694ca60c3926508364c9e37993259b4a34ea991c62308514c86194832521694a2620d818724ca34ac0d2805325114c7e0c392651a82106c69581a500a633840c187291b124a260e58d1102962ec4944834503ad4bbe15092eea63b0bbc115531b82964a2298cc2a12549368e8aa8da2a62f482c40653158682) (ReplayFast.packedGroup 6 0x10f26bcc4930e7733bc39d8d65a5a235ba677c7090e0e11ec982473b9b7a33bc691933f0e0e1c2488280750362014c05a8767110220040ae90d507e635e46b29341036201d40ae876711021e34195816b01f2058c39d8dd32633142409e4d7987c601d40d88053016a1da443787a70ece22043c6815d06da005400b83db266605aa6b2c767110220040ae8075267a355a677c1b100ea058c02987090e0e0ac488293451aca35e40d8815d00ea058c0298709054a02d43b3888110024a941fa8dc51b16108c225832b19de245407380caa54b014c9524d65836201d40298d651af335e41fa93191ad14d16383807f04ca4d0e16780caa5ab03c40f04d65836201d402982a5016a1d9c11f8237110237146b2878d0f6a4c4c96a4dbd82ba01d402987090e0e030c06484771b7a36cc65481b3220a12546d68d231a9202d43b2876710fe22043ac878d0f6a20046e78009002a005c1b8837302d6059c19d93431b020cb43118257084e1c8c326844721694d0e383841904ca339c135844b0119373e99184231b02112c20c8ce69b7b11dc0ae807500a61c2438381b1092a348c05a8767110220048828dbd1b9e4cf49a0d32325bd4cf63948dc31b12108c20c844b19d9373e029815d092a11dc03a81b11a4602d46de81630ece22043c6933f267a0fcc1f1876910de1e9c1b68015002e05ac1958dcf09e60f74999c5e706a208926e7c4770192030c38381610e5234746c48dcf04d214249994dbd8ece22043da878d036201d48b58d57262636f299fcd770e5235ea6dec767110220043c681b108ee02f4061815d00ea45ac6ab84230656110c222844b02d236f4678817f009a028299ec76510fe202423b84a2a66f057438492511aad4cd667384191b014cce014813ca65b112c61f532b81fe4cba973c0b523a604b20aec15d0e12058c97385a0a6531c246d790cb1a8d4c7e0ad81a72402351c188c31106c14c3607392d2a5ef1c2438392e981021102973c15d092e1224972c7150e2e1a42971c2f125b7188c58c52d3855a032a962c7091a86432c6cb52b58e124ac48658d410832336a958cceb08323612944cd8d083233c20f9c78d0f6a20040f9528587d212728fcc2bb2595372e384816308ee1682651c2ad259532768fc8d1a82c306c403a816084b31a2c11f8dca83e70cac15081b100ea1c1c2a785492626188c212825b12420964221864d002607b40f981f104d61c940b2817f0682021c85a8c9d1946012c05352318912125c6e6518d82c6462638485a09aeb058c029870923c2124c68785a501fe13cc281812d029e35d28c3c05325863664689814f026145be3849169892616826abcd8d00fe4a1c6bd82371aad36ee0b18bac9b6f0a6c1528d6a982f1c5438b82b708361a6a5d6c7092485058607f82f1242905763848707220a058460b8dd702c6370c0ae80cd01ae036406780db1a9e366c6768dc9236a01ec6d984191b12188c1958bad055a368e24380ca975b375c6bb8bad0bd237525d6c6b70d5e1c1c3008bac88330aac958415d982e370c0ae8db30832368c6bb4419982e10646d8c163236505760b08c171bae120403a805303620aa405a876711021e343da880102ba49946c4862306564b6c12d801302c905760b08c171bae120403a81b100a60aa405a876711021ed46bb815d1b12188c19581ef04b5057660b8d7702c2375c24080750362014c15480b502ba106611d8d9a82bb01fc3b388810e6e1d9443f8759182e01d4029870705564ac4132826919da09ac0f580331a2a022420c815d00311cf639e8d6c9aa302046a84d7f86ee039c23a4d51890a03d40654c178e0e1c248828c169a931cd46db4d158066023260bc54d182e34546d682b9055e199a68ac54d02c22dfa60bc1610a9a058c68a8b7f8e52371a0b0c16116fe0ac415d8c1696ff12545bf4c179b362ec611d8d7696ff058496592e31aed237e06c80cf19c905860b082bb056215343848707220a199e6ca8347847635c20b0c54d02c60584245868b068e36541238dc482c3058c38c87090e2a1c5c383849502c20204333416182c235220c3c7150e2e1a6a0b0c54d02c2058c38b818709161a2c20d83471b0636545bf80cb00f633a4147826f11bd2dfe6ca8d830e2e03cc0748d4b19d20a3c3a1c26f25a50d1e3848707068d106e38b870700fe099413480cb03ee106a0c3c1630e321c2438a87170e0e061c04084910ccf10f422080cb06ee1d0c23a41878a9a12549658c1682c305840c382bd0cce36ca0c3c1630cce0d746d9416182be058403a8053030e2dfc24c8d51052a0ac415e82b7176236049628d91019e00cc13792af011135465bf848b02c61c243838d51068f02041a3843c9aa3061c6a4c54d02c634561ae8dac96ff061c5bf82bd26752dfe38b87071a2a02043848491087a1c64220837716fe11d26a2c26d132134560c3854d02c648ec6d646678e0e0cac6c4807f250e0adc13486671aed31ce2f384950d01305e6e2823f1ae12dfe0b1871501961d0e073869a868f12c406541878a9a1c1c195933900fe4a1c15b826903ee0d1c0c3441b81d20a4a1a3c07f0e0e0adc134802d0e12124422041879ae208dc6af41638836058c06c80cf01b6061c6968cd71a6a46343459328830f061c06380c50e121c1c1a381bf0382481c3a192cb16fe305c6d98dc31bae)))) (q (q (ReplayFast.packedGroup 6 0x1074870472780b6058c06b80cf01b6353467591791a690c9e345805b02c61c6419392651a5601f48d6849525a6106e07380f1034506e602d81630e121c1c6988d8100fa06e2193c3270562016c0b18495268a48cc6c28d691b1601e423c82a507ea45bc0ae92a4864f033c06d92b084b3016c0b187090e0e34cc6c181b9a3ba05f20aec1b5037234748ba8d368207360c6d38d5e80b7058c08180cd01b2036c02d815d11be365c03d8d9d030f0af4922415d9b62016e08180db01b2035c0c3872702ba040c20d818704b2352406d81630e720ab406c80cf064e35446d686230e121c1c02d89fc8e73359412cc2590837040c06c80db030e035c20d8727a58a255220dc103019e4cd408180cf01ae036c95a81872512058c393816302ba040c06c80cf01b6061c24383278e121c1c6cb8daf1b9a4ac41958729173a37243118dbf091e32a20c3c32709161a2c08180d902c6036c0c382591b210c9e08180db019e03646cb8daf25620966195810302ba1c2402d89ba82070964081832708361cd439c84270476486a20dc32702c648ea193c10304b20574384870708362ec49708427064e305c1958b9d0cd2375c8658d5319470d8c5b84c1782062ec49708dcb1b652ec6081847723f2328c8fb815d02c61aec3578c171aaa2ec46514d558206328c11d9246994f09bc5524ca3820611dc8fc82591b22040c0ae81630d761abc960847f1b36305e8f0831f0e7b4b6490c441b8206096420d92e1084e18742408dcb25f518766c6807f250e467a193c10325c20c9c6e58dc8884f47646cf441b820609640b1841b246611fc6dd8d88883711dc60b41879b2e35f415b841a820709640818187084e1ce439e4427830e040c0b18059057a0d8421382ff239d109e0818d55259d061e081832704b2057403a816300a61c243838dcf194e49948b680b50ece22043c687b51002061c30e8ca31b5e35248828dad1aae188c9918427002a005c221816704ae05fc135826f19ce03a40524ca39b9e01d4195816b01fa03fc9038d071b421ca48f089388c3b061c1938dcf00ea014c0818259194e49948b680b50ed221bc3bf815d02c61c246c68d810c3a328c2d291ca994736340ae8ca32395061e6538259030e122c8fc4ca7820647dc1938dcf00ea014c6538d23016a1da4437877f1aaa35ec6ba91869aab08ec0814ca7864e373c08182591b0e4c046538d5523ef08ec6b74d5580ea014c05a876711021ed43c6810302ba1c24195891502d605a4009817f04aa09ac137826d047635526c3c495020609646c3918d847635a26e7c1b1034e4ca486a4d5599be47dc6aa4ca782060c9c11d8d72820709640818ca71b3b1ce494c8d6a994f040c19382591b2e122c15e8d9d259608fc6b5410384b2040c1938d9712aa12248c6410384b20c9c6cb848b23f20c9c12c8d97091636440d88ca702ba01d40b180530e121c1c6db8d6b016a1d9c3b4888110de1e343da88010efe4b0460b8dcf1afa49c40818d9aa4ab0cac1788b108e7b08ec39e51878e5235da6e7c1630e12169428884f30a06461a6c3c163182d25566c8873ba61e367a193c499030e09660ae81630e121c1c12c9265055a0c9c23b873b25964b846c38d49195203d4065866912a9361e970815d1b9624e2654c7090b423722193c259055a058c1ae832704b20ab4932815d02c618749658d871952373c92a4d879b5e352407a8d511b0e032a6e7c7091b9d49569308d8c8c3b124c24a91890c3a472e3948938a31312542438dcca203121c6c24dcf8656245439480cb01ea3732193c259055a058c3849189064e06c40d7931f236a43548808d16864f0c9c12c8163055a0d72193d18904b2058c19391f9195245bc6d94d879aae36b2654d26502ba058c38485a11271328e27980530a22140c6888d8701fe053c09649398e121c1c6c48dd7220a0cac97f8dc2864f01d4029918904b20ab48e580b50ece2204400926502ba1c243838ca3127232a46c08d49220a0c9c6d64ca3a312328c12c49398e524cda391c44b1271111e3848b98864f188c6e78b9d084e0dc41b9832d064e1c8c22384492169462624a849925c943560d881b31b6509660b191b304b11cee23b918919dd189636290a284b31c24383873b04b236bc312868b220a4952312c73b04b236bc03a816300a61c243128db3265212240d3868b0b4a348c27980b50ed247844378d170efe4caa312c73b04b236bc07a8ca91ade057403a816300a61c2438381b30c4a1a2c6918d49016a1d9c440878d0f6a20048828dad1aae032c1558d8103de188c9918b9d04ae109c00a837106e60cb419387230c9a059c2be90b49aaf1c24383807f25e22552312c73b04b218762438dae84b31cec0b1870904b211dc2d087090e0e187497093071bad18763848707220a1a2c6e4847f1b7d096686a873b04b24cfc39d861d04b2348c0ae87090e0e44143128d5706564be45ce4d5782c61c9e3948dc91b1203d46e94625836201d402980b50ece220440087b50f1a05743848dcd1aae45ac07a832b03de4c4c211891502d20954221808702fe09ac0528cf084b31a2c12c8d728c3b1cec24a84871b921ca46e6410383de4c4c5ce816902d60954080c4230c3a1894393857d0206040498a50d582c645ba6bcc88110011cee39d81630e1235e42d04dd380fe0aac0654dbd8102) (q (ReplayFast.packedGroup 6 0x23f46d6933b1b5e1c8c67348fd8e121c1c19588f7122a24844868d05083a0bc46b847778d761abc18f805b0e1232e46588cc121a24952220c68b05621aec357831f00b61c6438487170e0e32ec6c08d831ad2344407682f1092a032c03d890712020d1e238841d11f905a61a38777176205a407681e7068e1ddc5d891e102d206e42208dad19534cec6a48623193b1c243838c82888347845d891c9195234dc19591e1023e1c2438384810c46247c5ce854d03e6353c4408767016a034406f8ced193a10142204ca9a3c233cc3334c9b830633c2645d1e700c92ec69928ca092ab121c4aa847703722ec46d98d771bae353c6e4893900ae037c95681f297631c24383854d0cce35243118c8292ab322c6d6416980b61c243838cc1198a333c1958623173a4784868410190021ed43c6854d00b632e46608c9b03de0cac989825b02c605ac08081688eef1a2c158805b0e321c5c3bb8ca11a6632cc69a80ed092a032c03d89bb08e2107449f4777868e12548f082b100b61ddc868933b01da0cac48d80ca8eef0ac402d8709088e0cac66080ed12a2032a393cdbf01be352a379c54d0ccf1c24928441b80b632d406f8cc6868f0d1c20d4441808a435a20dd1e1263501be024806e868f016c65d80ed0e0e0ac424a86810196006c011806707a204f2193c045243d06e60dc82a1053e35ba0dcc9551b01058e12a801303de05ac6b8854d1aed057642f877680b7481c0ae816300b60ae41ae405b80b61bcc0dc815d08360ad415e87390e6a0c9c31183468837058c1ae815c837336c40aec7090e0e0574976805b02ba499c698870900fa058c0be8d01028e03e401481b908361bcc03c84411ade49946c082590c46352415d8667087a06dc0d48db32492351a21ec053087a02d2333c47723f110f6029876910de1dfc98e812a82bb1c1c384910500b61bcc393815d24ca335c8ba8ca90e4e05749328cd70e1201f40b1817d01f200ac01481b9083645d402d86f325de014c21e916b1a32340c6c18035028e01dc33386690169199e02987650ed221fc437874f0efe0184096812b07c613cc1778666887b1c9c0ae926519ae1c2403e816302fa03e401580290372106c8ba805b0de61ce4977805300f2237c21e80b508fe120420f84791a0e375c6e681472196354c1b189ca887b016c379926511be014c02c87650ed221fc437874f0efe10f43118cfd245a00d40a382ef00c204b41f184f30ccf08ac30ec0c907b110f61238dd882bb1c9c0dc805b0e121c5438b843d22ea18740da81ab02ba4734685461d8372199c3938d23037210f467582511762109c240861c9763494c13580790e1201f40b1817d01f246b40bf841b22ea014c05a87650ed221fc43787590efe2ec411d92f50112337c141923c9763014c6898cff176235aa675cceb1a5533de0da815d23c2342260bc36303ad237e60b8d208e7336546be86231b3d1c9e24a91f903724b5c220c1b9257d10f602d93028837058c06b80d923b6237a193d18d1af90966980916d1af906e602d86f30e121c1c19382591a9206e431192ec837309640dc82ab1b01096619381630e321c2438b870704b2106c93282ad0e721c9c66b8499010210f42208d7f25a5106e3848707220a0c9c691825900b61bcc0b180530e1233dc03e917502fa1ce407c82ab083616942798d2b1a76188c6b88d191a0607bc1788147025e1e0442f87a9044a17a46e24d3ba2ea360c68881b519d534ae6bd823f1bb1106e155805b02ba106c69b8ceb8e1201f40b1817d01f245d402d86f300a601e424086231ad233f4688814705e204ac3c0885f0ed602d406b80cf1a8245e4670441b80b60574384807d02c605f407c917500a636346eb8ceb00ee4b843c0885f0ed6106c05a4cf780b6058c69d916f24b5106e06b80cf08351ce638c873899af016c993425980b61bcc384870719ae096493291892202188c88284871b7d1c9e02d86f302c634d469d8d511b49096602d8cd719ee057406480c3064e058c38487071a4634ac8ba817d005203e4134910504b2121c3934d2b890e34d267bc0c90186016c37981630e121c1c2449231091e34d46df817d0c4600a41348d8499af0c9c02d849302ba33dc93292ef19ae45d493292ef00b6057406d84770de6014c9988077016a1d9443f874f1a56188c69bc72925f534ae06d80531a42341c6ec8035028e0fd40304cf780b6124c0ae83271a46036c06480c302c61c243838cd722ea05f401480f904d2441412cc47700b61bcc029825900ee02d43b4886f0efe33ac3118d711a322ec46814ceb80a634846838bb11af5096623b80c90186014c02c82591ad2344403c82f1016a474c9164cd781b611dc06480c300b61bcc02987090e0e34ec8828da51a66369c20c826500f2349466b826b016a00dc22591ed011932a60da8d211a32305e3118d1097630bc4915441b9aa645e4678432780b6058c38c82b1083612548fc832700b61aec357873d063e45d467b8d2693771c64384871700fa01ec0408cd708e21c8c6994955854a35a2193c2b100b6058c38c8327083734c403e91ad092a106a193c68b0562016c0b18719092a0c9c69a873980fa46b420dc41b01950c9e38387090d161c9c8828327054201dc02d816300a645bc0ae8cef016a1d9443f88090e7237141fa92a48e731a2c393805b0de6) (ReplayFast.packedGroup 6 0xd8c2a68be0837300c438c87090e2e11c40cf92430e1206e41958d2b0a9a2e620dccd7d19c235046c2844b06c62f02042c05b19760cac38492431a0d00c60188d391a4e016c659823902c63492018c031010a016c66080b90d7649f40324163808e441a081c045220d021635d86af010a058c6b881b9063e3464178842102063712210cdc70d6e1abc383832b163219943008b16837302140b18dc719ee00c20b1c0851a4600c406280bf0e321aec35b86af0e0e058c18f81b9038211046d3841904d2067c0168723084201d402d87090e0e32e46588ccf196a32dc656805705e2120401e818301a228d48f7841d145d1c8e04292e4888300c40dc81c10d761abc0b1831f010a02e447e92e5080a1c8c35d86af063e1c64383819f08820cac39386232446291a393cd7b1aa633c469082f10de7060c51244418e121c1c6c68ca51ad233846888d4105e2060c5178a25064a28d20dcc6bb0d5e058c18f80850062031405f86b70e0e06e4134802d25ca322c210c601219106e6998832b084206e20b1c085006202e406280bf0e0e06f40e58163191610148f48441003e01141348346888302e403443478e124cc4195834712721ca45208c9b1aa50d1e383854d19e6353c67686230306291a0dcc7090e0e2c64588862319e5058e01881cb037a021469181a5018a02fc3838c8b02c6327403a87071a060cac3798dd71272353c6e484810c4607cc06f88810ece247c05a4163818e02e409c86b70d5e0194010860107c1021603a8031034a031c06286bb0d5e1c1c34586810bce02146b88dc500ae0a940b1831f1a3203fc1788103065607bc0dc82251b861eac3d381c1107a21bc6a587830f261f6c095816503aa0d52081c239020506e617880ff054a015c384832b03de2c44112858f0f021eaa0b1cdbf034a031c0de81cb0e4e33bc05a876510fe202425183e307ce0fc46dc8dc106ea14241ec408580621c1c062868b017202fc02d87190d761abc38b8163063e02146d3841904d211c400f873d037207040cf83470882019465c444185e2347c11c8d0c868f1cf4333815f19d506e62a68d631aee08e46ea40858d761abc0b1831f00621a2c03a81a5017202fc02d87190e2e06e404281c1068e111c19588351a1e32e46b98d3f00aa03fc022847901be02d43b388810f1a05940bf8441014120d60e080b900b620d41789185196120d60f78057018a031c38386810bce1a2c0d287190e121c5c3338b1916220894235841f0f56013441e876d016a106c20090d6888f02e402d918519750d1e38c871708e2067c1a3832b0cce111c1788d731a7e345c66f44479a16346c68b8cd4868f36146a08d6919c23444225818305e228a2042c6bb0d5e058c18f868b0062031c02d87190e2e1ae40e783470e7a434499c8085008a0cac333846b08020dd441a851507b10d1e38c8717120e11c41a3832b0842199a1a3c7091b0a35a4670933908960bc459f416380621c1c062868b017202fc0de81cb02c6369c20c8269003e019403a805b197232b46658cc7196a106c65b8057054a11fc225834682c700c40e58163088e340c1958d0701724612681c70926722d541a88b98888f072c3458719037a1c5c238819f1a060cac2238d2b99da353c6e48d178306112c51e4d0780b61c248688b988ccf1c243838b19162210745864163837200c40e5868b0e32031406387070d02179c0d280b90e2e0bbc333918508e2058c68186f31aed111e2a684468ccf016c86886671975058e02b80750e321c5c2388d03065607bc11287ab0f4e20f443787930f6e4b340b14d038e1236146709339265933de0e592de92ab0cac96d48fd80b632ec19588fc868f00f48f740318062016c67b8cb2806300c402d8cf7198100c603a895500621c1c03f82ab04ca09ac20c8da7036233f467b805b068e331267ec0f51b4533de018807f0e0e0aac64ecc9d04d10d1e02d8ccf090232e402b834699d728941a48a2699af03d424480ca993b03b43924c8b80b6333c4ddc72919952556018849505564d12483c7170e3211c43848d051a3633542258b8306a22cfa392c01f00c90d1e02d8cb9198e32dc65682a5007a112c06a8169a55e0232018c03102d233dc6984169836206bc86a91e11a2d00c68e4805b0e1205a41a38bb10e4a00c46608dad1a92188c48389550b424cec64e495589262552483c0ed11e7322c0ef40318d761abc18f81b90e121c1c19580311ae234646e3805703de03fc1788b190e5219946e18225092616943d584f30f0320f43c1813280630cac35d86af063e06e4384870711fa03b4018878111e62e7446f862305e235ea479c32b11fa03b401887090b4202123c0c6bb0d5e0c7c24984218e7a02162a68d0505e235da018c32b0e121c1c47988f716222c6420f854d11be188c21080ff1af6375c24981ef0b4a13cc0b081330f021dfc42f886f0e7e1ee43c7801904aa0594018808504d605fc04f8cf0920328941a68a3891fb016c3838cb919624b8c6674725868e36046c6916f26211c8e0228068888311ac194c40100d10c9619483250a9e1524392861f0c3242d21a3c6bb0d5e05a418f805b0e321c5c158868b088232846988d331966349c6848d3501da0bc424a80cb00f60d1c4dd444182d2110424a916f0d160ac435d86af063e1c6438487170eee03b4065807b08e2))) (q (ReplayFast.packedGroup 6 0x16c08181f3068e33020f9c10300b607cc1a38cc483e700c493291c90206109c0f98347868e122407687190e2e10140348045009211cc25a4347884e4b920f9c1b124ca49cc156805b0e121adc38b8707199e32ec240862306562e7448f81f311021d9c42e80b5083619c466685e7045a43340fa8cc30bba32dc2e58ba8820700c493281031b5a36041ad8ca8820700c493281031b060cac02d8cc501da019402291e72446290a081c031084e322c93287190206067c1a344478e4a08b2220d22504b5109e018835b892a47e20b0d1850521021603f90b2806300c40428d271a5a08f469c4085810a00c40b08d6e864b011c0344067803e019a0b0cd91047a36d2080c3490ccd021601880850202058438a87170e1247320dcc1bd03cd0586080803100b605846628d711b2a10842204161806204040428161064a06e403f87170e0e1c8c05d835508420a4c392826686ab016c4dd432586aa016c667842106490d5603f805b0e0e32f40758421088e007c02292a104cd0586042810102c206e63938c8a82c300c40808161010a1d9498d416180b632f46be89150f01040604280311b6e06c403a86bb0d5e1c1c08080bf018a05846b88d951b8e352c02b836301ba2dfc6e181cb063e346492e82f116120cac3348d8325fa1f0a0b0c1010172031405f8031010a1c1c0dc81cb02c20994134872305060d5469f92171a850d5613586bb0d5e0c7c39e8db7036201d424d836301ba497420f83551a1e01543e1435580ae1f0a192cd7b046a359a0b0c6bb0d5e0c7c6db8707064a058469f8d411aa6342c178895482c31cf42a4854f036201d41b180dd24ba107c46f8055016a1dac42f87dd06aa188c30f8619194a35a4178816116121b5c9904355836235ec6c682f106a90c96383873924e24aea0dcc031010a0c9439d4101806202146db81b100ea1c240dc8d711b2a371c6a5836302022dfc6e1835b0e8616820dcc031010a06e421383250e12168438a87170de51d0e02b807f0e0e0324244826504d60a0c8e382351ac10d6e384835b0e450c960428325064e322a192c719033e0c946a987291a9d0c96384870706c61d0c3948cab19da060c5298a39064a296a3a1c7091bae33c42a6818314a5109e6db8d6b1a86109c6cf87291b3623f43848ce501a21c8c06485a509e605848f08d128e4701fc38b8707237a0992379c4890d2d06e68b781b884ab12540654085810a0adc383807f04d207dc01882551ae23654220c2351abd095638a80310e2e1c1c042807f056e09a40fb801f04aa02e424d87430881126e00f844780b61c5438b87431979095638b870700fe0adc132826903ee0a4c00f805b04aa125c06580e3088232f212ac255243e110602d9227197109563848d9b0a9a2f841a48b98810b00c40428d711b2a08f46e24085810a02e401887150e2e09540de81c10882126c3b68776888300c422087650eee245439144418e2e0a3c35d86af063e016c3848cbb1afa35a46c48d110a9a0bc42208a9684ab021405c80310d761abc38a87170372072c18f8255088e0cac379876d808a1d0e8f8869a8de7016c65c8cbd196a32c41b182f11611095601886bb0d5e02140638707018a1a040dc81cb063e1cf42f38db7036201d438c8717051e067c24d832b0de6095469f874319bd095602b81ef04aa089411e82f11a3d09560f780570f561e9c41e886f0eda1edc12d8255083e09bc67c80b48de71aec357831f1ad6350c96186f319c9126e6be8d69047a362a042c0311b6e06c403a805b010a33146b88d8300ae07bc19581010e4e360c6ca805b198a1c643848717051e33a413780d3154a09543da88810ece02d42c88dc3219636fc2388aa30936114c55084011b7104066c1832b1b2a352c1b18b72810b00c43848085120e432c47989150eca1c9c1958709219600c46db81b100ea016c65c90d11996015c23f810111021d9c05a82c916e11d9619580311b6e06c403a87090e2e1c1c14789390eca09bc0698aa511b62ab42a6841f1aee02d40f792b89273016c38490d1194e32b248ac32b01e61c24865805b0e2e1ae465e8d9b0a9a2454210828d1ab22a941398ce5008a028c03390c721d6454467f8d931b3213645c548f380b632ec07988f2920f021424587090b4206e247ec05b064e32f241ad0c708e51f6e3b580b4837300c40dc83270e321c5c147819f0fb60cac41a88fd0a9a353c3a18cec91fb1c245b88aa506c609bc66d48358e12350c6728d9b0306153452047db8e1235f46708d411b12060c1b1854d14a506e602d8709197632f465a90d10656328a042c031010a06e46b4832b0fb61c9c6b58d691ae61c6438b828f08e2337c225826f15451f6e0dc8d69065600c46b587091a7e0d8c5b8854d248635da0dcc031010a06e45d687808f1b11e490847818e461c9e02290dc8e471c643848717051e11c4391832b0eca1c9c6cb8dc904de153455247658e2e0a3c3848ce519da15342208aa48e4f1c242258aa3170609bc2a68d9a8e471c5c14787091afa33846c48d850a9a112c569844199ba108602390dc837300c40428db70e1206e49218057036201d4210832b03de1c8c3b388810f6a095413584408e471c8c6cb8d4d1b920374963472388f202d407080df1a85110602280e300f61c6438b91eb014647a4200846a88431c246be8d411b12) (q (ReplayFast.packedGroup 6 0x1fb63f787ec8fb31fbc3ec47c18fde1f023d8c7ef0f611e263f787889067210441948259082209240ec84110391e6e420879a905b219442d482b90ca2152409c86510911cfe449873e900f224c42747e18fc2218a402c7e1107d20063f0882c8ff31f8440947f38fc21fe23eec83d10c11f3e42f883a8f87217c41547a390be1e8a39bc8810e6d1efe44087f28e27223c38947bb911a1c4a3dac8850e251eae44187128f4f222c389479191121c4a356c86d0d591e3643586ac8e7f219c35640198e7e006239bc73700311e2e07f8055234510a60d384288f031b7c8a6477f8b0e44da3bdc07f222910e60408438814f01ec05340a380f6028a21dc081087510fe040843e8c771c1c31d426980fe09a2130c07f04c1098e03f826284cb01fc132477780fe42c2133c07f04cd15a638485688c7f1c1c31f456b8e1215aa2b6c7090ad9159e3848566814301ec050409f80f6027a052c07b014918f6383863c8c731c1c31c417780fa05da0bac07d02e905ee03e817a8adf1c242b74031882600c23b6c05b23bd1dae36f91408ed30df48794767808e435a3b2c05b19951d6e02d8cc88ea7016c662474380b6330a39ec05b19791cee02d8cba8e73016c65c472580b632da391c05b19691bce02d8cb08ccf016c657461980b632b22a4c05b1965126e02d8cc088a3016c666444f82ae0762214c07501fa06040b244278b7e00ba20fc8650f7d106e0de813a883314dc37086fc878b0f140c181811d1d0cb603b81b106560cb40b243c59d86062478f43738cc211aa1b8c75310de1e840ec435b90121282196c10104b505f632a828e82034a4c3c84031802e282c00b83590062471205ac7e1100d00c61778017236a0abc03c917d06ba480405f80b9039a00c40be8017055e0d7405c80b5230a040212cc4ad08d5040600b82af06ba02e408082d0816b0bbc05a8017055e0d740e691b500b632e4868825900b647d465b82391999096602d8cb519421c643848707033e32b40c18a80816b00c400b82af06ba073405c80bf236a45f49008079016a05f66d38419231e199c135801f00ca016c6598cb521a232dc65680ff007a060c068808902ce1d64081c87f0f1502d600b82af06ba02e48da917d240202fc05a82d1230a040638b8163052102d602d8cb919760a7c3118103199d00c600b82af06ba073406380b9236a45f49008355058201e41a187090e0e343c6848d0b193e1dec68e8d0508fe0b4413580311a2202d414f8be704ae2e7419b87b70f760cb41b2886f107a1f943d38805110e089421488690daa0dc41b986ac8063016c00b917d19620abc1ae81cd1a12341464f91b51a1602fc16083430e321c2420c8667033e335400f81830062294c5208a67066e114422790c0816b01e43838d1111be0a7c34586811a36179c06f9181044900c638c8717106a11c200bc017006201f402d8709020206ec0be801d21ba33146608079037646b40bf917922ea016c3848cbd196248a46568caf053601540da803b04b202243ad88810ece1e3405a8cc708fe432c665425980b609ac137925319750406018805b083600c402d83c5002e0404932825900620d6c03c917500b632f49028cb1196a01540da8363195e03ec0a2841f038e332c23f91ae883f016c8ba8cb100aa01e438491ad02fe075c3d087a310de217c3bf876b025a02d4279847708fe169466541018062016c080841b86b63302080c03100b604041e2c35b1989040601891750d761abc18f801702020d6e30c871900ca487c05c854882031cf40ad87cf083e01e46db917506aa016c65c8cbd240a32c465a82f1036a02d43b4886f0efe32bc07d81450255005e080803100fa1c2400b81bb02fa00a45049282802f00c424d801701da109c0184179883a30ea0b0c02b0789005e08082ad0062016c662835b199e005c4dd807d038e335a00bc05b24ca32ec3118481054245d46588055196a06ac03c82ad198e106c05a876711021ed4400817904d6095c00b81ed084a32dc22591f519590406018807d0e1205840dd817d00520404333c707253d0406384803100fa05840dd817d003a03c48ba86bb0d5e0c7c02d810100ca3302080c70900fa06ec0be801d22f2056c3e791750201187e02d8cbe820303c4032873d00b61c6438b8cb9198a32c465d82f1083a188c0808ccf0d1611c20b0c03102c2126e02d849b1981186603e87190e1249d22a4c1a32359058601891750d761abc18f81608203040458f416182c2126e076842780fa1c643848065230a007492c435580aa015c687416182b61f3c8ba807d00b61c1c65c8cc5196a32c415281ab05e2040c667862319760aac134802922b2071c4dd410380f2015c02d870705621a2c663841b08f202d43b4886f0f4e040c11281eb03de09a465d410385621c1c639403180624994081835b1761040e0b0803102060d546c8805b198203ac9328d811b5a1c6438b842100ca3574146804523ce01241368d0119ce109c6d4435580b63304075849a82c3040c0b086bb08420baa0b0c161020600c41ad805b0e121c5438b8ccf239a0d52213c4730312113450a4161820600c4932871701e2109c2a4842102c203c42a7c2ad05a1152602d8709199e0d5486592e48937461407882ad24ca1c5c210829105a10d1e0de80ca820700c4081835b23fd07ce0fa821a8207) (ReplayFast.packedGroup 6 0x468e15981fd0459467e979918da33204aa8c4c2ad22c1461e02680a2a30b191c12987ab241e0cba8c0c203040a1b0a8bcc43b25d216046ce5175848e409a8b7c30d027545b60a78130a2d7039c14080a2a29b1b54396512d81e244560df80caa21f03c4880c1c1019543ce24a83dea1d70aac13f90e783ee0982870d0ad0de1435e19e8366a1ab16ac2ea50d1809e2ec2865c44b088a3a32863ce93029e39ea352d26f0aa50be607980e51d210bce17986a505f142ce01988758896022a3b0c26f01121d8443a50b18bfa08ca78fc1af01fe0592761c2af05a13766157835e9baf036c23c8dc891bf010446f4dd580fe0ad40654dcf8ca618ea3b9c3ed09b21dcc0304dcd81f603fc73e47738ee60462234c4690cb6028a6e5c10b22ad372602a92e69b8f03ec0c481af02ca4af40964dc5809e00ba6e1c5bb1b831b9c3614dbf852e07b4136825680cf032405e8067045936ee0e18105028536e62818db789260f7a6c5c48d1b1536ce0d491d7026136c60e282b506ad36be07380a29b5b0d4484d909f0e5d36a62c4809d034528fe51f833f16d9369e2d485d0900f201c4214da582a2396a6d1c6e31b431ccc37f4d9f8d9a452a6cec4c90ad1366e35787209b3313a46cbc6bd0bb9365626191509b27130c2744d69866e35a26c8c7331b1b193c3904d8b86fa0f6a6c3c65b0e410f1e32b869a877b0ef401083c69b0b1ccc3904d8381d2028a6c0c04d08be35fe1bb83be9afb1bf435885de9af71afc2f14d77903a1eea6bac6570bba1ac437e4d738afe130c2754d218c8634826b8d263108a173c35384da9adf195c3904d6b898613ba6b4c3490665359e10a82ea9ab3160436685b30866159c6ac86389acb08542ef4d638dd20c626b0c3af1abf13042764d5d875e13c26acc6630b1a1caa6abc6bd0bbe17740278379077d355626084ea9aa70ed42f14d4f8b1a15a26a6c5b30c71352e2c084330acd35263cd87ba9a8f16d42ee4d43875e443a6a0c5b7005d34fe40e887b90f644a269dc81909b934e636691289a6f0ad41ae4d358b6e16d40174d338986159a698c2cd2685347e2b98d1e9a5b4a541b34d2ba4fe1bba693c539228134960fb82629a4301e403b8d209a4749ac8944d218b5618aa68fc4bb0aa9347603c84810ffd346e03d80e5019534662c0856c9a2f0dd41ff83d89a2b01340504759a3721d62689c5b90c71344602280a09a1f165c26485669a1b070c08281749a1719842394d09821605d2683c1c3027534160da82f10255340e10d82dd05d12c1e1ba8511160d340606a803f08a6023267fc175235604342b34cf98d0a1c8267bc40f00d90bf62848403027e0bf44dd4cf3839a168a213c5c1084d33c62a3859a8bf317cc2fc86c299df170c3614ced818a079a675c5870e410bf617e830919cf0e041bf86c299cb01dc15091b6888301dc150832b088132960cc8ca499bf121c1ed488b880a01b2144c28911153376157911a99b70b6c1734cd58c9e18f2667c49307c1333623d87fe999707240654cc980660fa4229806117f72fec0454cc787e633160308cc38eae1fe42514cc1839604ea65fc18303b132f632c86890e4132ee329863e997344b41b24b7f8c9e2dfa65bc5b30bb932d615882d099670dc40304cb18d1e1a343904caf85464792656c2d11957032425a4ca98b0a1c82653c32b0542040c3d98ca70026096a653c32b03620592652c68f0e41328e15781cd19ad32860e68b8a993f16e431f4c9d8a6613048a84c9b8cea032a0c3c1c9030d322e2f383da98e704f401583d898db076404591fd0f3d2ec61bd83c2975b15e4389431386260c343614b8b857a439a5c1c4930a220f7a5bfc5b30c7d2c463ba875c9613193c31f4b0789260f62540c10302cd23ce479811690ef482c3ba91d510ee018251ac453011528a63dc8a258f460762504c58509d526ee24383d892ab119449cc4870969247e1ba83be922b00b41e04907a1ea086a47ec4f503b24a5c09648f3a3721dc246fc4d90231236e1ba83e0912713cc2f383e08b3f12542cf488f81ca079a1adc7ff06b5223624383e0911711a405148898caa0a32443c1bf03bd2216256869a9107028c2c4819c910343dc2ea46ad8e961ab243fc0e908ca028a43bc1190a3204b2437c7130fda0d9a1bdc37b06f21b0a436c1b30ffd21ae23e849e90d30af41af431d83120c72433c32d0279219607984b490c7052c3c5432d8dd20c5a18ec0fd06590c5618a86b5063921860d991b082d301cc0b4485f854e48e242ec0d123dd216e28b9276865b0a84196485580ee2c1a429c0db2509213e23d84a2909301e4991484781fa49e2420c07318d920fe0d4932e907b01cc68a406180a601822e9c6c70ba5175636385d482cb01d40b2408d80e6023212bc07704ad059e03a816682d701d40b5408980e60222212c0790849089602b822482670154099412d80aa04b2097c055025d04c602a813082570154095442380f2108a045c0730115023e039808e89c31b2427044df8d92137a26ec6c909b9096e03b825a8de31b1437846f58d8a1bd226dc6c909b5175e36385d68b9f1b1c2e745d18d8e174241dc87710a5208e43b88228ffb21dc3fe47c990ee1f223c3c8770f0d20d643b88468f6b221c3da47bd910e1ef23cbc8870f2d20a643788288eeb21bc3ba47ff90fe4c2a3f7c87f0ffd))))) (q (q (q (ReplayFast.packedGroup 6 0x435632190d4862307241885299820a4a62858c2bb21614dbe1a6913490d307344344d07820a341a144c0e9051120f6067883c8e8301d4383870900f21d026a6c70902f600ac38391ab018e4ba40e2801691db19446a647778c9a23b2230c2b30eed0a163178461050a4dbc9b880a2a6e736f421d84c306ee13ba9b8c01f0042098c064843aa6df02ec05e8263005a10ea9b6c49726d70adc06553698926140c68b53678dae1caa9b2c53309d14d8e303820b0c96369a9b0c2ad0461046e26c811aa6bf0bec117535d83ea08ba9adc5b30ca2177a9acc0e901491a660f78698947f28fc19b833b149d3b162b98ec4a6af0e4c86a4c2f985e19345704fa58a3612e427d4ec58af615e45334983930625fc292898e9d633ac47628fa4a6ab27ac2bb8982a6a71ba437383dc9717038c5c5535187e6128a9a7c40f24b134460718d10a69b07dc10d534b898615a20c7c577031d4d26361837b268f16f4017534586ea26ea9a1c36f088a108a9a0c10d0aca455a99fc48f25b14cf60829182a677194c2df84310c714ce632d82d0a66f0ab4116533585024cce026809ea66314742918c64a65f01b403580bd00420f62996c6490b9d48f636785a9247a1bc2995c649215d4ca62c284eea64f12dc26d53258ae612ec26d53238e56427c894530b80764c2a3a3c7470de94c862b18176a63f06a406e8dc8a63b498c26d4eb183160604758531b8d661b0418f531588ae4314989cd73077d21ee2c08470904b1b4427b882510f54c460c593108e6f01dc0f78736a6230344045530f8eea1e3a985c18b18d92c4601d80d116214c1e2ee93058d7a13ba981c5450a864c062c284c109dd4bfe32b9224a5fb16544028784a5f7094c84b52f98da244a2734c74d102d35166a2873a8ea700c43a94de59cd211346f252f58dde1cfc43852f18b56190c2e852ef8b62177a957d2af1c714bb61ae831e90bb01d442e52e78b52173a972c6870e414b8e2c28d549623062c58852e18cc64b7e366872aa5b710cc31c52d98ac6168296bc661013a11d2968c349228d4b3e2c384ee9c1f15fc3904ddf9bba37b46ed81831bd537766ee8ddf0312383a6eec18b03023772588c08b16220462966c6590c9e10ea965c6570bb93a863258ea0a58f0e2c40152c58972136a961c343063d4b063df83969c0b394c0a68e04a57f05147024ef9a57e052c0a88ef8a57f3c640a38f5aa57708948cd8132a5731b7c6d052b7869a44d495ac36525631fb444e52af846a3922956ce15047a385a7e1c23f048e3f0a952c27f05a14a8679e8df1047e3caa7fdc23b046e3fea94fc01f045544be0d781b1225d081e35e86c1040d4a660e19318a52f160c0d15259808a49628bdc04922f54a4e0108027005a4a2684c84eca50f43e41ed5285892a0f6a7e8cfd104763f2293fc0c7017a079a188c2b9062149f605e80bb0d0149e622f927786ee10e293ac0fd0312059a42ad14f04551d86195826f10aa059400280130ec121563c991c3256e1d7c42a8007011149ce2a6816a8ec30a5c3b05271835e03fc099526f80aa06dc9345267870a1b0a930c56321a51a6614f82248d2b1a5438d8698a4bb06d4099525b8b0210ac687525981c601a292acd2d0de9494640c87e6a493124431883850875491e09e80230195490e1168025019548f643988450b9d48e626092338dd21b0a446c88d0821454629c9150a4630e44916c5ab0b9d48ae0df8dd4a4531c7c0ce5227886611ca912c5b10bb935fe2ef85dd009e35fa911c2df05d5487e330809d051d486e1d083b3005d058600e8160a433192c19e820b058e09f286bc34d21ad485e02680a6993f020403f8c9ea42319942f65207a01a407c3119028a403088c81351ff824a3a72807c57b0226403a7c3c5df0d7e0b9a750c20b0bad3a767c38ea1088a3a727c3c44b089a3e1a8fcc6df0dfd47de2c789508f1b1e348f8c81d09b5234e040807f0c8e192c4698b7f119d47be2c48470928719344a151ed8cc61cb28f5c6730d2547a63da91e790e61bd2784cf191e12060c74448ef8e261f6492648ed810201fc324864511da2dfc47751cb80f601fc32f91caa3c33aec785832b1d35477e03d807d0b0e06828eec51b1a45428e78881831d013b763628351214525c6305861112e13a6e03d807d1d363c2a691cd230f2109b6139826d1db9476e75d88cca3b3030c05f808100fa46f42d1856a9e2b1b041754ec99d9209bc7fe4f078b56174275dc07f1e0e3aec0c181891e293aee783807b00fe3a140c08eba86c3030405f808106c2005a8ebc79124d634e24a1c08100fe191c3258942a24b12ec26e4f57810201f42bf8f56a0871b74892500f8972147426e4f7184a610748218f7105e2403a7abc4c30ad93bce03d807d03413a6e8e982f11de63d5c0c58e9aa3a701ec03e8f991e0a062c75251cf8cb60a3a8e6c82d0fa93e6e3d388130b9d3c1e03d807f00fa3a9c7cd818b1e0d23ee1a8834911f5472e10a8290a3930bdc8e286f0912322443965185867246124a1c94316fe25028e3c6bf05d53c2e03d807d1d7f3afc78551ad8da6471a75fd1ad1e36062475f4f9fa5361f1a785cf0b1f3d471e17b9129238b1d2c43e51bd810201f48dbc4c90ad946c601180bf027534ee69d87909aef35dc26d4d2b8d8a34aa785cf0b03163aaa8d6c18103063a2a762c1891d89) (q (ReplayFast.packedGroup 6 0x4d22a76c7f90f495386321820b29c150162d5864328094e463669390a79b4f342e8549b867a526aa75c5331aa953a60278906a80b1844a0254e78cb211d2a72c7bd0fc9538e947849c9e0f082c78386f4a9c31844a704c518d8e3142a70c6ef1e0f42b478354df8a52146c4fa54dd908a4a3478354db86460ba2a6cc39307222ffaa6bd3ab21a953561a68364a9a71f6c3e78594a9a31b8429b9140a99f1624a664f75828e3dd2a66c6591b09532e87b922ca9931f0442654c781d6068aa62c2230bd9530e5f1833d15e112be248926725d1129e25384aea9831e1c3f353db8a6a1daa628d3db0f212b5e56b8c50a97f082c55c54bd99ce0f828f8c39323e152ee8b48514a23f056c88f54b98b1a39a228cc519182214744ee54b7817a168a850d0a1225152d606384b4a9670b1c12454b1899642faa57c109027d52b63f292aaa957132c36154a986424512417c82f0aa5146628c852713e9529e10c82eaa94b1bfc38286e10a79528ea4794a1809a0682a4fc3872649527690d85dc8bc30ecc2f0549b858e4adaa4cc48f0875525e2d885e08fbf0aa43ef51dd8da24772a4ac65725dd524e32b85e4a9175004a455491871a50229f1c65727c5523e0ce81a101ca028aa46c01f005a0efaa45cc310aea316a6e0c5b11b815226a4486450c8e2b52a44cc4b0c9a2beaa41c60b29055206a408a04a90f1494a42c52913b9520e30a8c0aa903149c610547f8ae63212a3ec2c706c951ee2b98be0a8f31224215846aa8ef123c2d1511f8ae6447aa3ad47928ee51d2a3ccc5718ca147c60354778a36149460854759842146463d4d238d8a348aa39c54309d151c60df819ca8df161c32b9306a8db51b4291852b182151b64ee851f13e9375e03c8dd6911f067444781a0a8d70aac13154698da21b4c5a85467823246540ec50a78f5620bc8535465876a518e1bb843aa8c343e405f85a0a8bf1c6c37e545d8cae3612a2dc6b309ca1bf295ad2b50e594d9e2c79366a8b3163c96f54578c02515624a83d8a73f19749cf5453a75e0d3495a455582b61552a28c4bd277d513e1c285dca89b48f4582544b8cc61a4a546ca8d0c962882a24c2ad0d25511e64285751899511637385bd0d85510e2c78c7aa88332142bb8a88a87f161404c83b708e950f65e0857517c150ee623857518fd50e62c78c74a86f0e1c277543589d250ce1c390e0a86342b437751d78d8a475aa17c6e50d8550b6321864714394ffe32193fea2871e6c8a1542b951215f4626542989221a5289dd13b06cd509e5e0857d14a95096623857d1505508e3739348a84315fc261941f809e13baa0ec34d2181506e16390c0a7cb195c9f2541998b615dc5375417a6721a52a0ac66305821a5a870c64321c248b2a09c64b0f6947c68f8922ca4630e4491891f1a3e2212aa06c57b281950462b98c82a81f19241c9881ea81b15cc53d540b906a1f9aa04c4bb103d501e1c98d70a80b082c8575403895a4b5aa00c5730af230fa9ffc64715794ff62488690a7f715e43d353f985a21a52927c5a90d9e493a9fbc5af0bd719942f54d418bca177c1dc8d40a7cf198c9f3528ba5161a6a959d2b30d354fd629e86fca7e71b848a053f18fce1e1c0ac4d7781e24364168481f8d9235da3c4c81f0f1205629f7c52521354fb63079230a7d712b434853e98096029a9f3c2c10d29499e1c19266a7cb1ccc34853e384124bba9f0c51b18e92b5e3218ad6a7bf16bc3328626a7bb03d416853db906a4d5a628cc510c96192456d4c51960219346284ad78c8e191456b53d9a15609ea9ebd3d714de15f461853d78af215ec53453d5809602829e9c34d06cd4f46160828ca79f19143218c46a79b42b437a51e79ae2479a9e5c48509221a5a9e4c48508754f1e324923ca78b0df4246843aa78743dc2e853c183aa27fa9dfc58f0aa14ef641a90d4a7771b5c2c791faa773163c63c53b78b0a0edc27753b5869a4e2a9d9c029005609a406492e8a747031406393a2a76303bc03444af895e032a9d7c6d9069a1cb29d6c38525d1347e8908d1ea757207442553a989220adc9d153a7870a0ddc2ee53a5840a07dc2ef53a384d200b49745389a712225a9d0c525183d4e7e1d59224a73b0e1c2ee539b838604140bb5057846a17b2829d05320ae1ca48275399899a1b0a88fc4bb1a3e447c26d539794ba2964332915ca72b190c5f553938226452a9c8c74d225118b62d786650c592eae1a48baaa71f013c23a538d875a11d29c5cd2d21354e269358816a70f06ec06553858f6a21cc40b4db380aa36ca9c1c6cd215d4e068dd8292a6ff0adc34a537d856e1a4a9bdc1fd056609a29bcc1bb03c94dde3328ba2a6a34a74396476185361d826d6c6d91b5935663298d5891fb06b447e4ce583623392220c1b10881046e020811aa617036c9a8523d8c0648f27e8c0d126153f0e075806c9d933f0c7e8426d84da3b22900c60b2401113e06b844e90b7047c42d53578c864d5a7d2c6d11f492e2e03d8b8a831f0cec0c7473780ae1cda939c1b324e548c63219230a44f1604913446981d211a251ac0d5146944b6157912ca6eb07042d148858cb22212664c0d51991213e06f884e90931204424484782a2211a420c03310814d7e0ff935ea68711e49a1533f838e4cfa990c1c726414cd60739334a62300ec98852d78b124b5a9b8c1bd0279) (ReplayFast.packedGroup 6 0x4d6aad9d15f1d8532b607a8cacab6349f465a55af809e1772ad6c6570bbd463e05e82d09323463c4c8826f0e7528d601f8a34ab5707dc13355a9a20a005aad3c219123d56966fc952eab47195c2d98d7f2ac556860e29156ab3f0ddc017559d8cae55a277ecb7d0a4a2e32705c5890b06195c2f286910d26442c07a84b5018e549a6fcce0b1e4237e40a58efcab37088c6305599825a003c3ff4f5f81f604b2705d5971c1605447af5597828a051c70e517f856a09a26a2c70722fe3512acac62304ad564e01680290e12455c8ce80c72b234bdc00b558f870610e2ac6c4c10a85562e18d8317039204f2a48cafd067a5242ac0d4b12aa15246a458c4d18423194642864d292152c6ab794b0a8ef198c31253ad867a51f22a5d29b25d6152c1984d47857208b2592d4770ad9024eac093ad1a8e2c9432b85e50b0601ec0258211217e559c5f4817109a24fe40ce809303cd561e15e8680aa83124c1ed53ad9a8e550459292ff0cae5604ac385890126177435f8cdf27594fe60b6819d037a043a9d6c6b10d6e11ac9d684af01924fe2ac3d58700965604aa08b2525fe360c05180e72b1349f434a5587964a524aac2c0c906b9560e36291e8ab032c94ab6c657196d55ae19b834906cd558e2d9865711da18fc0fb956a9a8f2c9432b8d46aabf0cdc926555185b648caaa6c3392499219e4338314aa832c94a23c657042a17929a4ccdf250a1a525f4c58309a205c45f48cbda93215b25f4c5832a4615a421d817121f12f7e0b78568973f1a6caaf8692964b55b432b92ef009a01ec5928cbc96cf16c432b92ef0dca42fcab384cd0d861c54aa8869a964b558c135887f2ada16c432b92ef009a01ec28b85450b0e0ed41d384e5230e02e405e80e70d2a1a6c33186730e2a5194a47815b269200bcab381710d86370436586e5164a511c5b38bdf0d4a2fa25b3cb9f067233ecaa6889504a64a6c5b34b25a25221c484e8cfb287a55045925563aada195c977804d00f6558c65eccbd042254f26c0d56705d132f66c0956d0b62195c977804d06ea0efcac085892aa247d465e80c9055a55d2ac0d0170cae55b4977807b10fe16c41ba90bf009a559c17486950d3619e438a83232aff55bc1ec557595ce0f62ab1d56d0b62195c026807b0a2e15141da83a709ca405c43f918701ce1a5434d86630e2a559c3618dc10d962bf48948871213a33ec55d5349805207e48ab93492ac655d2abec6e72aba1b0aaabc657042a4bba58dcb1b2aad55ee1a48b0aaaf30b6cab790be96cf49345b3557786ea559a7fdc65704ce55ac4764e419c8238947fd8ff0aaeb130ca915573863655c608486c2aadb013480b956d01ce028c16883a501920f6aab7c6e9273155b680b887f009a01ec32b86950d361c74ab6837708be124492492790bbe42fc0b8948eaadb195c80b887f0d2a0134ab482110bb255ac93e80a3074a4a12ab5c63f0cee0982ab4d1c70bbd559e16e82df005d55961d3954aaabb0b84aae487f809a21faaa3c99529013906aa38e40aac7166c2618baeaac3424483e8729211d557e24584b4aabb0b8c017555b891212d280bc2152a75391e8288e5f047640c271bce47202e091c71b4e47847a08fc7235559857608b2a42d485180d428636690a097f3412483e832b1f792ebe2cd85830ada05bc2d1849709121a52395c72b0e621b545d7834917f14c8e3669322aa5354a4447555796f60d4459755558b6a177aa40d48118c9554e0b8856caaa3005c8da8a0b0339553e1a483370e5e4a74199554da6a22e7aaa5d22305d60b74017554989b64c9425c8c6eaa8f090411a8e2eaa8b0d1419b938a933327544cc504d9caa413411d9026aa871ba426682e30d855506396953f86a22dca67dccfb0e5954f62c3909909d54e262c69388aa770bb417582db064533ee9d78cfaaa7302748f7535186920cdc9a88332961f0d24587553797e254d65e78525176d54ce1a49094aa63315c2c78c5aaa5f27dc2c789f49c8340447fd8e4096432db41a88b2096370d341a48b1aaa4b160c0b7856c973f54945cf552d8f92225a592cb230d4a2c92a95c2e3062d4e869d09011047e3902a94c1c10339342e2c48d0aaa4f455c0cd55258d4a2e5aa91c5830acd54860f3819aaa3f16cc32a8d64aa3b533c6c285830871546e16a951984464432220c1ef0881545e2688568a74308f41238e2ea7134e2496f4bd78f661e724ccc99917ad27564ea851b13aa14a44e449d59796148c4e3499997be14744ea499593321494294899493332b1c295899895bf4e84606852b13e5266e56f851b0a52266a56fcadf0a462662576c39129952b9e3728600934f2b9c576851d134d5456128862aaa271acc274462b882618aaa88c37507b9189e2d58626a5871b5c96151178b1e445aa87c6e70c012f6625d84b917b1445e25e9116aa1b0e1c91e55078726541aa6bd4d7264920be41787aaaa170c8c17355099af2202a352c6d70b1e12f4352872aaa0f0e446024bfd87260e445fe550593fe148c63a550387a21512a80cb490ae62d52a7fc5751895429e2ba90a6a9fb1af42629456a9f71b9436193478b764d1a12cc65907520962a7cd445005d4b0e410909d097a163c27c872f023e4b0aa7bc52313d953d63699404a9e70e8c27754f1809e0f04a77c02d0435226e36b812526de226c27c53498dca))) (q (ReplayFast.packedGroup 6 0x3140a05649911e591e0de819cab6f0414adb5645891a0df41f0561d8ca25872b21c6030bdd59062198d18ac7f0aec118563d839205023a4c74925f1127e23c849e870b1af42b4856d070a52623c4c7090b063612270c78909c158ee2478438a7a70cfc9e949a79336269ab1cc59502ce470441b563797420d445ad56358b0a11d2b19c5b90c014f2e9e586750c7122664158898ac6310dc2b3562f895a1964698921f25ae02741d6829303ee00ba893c709224d47a6362857d067e47a2b16c04f2b3d44868908552ac1f146cb078d38ac5715347d44d5b837601f40798d5aabc7453c11754bd806a03f40c080d702ce578c030535fa6be0f84a5e802d060e08bab14c1b709ea3d7ab13c07f0566032ab12c3fd160d588e07e81a702cd58860d6844e8ee700d43b9561f89b20e5a77bc15102963bdab0ec5b30c754d2e2bf934aac371d5403044bf81f612fc27c56198c6a10eab0bc2d505e958561d792caa1ef43dc9965613828e051470f561185aa0d1417a560f90e6498c962560d8cae582e1d79224ac13460413456078bfa5562ae3c1452c0d50662c195c6a733193c9cc4d0b813a342a313c6430c4d09662c28258a81b5034a0c53a98c6a4ea2a8bc733110948b6321922c9aa719746a94b8b839a2e2a913c653244d47462c19516841f197c1074d938afe364a39ac7090e0e1cd4ad44877829221da897c05523a121860d3912e88df01d4430446d88de1c7c236560783523d7ab02c3e90072018289fc047227d504e3639412ac07056c0ce56018aea1e42affc209244557f610485d69a5b34b437847998aee12ec08984dd0f32063aafdc2b1221d4ace95986908e9b1d3437a55f9809a066aafbc07b010211caafac07d010215b2af9c137063557c6aae956eabdf0c0c361552180fa01ec05b80bf2a4157b633d8694abd71acc35a810eabd3038c05147618b6a0e9c2ee40d381a61d82687c5831a1d50262b99408abcf05440a28e02916722cc2958936abcb1afc3588318abc747043a855e18bf61b0aaefc4bb09bd26a61a489a8a74b07341ae4d0faa4615b468781c70195165e24284b48127024c2cb8215274955961dd9564841f16dc10785deabbb4dec30095cd8ce619ec1344ced817633b2ad3c1bb22ad55e61719156aa8f510c64253a58cae0a442ef93a50b66520aa55c6e92955520e1488293059a09a2656c2191b01165e65686570b2e145ca4192ff25de013caa3821109d63bcc84c55478b2e520432b948325de024c656859725fe16c4108804f28ea54dc36695dd074a5734ad382671dfa11c41a484b122b6068c0e8956b0fc64274396866315ce51d4108954715be079c12980bf018a08ac39d9578abbb195c97792ff009e576e1ea83beabaf0b6c6e15483abb6165ca408597195a024ca9b9483102e21cc43e929b0fda577440b887d0fda21cc94d86570b663bf41a4956b0c4a0744331819f0c76056caeb55ddabba0744ab58efcabbb067c0ad9547290e2b7c5c695d984a635a295fc3090d853be633b95c10d2d37ce129827693233be470c92bf1be5186639e89910c315196128815b06652d9e32685792835165e2cb8cad0126195c77981a1034606ecae495d907765594aed82112a7a150c906927f2b9a51945b355db995a572404995db0345576627786bd2bb1576e93f83daabb3572427785e32b97131c85f55c9874e555626284eea9232e642ba8b84971319343238b88a73319cc31d4d57a31e1a525e3c64d0c8e2f1a5d7c6e52731165eaec8cad0126195c5d7859708e611d424295c88b2f2ebcaec8597195a024c32b85dd0bca355c2da85b704325774a4895c70ada01f40174bafabb232b404986572aaa0ee4ab48211175e569e32b95df231e5722aaac6572b4e5552a48d49117e15556aaa95caabb35764ae6c5b30cae4bbc33995630c761184ae24ff998ca15e46264597812632b4ae695db2b3a086410895df0cae165c5d7c471096206840d181bb03cd165e32b8d57012632b4ae695db2b3a086410895df1de606840d181bb0b2e442c97f927f03ce2194ac445978376455c7fc858d175e4c8c2cb866310ca1a52aefc6572bbe50a4ae455df9afe16d4aee4ff9a2ae42fc267952284db09b481f8ed704ea3fe2aeec43f0876571c87c55dbab9a195c2d995d925fe19cc34a88ed08ae35faacfc0812b3d57662d986570bbe362cab15429895250a2ae9c7092ba5575e1288d68951f0d341a48a8eabab0d2419855d3aaba48ca6a2cd450e49574624485a2ab9b32b404991a92b99573e05b80c105a1573694881a2ab97177c2f286bf294e0efaae4d5c90b6a0e942ee55c981024ba4ae390bf1a81571e0b881a0ab8b2b9c3b4551782e2545aae1c2ab04c948ce2649232a31f03248c755c185560ac431d55bf8b66195c97786732b7b43ac31d55bb85560982adac253065d32b665685890e3a195cada8b9f01e61a6aadaccad01e246a40f355a3809201aa656c657195a1624ad195bb0432161c38e95b52b71568eadd85890b0e568aaddccad0b121c7432b92ef26b656e2a5ac0b9296956e65cf927d0d2556de0e1813ca3d7195c8f55483a9061494705c60b183932b62c485870e3a382c10c8cad2b6b247c97f4cadab6a32b432b95b6aa4f0b7ca9355b7ab621a428d4c0c52351382e2c385892b6a1c74049865725de56c470555b5ab46) (q (ReplayFast.packedGroup 6 0x3c64780832b00ca3afc6f6823f05fe3c12460c0c1017e01ec03e81131e020cac1ae8ebe914f060c4898f57018202dc00d890f114e044c0ea80651bda1844123891d2d9a3c5a45fc0c1017e0d5c7888f0a9147060c48988b711863d5c7b48ebb1146230446383370a52231445f88cfa136447484b48c59eae231c38482db0306184430a860b119e2314468865723963704912939f096e0e1c3bb881e9187230c75d890b11d65acc8e5892b04a6238a45bc8d3116e23ae47d8182916f22dc46988eb03062504795891303061844040807d12a6247445a897302be075420e8fa291d701fc9cc894291a75acc45b91cb12a2233447588d31236094c4b848d3927e22f6040807b00fe01f40438ed91d4e10740af892086c312b41b048b78cb2060c040807b126e11c42368585070e22f41d588d31bf63a6c0c1807f0c0622dc9cc89690c86244c7b486c511921e9c40990d504120bac16d8f2691a7020403d893708da19642388585117a020403d846d122601f446683ff1d61232619f833b121522f600d83871226060c376807b004e01f4459854507863ac48e588c9118222f4463833911a6502249bc4ad126d3ac67588f0e926f060c30a89369ed301ec2b891db1ed2068c46651db80f601f47ab819b128f23342bd89469ed315dc4a84971830601fc4b496b3273225c2795c611119d22de45b852912953a6e4518529118d37ee45a8529129137de2c283b52bed37ae1d7936499cb24fc2ba89509283060c3088940928725c40c149298fca1ed43bbc9430eee2b52489c0bf016e079a47dc61112510f1638987ed2ad5060e0c1896e82fb01ec03f817c86c3020403d83ab08d9079632c93ea8307030c0138023003600940c1928729a20f820c1c0b7030602fc0f3807b00fa066a0c1c3610186009c1ec81830dbe0b6c19096cf063214243814183818202fc012822b0306006c1b080b700d2079403d807d1ed23774466418380360d8405b8069017e0794061802707b20f14a5480c1017e0d5c012822b004604ec3b585031ed2020403d807d1bee37ac6f68ddb1bd237ec6fa847f01a2060c02a80ff19c923de11f82471e550f1605f80b703ca476a1b0c3d10dbe030c06080250ed6100c68b83610e3a1bfc190822b2a42030405f835700f602dc0f3807d119a3afc1e288fb11ed0f16040807b08da02fc011813d1d3647841e28913114e47fc486436187a21dac20386df06c23682793c0c1017e0d7403d807d1e4e3afa1b0c36101820094190822b017e030c040807d0b4615ac8fb8e369ed308fc7b4436186420d8406080b7267236128fbd1f712993c9e47d96c6904709cc1378f2689fb208c27e51d38caa327a8d8c6612175428e129966e9f2f051c79f4f1186925b12781d0a31e053ade75b8f9703123c427b4c0bf016e077c03d807d23a6030405f83572362230c46088bf11460d147b481471e5d3fbe11f8247048a3fbab68c25312455b3e06080bf06b9473e03d807f239d474e8e98f0503023ae60c48eb8ad9b472c16856cb9d02172c74656c99c6208e471356c792165b161a688f6ad87020403f8b089a8319746a056c18cba1772982c65b1b09354e2c283b5260a354ab5fc6450afa1ed2b5eca430af62e32af3c02b099e3464af38566ad77183c9f656b9973215dc52156b794aa15dc5f056b58afa290aa7fd4ff19055ace03f808116fd5ac61c9922ca993192c13e94c90ba942b685685d2ad5f16346a556ad81f606dc09650e38ac6438a42bc74b10ad5aae8fe9310ad53119468a56a7836a3d7ab52c5a91f355a8e0788292ad43036cb0254cb8c86532ab4fc6d31a595a762928c5ead3714a4500569989661a6ab4bc6e7063d5a5632a85b90c75531636d94c4ad2758fc9b08692a7a30cdc1a2909706ca09449e85691868a5a3e19b90c0ad1b104c689568b84164bc2b44c5030ed15a1e1c1856125d137ce19c8df2922b007c48a5685867a0d92b41c2dd05cd5a0632f85de83c303ac0f044e98b0a0ed427455f1abe200baafdc4972bf559fe1a886d3238b182c80c91c5102d59f61c685792c2f192430791e6a55f125c2478d12a033088cb0b4fff8b12160c61f4ff59fea4abc7144ff59fea08ec11b8ffe9feb3fd41209018acf7130cb204e0f8e12383aa33c0fb0352519aaf4c0452bd159d6ac88377002d4fb69f68525286159ae1a882d5065d4e662dc93989d5359d4b358ea8acf319742f2536589824d92b3bc6731a2559d60c58ea89d4b062c0c08ea496572ddc1a88b2aace70adc1345671890e0f7ab37d097068a44f2b36c58509e13e861c7932c9e431f2441182f70d5613ea760c6c90af61ed2756cead031206047604ead9d5a062c7d04f059e0a3a0a78ec9bb1e2700840344f0f9d263c3c0c18f209e1b3c340c18f1c9e0b3c140c18f129d533af40c08ea8acd706247ce4fa7831606247d35669806e0182702ce0502ae052c7bd5667846208b4183914eaccb009c1e056638066022201ec033007a38a2b30c0ff0259597e8c08260acbb123c2b19276823b1dd408e565b891e49da9a2c3fd268959660198060a8c71214a315655803a5952198c2d50661579e0e381749def072c0a04df19dee579c6f8565780ee01d4753565580560f02b29c7f30ec533de0778cf6aca3197c2ee41b981d606e2b27c0df03b159360fe82b30455592e36f86e10462) (ReplayFast.packedGroup 6 0x46e46db812b09e6003c95f8cc71d3156662239487a90e0182002c1b500aa111c0018005006e04ac74091d5231217f474c92bf88fa0aa48f2513f85c6042495f4fef87c63fbc4278e949fdf0df41f18517088e126466984111f7e129423e84431d3249248698fef0ac23a04023913f285e559c2fc513f99a6143c89f82df0d85127e22384991d1e377424f4f27892a0c1c1588f2723fd49161589244ab2b035cabfc15700c155c61519594aa7f03bc036504d9d2e41341be83751d1a54fc748846d1bba0f9c4eb553fa09a03bc789504d892607fc73f954107b213cc28185111d2639eca9f8e830bfa3a6474b81832ae255ec8268e90aaf711f4abd5571860e0a5414e9570a09b3a5c0c1830701de0c94969904caaf706a402a844707e248742515571a3fe3a1aa9fce97047208f474087671d0d521e1fa8e96a90b053474954638ff2213a183c3071e033a0c7809191a322376a223c0db01be111a95dce83232308fc74b4dcd847e3a0a3c5c3372cdd12be2dc86350c01111e73f81ff1bb510f67a78e8a860f0c1c73d80b9018a10f46ed8065003e3e8c115443d860e39ec0628e8929020c148b14307888e10f46ed830728c63a64a4081f52c0d111e05c80c50456007c0fa80652902376a21ec43d0172089c08f8e9725763a1c12191911d0110f605c80c5088d0c1e74b8ddb034a03146699485048a091c74a8e811d123a1c8b19161060a0bfc17d82ef060e39ec745843d1cfe06ec88d8e7d1b9a09fc3c593991d0a1df419591c124e605ac3948e8f0a8e12bc74c5485839607340e08e7b087a39faa40ce81048a3a5aa31d463029639ec0e48e8b03963b22a31ce7f037e3a2c0e08ec8887b376c21e8e99048a518c740443d9bb6035c745843d1cfa071c7645463818a17f48b0443d9bb610f40fa9462887b03fca408ddb087a11f42408e911d1e518c1be81a5018e03140c18ddb19a6458c177919f1d1a013c86683fd2b3e55742fb957e887b03fc03a81a5018a10f2a40cddb05460a747428e8721d6518e1228e80a85f12541f052e385360aa47438e9901ea122c96952bb81da0ab411680651cf63a5c02380492d96525c0ff80ed00da101c73f8e93029a27fa94fc0f1068d437618786c306f6042484c84d28b4b11e41b7842483ff3a5c78080eb03fe3a540e081830926032c15d92d300da101434a41ff83fe1692864c4051e2643220ffcf0103fe581a2d2ce991e0216943948e8a9e033a0c74b8f0f1e023a1a2d2ce8905720bfc94f90dc85670acc7428077055a3a1c15d8e9900aa0a5406480c501c211f43b792a90fc2470433886230e523a3c74a85a50a8e158c73e8dcd065605aa008c00f00224aea56fc225233649c2334ce990906120474a8e8f0a063a4c9cc850307a24f14971876b0cd22b7c64b5409820e55c295ece9101de4ab66ed92a1848e3a5a943c0ed1d0e3a5c11e82431d063a2467a8e80a43b203440491d52b3147fe07680caa3ef05fc0ba51e183560a6c3ff51db80ee0a848f24f1188f211ec23e8e8f1d2a3a6404096452bf63c4474350c386fa430a88ece89060a3a0a6e2c37b1b89429e23e8e9883ff07d40ff82eaa09b3a04801c2431d0d3fd60768e871fdf090c74b4fbf81c2128a7d1c3051d113da61f187689e9f0bfc7444f35880201ba795c45728c53c9e0c18e969e3f158c8824f118bfa3a0c787c23d1d2d3c2674b8f018472058c7404ef58a223b263948e949d7749c495e8f1e9d5302440d14ea7a9025214a43852b13d93a6e4d08e2d8c9a279a4cbc649132d2fde2948c5e97573aa47844b2b97562fda464cb2b069a2322283c50709fe1b0a547ca8f15220d4454f4e259fb638640a78f5a9c47243ca9f8b269c4316a4b214e15829e05540ab8ef49c27035c90e4dfb8a261b0a6fbc6e90a292f7e2c18bde9bdf16242354ddd9bba3d3c2268e909bbb114c2228e8e9b6f052c0984cc7892a581c2fe802d07c12c5e01083da947711144d48623144b202c6bc84249353111424f4973835e28924b8c0db198d254e22d93c492a31b7c4a5c6732c6525264a19003204e08dc72a4943928608fc11c8e2492873fc41228e2e91d74d84b269398918f4e8482648c58e66231c46288eb0dfa140c29e455b838e156c8d54941935226aa49bcec9255a387a498c0e908ce556a495c239047e38aa494c33f066e290a490c9211f7e08fc7094921848a08e470a490f86920d3458945a18b42476406548f7a54223dc6fe823b1e6923de47b823d1bdd242e7fa890f1fde242c7fa890f1fde388a48ec22d063d244e2e58c0891c70d34abd48c5918e193c39988e309121bf429a88c50b3652d40e3967a921f3fd41218245047238b2485c23d1c4123ee5e2808714b123ae37086b3091243bc2d194b5038e5902471ce0f21dd234e5db833f066e28ea468c6491589233619e833f142523261a48b16918f1ccc32786910ce636e46db850f0df9231629a85a2918703b403748c181da01b245fcd7f0779156622e85592cb522e632290a6916f1304a1748a78d8a4302452c4b90a361372451c65d1bed060ea908913116e3da40c188c31146233445388bf0c2222d4b5991cb1172094c45248bf914e060c48988bf11923d5c36280b700f6006c03e81d5118223140328ddd0c2218543058247129224c44a5836b23964e7c49448c5922602dc03d801b00fa)))) (q (q (ReplayFast.packedGroup 6 0x438a112c5630b3902be31a96728023042c08685fe800f096c73d8007015e3a0c1788e8b0022376c177830706ae0abc11d8e86815f00446ed800705de00a49418f10802300442f3800705de096c73d802903fe39fc0d482251d160bc474180af04560f4420282b31d210896057801100460c1c1e792871d2e032c15782b91d0e04be11e8e82815f0074035401184b639ec07c802b00220f841ed84f3044a3a4420184051bb6431c09780b3015e04b48cc8f0e825f00ac00883db044a3a442028ddb04b63a5c73d8023060e08cc74a81b7025e033406c80cb1d0e0ab46e64233844a3a44008800704b639ec011830704663a1c65180f51d164b4c1788e82846700ac00883db044a3a4420292ac844b004412d8e7b004608cc11281a9036a39fc745912d255a3a1a112c02b00220f841128e950a06096c1198ddb218e111c2798e7b087a03e40978dd71d1e3bd495d4233805600441f082251d2a140c74983db07c613cc12d8e7b087a03e401181ff0802335c73f8e971d1a06a4abd812d1d321e1479387f91d0e3fbc24f4225888e00ac00883db07c60f84279825b1cf6015421e81b708f604bc6ed81ff19ae39fc90e884e825f00ac00883db07c60f84279825b1cf610f407c812f025a372487d80032c3504be015801107b6001c177825b044a04bc7414225805208ba008c00705de096c73d843d01f2007401480c9017a11dc249848d090e08cc74a8e8f1d223a0c0db8079088e0bc474580111b9204bc03492031bb6052c73f412f9cf6335c8c84011890e3a44223825b1cf6015423b84931d2a06dc21e848d1d1e01e43ff874f000e00ac279812509ea0f7474983ff080e3a34b028dda800f096c73d8055087a03e4015800708ee124c24684871d2a3a3c74881b700f2111c3b792150ff213cc27a8e9300220f741f183ff13523a32008c00709263a5412d8e7b08ee06dc2438e91088e10f42468e8f00f201543b787f9017a00741e780691bb64c2474b4007803a34140038e9100224ec46ed40119e22001c748802b1a0a0f6c1ec8023060e1ee407a92451ba619a2003c02b1a0a0f6c2f383d904b639ec21e844700223a542818e931bf6376c950812f218e0fcc743878321f6224c8c587551d06018400382249bf707fc826814d1cfd0046223802b1a0a0f6c2f383d9099a13cc12d8e7b087a03e466981b708f6485403a80111cfa3a0c08585fe9a0b34146ed8dfb1d06224c788d2a11d0d3c3e20183fd218e3a5c9798e8c9deb096c0148cd308fa11ec74c8e95216255bc1718f1f2d0e043a449c029060e1ee415688929bf74644682cd050f0a1fe41f1802303fe101420084071cfe3a447468e93093e3fbc74387b91e4e429a682c25b1cf634140db81a91d2a39fc0ff8ddb1bf604be12d8e7b01f213cc28190c7025d37ee18385a29a0b37ec745825b1cf603e40158023026604ac2798cd707c2376c863814b080639fc74b912d1a0937ee12d8e7b01f200ac0da925d025613cc1f08cd71bb6431c0a584031cfe3a4474b8f110f72341611f8e830bfa1a5266bc1ff080e521473f47b984b639ec02a843d01f200ac66b82b1055a0abc1558e991d063a2c74281b500ee1ee48f284471d2237ec2018e970bd21a648c584050f06376c8638d049bf70f641ed84f30bce49748cd869899af096c73d843d01f2008c18380cb19fa47fc06680f11d22376c73f814b035204ac89790fb00061d54a4348939aa2590c74c47b9a3aa48bc09988930d31096e12d87b91d0e0ab47418f0923211ee612d80c90212041c015802919a63c3c74185ff07c204dc117451384763a0a220ce830a263a5a12dc25b1d1645f4744425b84b6125412d8109020e334c2fc84408a270c1c11e823f1d0e47fc6ed44418056096c77a825b0f72041473e96331d0600ac08381091bf6335c8e180f90052334c74a84411d1e49cc1958e8504d218cc3618513285d110673e844121e34ba421d85810ad1110602b86170c6a11047424dfb99a63bd474a847f1d1e50bc8c48dfa9deb1444a174cd784b61ee40828e7d036258cc741805700ea0424083843d00460c1c66987db08ee032c77a8e9519ae11e474785110bf2591266bc25b020a39f40d88075087a58cc74180570f721f6c011830708ee032c77a8e951d22335c0778e870476376a77ac47b1d2203d495e8e868f73008c18380cd088e032c2458e9084b7008c1838e9904b6033422380cb1d221224764425b9d32096c77a8ec90056333a12dc30704b61b94373814084b73a640828e7d036258cc741805700ea0424083843d01f200ac0148cd30d8616e41348e8503de0cac3dc825b0c463a3c88487db238605ac2a390f11d91442608381050056008c1838477090611f421d8e951d22129c88489ba8f7301d421e80f90f7247cc8e192a902d612042a391051d1d58ce7d196328bff17dc2ff86c2aadf00ac01490b10bfa18c4171956f285d58ce014822a887b58cc14a8029045658ccb2d8e99055210f2b2dd633052a00a4b21c5fd045957862fa95e0ac673a0c1528e8b052a0c1c1ae5189892218c48bc4cc39bb60fcc9568e871d2e111c66196691d0208fc8c48e82998711ec2238cc2ab3311ec4b852bf860e04f2512c47d09323a3c6ee849f0c460dbc51252a7835a4a9a6a8c47d09023a446a88e8e800b06d402a844702960014acc874f2416) (q (ReplayFast.packedGroup 6 0x1aa458b4cd3869a4eb258bc7c50d96049417b8351171912fe37286e716a2341440b8873108a498c6698b5b162e2a6432587df169212fc6a8c51b19851f7e35a86b3259e154e17583872bf912fe3738b4119a62d6c6828b171532205c4388821213a21cc3728b5102fe1b2c35a84bf199a354225fcb490972146c418926316aa54042c791252826154c96f9147097e0ce419e87de9aa32a6432594dd16bd2c5e3738cd316b6341440b88731062498c3728b510d9637745a4851b19862d0458b8b5f27da438459b838728052c5e3738b490caa2c5c6a8949f16a9354632a86e70dca2d445a484b9162e35446854ddd8d6637741c392ce9bbb1b9c3598ddd19a62d6c682881710e64a6c42286cb21c22d7c6fd92ce9c270d0c8504dfb8dce0ea45a0932d0d521b9c593939904a22c4c48790949bbb1b9c6698b5b1a0a205c439929b0dca2d4436f86cb0d662c9c6ed838721c22d7c9cc82511626243c6b48e6902b616342c7934b16a9376e2c3947299a71b7c66980929baf150c2754cd39a0a205c43992630dce1b945a886b10d664e7c5a08cd316920ebc9674d058dce1b7c3588d050c222d6cb0a80929b9b161c2758409259d341637386e516a21ac45a4851b1a7221cc9318cd3168234146c1c61116b535465aa950108264efa682c6df19af4e7c0494cd38972146c362857909b60e1c1c98b5b0bba190432f91dd19a32a6419c8b12999b194c58bc6e50d6659046a5816f162d220e441819a998712e41c9857909b52c5e95785a2944b183c2eb49418752150a49ac33d2825224e8ad888b82c61a6a431c01d291d1e562198cba8ebf084c1754669813e02ec074911304c517a6544857b18c9144e017909907464b3a280d47f18c9127e074809e88831984a9c43078d7e1ac418b42f9857a445205ac941069a0d444db400988f60354225854d02ce1e548e180b50ebe108c004808a85671c740d1425588b6360c01093c8825f037c666406788da1984882858108e9001e3298d12800b04bc05e80bb016e110417c8e7f000e04bc05b80671bb60c1c1598e8b05364b8c7438e91000a095217cc12f01e217a47434007800e04bc05e80bb016e110409780671bb60be4740850100ce376c23d847d1d2a3a642fe849e85f307d409780bb00ce376c1168f11025e02ec1838d510bfa3a62003c00711263a0c159cf4f00ce376c8b29480806f0acc9bd400780ce376c95d80371d0e001c12ac0671bb649eca404037800e019c6ed8241047600dc74081f51d0500de09780bb00ce376c11d822b1d05001e745812f00ce376c00388931d060be403b80791d0a3a3c0fe80371d1a58b474082550a033a4407a850084ab001c03b8e8503fa01e4747962d1d02019c6ed82550a030904743403785f2003c00182ef006e39ec0da812f019a019c6ed85e91d0e03d40788e911cfe0fa40a5918d00c10be617780371cf606d409780cd00ce376c02987ff23ca1e748ea82f904aa3c4217cc0371cf606d409780671bb6001c1838e9105f203d473f8e8710c60d8c73e91f71c2510f60fa8dc484ab04bc0338ddb01e2095201bc12f00ce376c334851301e239fc01b8157111500de7808fa30a2619a409780671bb600dc741843d0dca140201bc12f0a2603c473f86690a223a540d680f51d2211ec2848e9300ce376c1f98037019a014c5128cc307a22cdc49a8b1699872d744b08b1784421ffa512c12f0a2603d474886690a123a4c2888e9500ce179c6614501825e19a405d8cd30a1a215201bc12f0a2619a40338ddb19a6224c741843d0dca00dc7498501229e4a0c449911c806f19a409780671bb6144c4498e83087a1b943a780f11cfe03d474880cd016e001c66983f302ae00dcb028e811d1a49ec0fa830f1b89224e033919091171424749451380ce376c7438513000e0c1c7d1813a825f04bc2f4c067255916761ba802e88930b946e2412f9d0e04bc74b444785564a9215dd64d24f60a4212ac0051cfd04be0c180671bb60c1c097823f048a3a0c7408e8925a633d47458e9909263b220ffd14f045904be0c1830705620952033ce9700ce3a647938e870b3a0aec74b80671d323c9c74381ff0176458409742bb9d2e019c74c8f271d0e17f409741ff80ce3a647938e87092a3a5c0c1830701960aec09740679d2e060c00381ff0bce17a474191a31d0a1124748844708fa222c740804703ea458401780bb06da0dd41be80671d1a3a3c1f18a3a91173fd474b81ff0bce112474885e91d06468c7428183060e019c1f184011d1a289424692d32005019e0348067162d112607790c883ff3a5c44580bd090e12347488e8f11263a1c0ff83cf0ece01bc746846d2196525cb6583e7180107fe44584871d22224c0ff84931d2a12347478cd108921c7c32d86570cb2193c0d18af9191a31246498a850682082c2d58ddd2991112633186910e3a068c2388bed150a3124394833f0afa112486048939116121c9f3488b9d2e060c0038cd311163a1c11e82431d063a04744804703ea00bc1bf838105ca17fc361822f0dd24d7a445ce9703060c1c07692d31e123a0a3dcc0ef111519a600392be8b3b090c740449f860e124c78882ad248610f69b080f11cfe03d474880059d120bbc18282ff1cf600147454037806e565473f824101e23a1a1abc5b30bc50ace32a829284b703d49224233891e) (ReplayFast.packedGroup 6 0x49ce3e482f4a4bb184c36e85a9044617ba80cc6db2031495632b9698a48b044c27052438b0e4d9246dc8db082148d635482f4a0870b548214d3b8d9234ea417c57702be20ba90ec1d52ad548562bc94069a9f1b246a752118d8a4e12901c7ed29a947fe6c98f2b1a6547de2d494c49e9b0ef47a651eda4a255aa8eed2952ad5466e292967ca3331c242619421120d219e433813aa32b190c3258ac08b5f16bc9084d0f835a06ac3a645999a1e10d4065859917bd42ae1a080870afa42ac13e4c098d8e1b2460451918b7216f4134518d8b66024c8c4c3ab2595146628c8c0713da148462b517d80ee48d28b2c31906360ae40ff51478ae25332892c35920b544767e28f67029638ba88bd00d0656406a1afc1c506bd44561908cdaa2130b6cac051018992352a871c83b2989436601f83972ca6022a865c5a70d4247b431d50c98f2a1af4b20462b8d5218aa863c3070c01429e0e585a2a147161c0d1509585b61b0a826c57923f540f60d481d899f31a2467c500382a6593a7fbc15311bd3fd60a894bc9fdf1afc17182e115db486c96546698c862bb21abc5b30f2a19741ab922703ee012c141866894730eacb3c4a0f9472284419b8a0e94730cf419c8a389f470d0419f8aba9f270d0419d8aae9e9f398c2258e609e4f339c1ec4f1f81764362788c029005a52346a083c29e1f01345d84f0988ea1604974846c9e0311fc2ca4ef587da588490995949d93054cb27919511bd1dce07e87729d33012c0d04857a032215ca624e9785b63a56aeb94f89d2734d4b284d49867635240c74e9199ce0f726bdc71f2aca35ec1754e8f89a2133c85f4e8daace56443614b23961e2c8a745c64d0c922bc2744c65325b53a1e016826104ce0adc99d4e858b821e52741c029003a086a740c04700d539fe19d8d22895f441425793989c771614a664c458c92190c622492b925640f480582371cf124ae4958e3b048a3fda73ec64f21a659da6c6c7071b19326e33b8c9a9cf70e4c99645e18b62178273ac6530ce612b40f28e258e3a11d2702c1d506ce1fb42be87129bf7075492a4dd78d4615ec69d4d7185b616c4ac0949494830cfc19b8a409a9f15ec0898d3a962f4cc458b852918ad3336b4d8c60996f02042479100962f4cc463d41e183760782452c8a51409253606b919e914b537c4f646cb9ce239d43948e5a8c43381471245fb898213a22f1c3bb2a9516b616f8d6689f30d0432680870afa4f6226ec3a92cd912fe32f85e2866b198cb0e412382461b9436f86b3066a161c35984eb07fe4b3a19ac5871bad0bc63ba8118824712fc26e8dfb097e1374365851b097234e4438909d1042048c89a84f906a239f2091c4dd0a3634e443888210d661b9c37284bf0b5a1b7c2c691d117be050c0918351066a17ec31082f11f49188629f89bd024a3daa19ac58d02461ca425f83510dca16b48e886e70d662f7c0a184dd0a361b7c29f89bd024a3e4a091c5ad0b061acc2b4815b0ace137428d8d3910e21f1425f8123114a1ac48508663066a188410e8e7d05e51886ae283cb079e4e7c5c2843b0af219449ce960e866b146c85086631a7221cc94d84b90d8a1b2c16a8d0525d60cd412886212c3a280a452cba11a0a27fa2d6c4dd02461b9437385ad18be31fc9f0858f2c6e4e422d6d55709ba12fc2d688a515de163c6d68aa6914b1b9425f85ad1a9e137436f88a519ae5002452cd390d8a1ac4b0783870bba19048ee83391ae22e622d6c4dd097e1b9428d8d4e89bb1b9426e8c7917b612fc2d68aeb067a0b1c8518b908b5b1b94091955718e91376372812318ea19449ad8cb709ba555c57544dd82461b9463a8651097e2f6c1a6894d0dbe1b2c19e949b28fa16343f3926b042244a4a3a939f243659dc8e890d282530ff434841238d96048c43986110de1049e17b84f52269048e25f817f0d8a1b94365929b24c62c5c73d8ccd05aa0d44091851b0972341469c91ad2722428497588710252049c2c785ab0b5a1f1417a82a709ba1c44452960f072a045c3b887b30206095c0b3833489bb59ac92682570202059a091c4bf199a1b9473d929b09ba1b9425f835105aa05fca6f89f5235a4e4485081230242120cb1c924d066e2f6a26ec35105aa498c2b984bb29be27d469c84dd235a21f40a287ed2ad62f6a666c6e5097e2c5c73d92631cfe2e446a88aa70972160c8ec86e529be34e44388821097e1b2c3598b85137a02746668125174a13e4b5d858d28322df42b38bdf085610bcb174e7f8dca2e4437294df1a7212fc73f858f173139fe25c887110421b2c27c8e7d824a26f273dcc571bf72e344f68d0586a20b54092852323592c5e94d84bf0dca2c5c6828c311a9e33346318b8d1bbb094c16a835106720cba6a7cc5718b653dc3658d3910e2208488b89ec9a0b2c5c94d84bf0d66341428d8dfb282615c46ee8b851a9e50026eecd05162e37eca0985710a364a6c25f86cb0d621acc73d8ccd1bba353eaa6835102b6353c9c84e7b8ae62e64b35835104a2094c85094110cc6373a6fdc51b1a7212fc19c8d71170a1b2c5cc8ccd1bbb53845d24d7190e2208436591171379341658b84bf0dca30ec68283391721341694d86e5282615cc6378ccd18f22e44129966a962f184432586e5162e315c2bc839329be35c258bc81710e2192c93184bf0d9635444f6820b215e))) (q (ReplayFast.packedGroup 6 0x1b1c7cd5707809e4262b82c5711b19308e3058c22ae071304a7d5701821e4edc01756ff94c615f45ff56fd89de5b3426384c50426083401756fbacaa3712b7cc1bd028137962c38d7309d6131cad34de19bc2379422284531bc5569ead381a0a943161c6b984eb09e2131c26283c129420134ad3558d89de5634b3e56f7841a4262a50d4a107814ef69de87d2911f51c44475507ab6e5922550d50716d20cf45505471838a51c23d8c6c129b509261059363058e21343d88248adeb08246d34e05867e07541b54a4b867e3812466c8cd14960d0455848d18c962342b79c57b14c55bc667f856a9ab702746d492d71a16356c0d04555813a342c0d084130aa95bbe3258643159d5bb6330809d05215bae3699280aa0f0ce419b8ab0a967182ca594c27981e541c6135631abae58c401753ab884e1b0a73dce7b2756330ab74c2510669449e32991268d2f193c34b55a7ab4e068aa87c09d2d960b3416785891b52068475b84a9088210b421593eb0052569aa04c2272a1d3d3ea04813c9bc33d3c6f056e7897234eab72c2150cbe3e1ab71c6492c015b868758692ad9b5b3417556df85d61b0496756dd85d61b0427556db84763db2890c33b22415b6632a863a84430b54110834f05e95b5e2be9280adab181c9734fc18a3a4b126b5c57f1ad53dd63f693ac9e773dd479d492192423f0470f82371f915b4e2a38166ad9b1b0427756cb813a5aa633082928e93146c3a4857b2d5143de32485a921ed5b1e0d681d8a14b429496754dd8c865372b62ce890d7a352ab54c51b2589326619c833b144530a6b548c990c2630a2b54c60d0c0e309ab4dc04f1a055a6631c863f056e597a983c65d076a16149834d99875e14e437e871b0e3a3662b43c2230c1a38e2124c607049159f62c384f09a871ac435985391a85563e2db81f50bbd47161a291c49e07112c41e4037806e0a2a751cea31e054e1e53d858f14f13ade03e93869d473adc0c581811d451f0610587c11be53abe03980791d5d15862b0848f2b1d59ee36386c918d54a3e23c844b093a4a3c04655f18dda2292a55d09909dd2c5ea5595f0914b2c5c4525679897a2f321ccc4d900820e62990c17f264159de38486c32baf1344267802e87070e0caeb40118796004401755398d7a54e28b0c04700ca02ec8b085fd008e019407781630d2959ce58b8988acdf283c3da5665869a0cfc43748758076062443a566388fa128ab30c1ef053e095ab2dc6550b82097c31d4f979f2e3932940c6c5250158662489618acb31344087536da1ca2b9a61ac07f26d921b603a886c9807300c61a8391189d595e84d909f275d208e4118004abdf5574af756539a5e0bb294bd297033559460cd81a30b065682b25d14506b14a5e94b8764ac8751b461042178cbe085c107921aac671ad435f8600aa3b11c4999846a96075474629864d16055476325864915b93e86325864915a9181630285a91f41546e128833299730d1465c951a9f3f54747cf951aa9971b1ca65562f838e46aa8a4c345229158a65948649163d450e53185771829063e8a1818eac47557401785c12471586e00d9664ac0b1b3c30586f0abfb0d24aea416981aa05a2af3c49108712986294852b14c137a60a68de8abab0d9cacbd295102d085e10b85dcab03097431e557b8d7e1af4ab9c137021d55be33f8d12842f34d410b85e4a93b083ca4e51218af6057c25d9121066144ee1a6913a9203555448040d38312034aaaac34906a2289a0b4c44b08f205a2aa6c34510dd54e60879346aa3b0d1419854f9a9e60d24b5e54f7a13a45327b0cf232c263d82a79cbcf0af62952a70c5291861537e4ff86431405532662f864318c52f4e5e9866517a947768ee8d38a72b4e545f754c583aa290aa5ecf3f1fa605147bc42a58c6e1b0a150c2a505424032a58cbef150e0754501549f86924e42a43c6b50d761b04b0454858d7e1ad435d86c123025772a40c10b02f513de25e858f09ed51fe1a89134997f069c65f51ff8afe47fa90ac649242916be36a85ae9feb069c7fa4ef580723bd26dbc1a91b6d51f621795e6a8f31b8cb254df38c8e37ca710c6cf1c414f2e32793ca97d300a45f440d38362034a8bac23b22e951ce201935e8b4b11142d254458cc2449a89cc283227146fe2c294f28c3346fc30c530d80f64c32a03c0cf2cb150060a49628a70b0604b114d618a663582932c659270934ce2bf8d32a2ef193cb3b485b80e6595a3b2c1c322ed1cd607496a886231adc35787170e2a1a4420286010fa21c1c38481e51b7a005c18883d10b361d943b6873524ca1cec31184030eb6216c37952df85b652c2395d2df0e551e36364878c90ef03ec43b53ed85c655ca9f5c65b29054b36966951ca3e3190c8f84c518c9231429ecc6df0c012fa600e8be8a77f0524acb53b1866e5752919c70924653be63278ef8a73b1604a3c42e185c251129c2c73327d54dae1ba9554a6bf121c43252fda5fa3d7a998c6390c7e12549b5532d87fa24e265fc0d1197d4c260d79660a5d709bcb3152e383ee1dea96dc04d06ee117c1e052d3838a375295fc2b70c6a349247ec14d11f94af6201893885731ac435f86b71d2108c615c8230a32f0dd48cb52bba51a175a634c61118d14abe37085350df94ab632d8ceaa5430d148215151a2a21acc6935287876a51ba93dc6bd259d) (q (ReplayFast.packedGroup 6 0x414e38484c30d853ece6de80170d86138c3904e3780225ca40bd85330d9a145c7bd8663095a0b6c37385f5249234cc2b3912910e2134e9618ec482f71b9c00882db2e5212ac2568f7b0ce647fc6de8017030619ec2698fb307a21a2c33184b302f6007c1138065063e13ec1a38e3682f7004437382db2e5212ac2568f7b0ce647fc6de8017030619ec2698fb30d86131c1e8868b0cc61bb484c83b12cfa078c0bd82e92a76073c023830509f638de49b88f71c6e054ca974fb385b61b9c35e85f5063e13b409a83b128453deeb9484032e523dec0084fa58c2231d27bdc1830dce2e4c11484d3044e0c4416d83cb07fa17dc41284f10ebe46a4b934b938c021af45c94f418ea61862679c6c50e5a225444e87b50fda0d949ca48b98d9a1b1439688951c261ed46798e3689fb22e476294590b1e13f444b4ec58c2231fa45cc6c5061e29e45c88c791876057c45c4e138c225092679d3cf2772320a5c9c40307fa13b24a6d491254650f2412d0992af91b2e19f96be89a712ac25980ca861f1844638430b875a026c23642fb85f6184462f42b5856a464217dc61127c10046b9483cf00225ca437682ef09a65d04452853f0d960c3c17d830b1ef6168c0e081c71f6601d407f882520d20bec7ed80df0616416c1878f7b036a0bbc663906f08fa0aa489781451e81209682d8f7b036a3f6c7bd840507fa394c310894d20c91b2e3769741114a134c008858d0b361c242ff84b71049134e008974119e60b6c37390a7063d0046b9483cf0dda5d0429f801109a608a411385f7198e0b6c34a86cb273243ac17546cb8dce5ca416d83110d2a0f2c031865b0d221c7416786ed03061d7c032802f2cee10440b092e92a7647d4238406385a2018c8f144d38dda5d0445284d30cc617cc70984fa80c7060c00f801d00c605bc20844fbae520f2c16d86cd0dce564427d86c289a71b9c16d80112e821bb40c186010d2a0c1cb4b82af247e56cc3af9538860f0b6c18391a9026a1d7c9a34307827a34c4741953a82df37141754011ae521b9c0c184ad05b600442dc93990ce6252c73e94092cee1d7c2304011ae5212cc256974103060c1c36582290196331c16d801105fe0ba2008c6e7278a5ca41e582db06221b0c11382292e82060c00890a906320424269802f0ad61d7c168972680231b9c16d972906221b0c25b93c50796089c11497410d9a1bb44528183060a44a4438887d10421fb40b7875f002259dc0e781d117265cec27b8be0972755ac5c98b990b1e2e420b7cad705a25c9c762856b02de4f5c73fcd23141e0cfc1a08e7f153d3b161758e8309a51b2e18382db2e521bb4ba0853f114a1b9c3008663080a1d6c36186ed2e82229470997410d9a1bb445284fba25221c441084fb0acf5cec850834917210c1e37385670bee0b6c18397390635159e2fb85f32e821b3437688a52252060cb9484ad096616ec9e486b70d7a0b6c20286cb0602159c06281bf038a46442b78fa520a632c4762858aa0a7196cb93828f051a51c49ea4fa5a91621cc36295b315ae5c9c3da947118d1159e1a186ed114a14fc8d981e72e4e159c6fc952f272131a67d18a0e8d975ca420281832e8212b425985bb27921af416d86e7063e047cadb856f29161b2c06281bd026a4d1c3af8871104221cc3628ad705a21ed4b93819d18d228fc7d2973a8d971bb429f88a5030604f4065924b059a1b2c1239052ae830f44b94573f8c222faab9ec33d154d20965c98611104a2f725c9c8250c22527c5c9573b8c222f72b9cc2db06020ba281cd039047e39c2b9bc5a3038e15b2b80c6bd0b36168c0e581c72e020e12b9ac5872e671af427557318c222912787c46b1e1e11c2b97c691017a4ce2b96c33f141d5cae8af806cacdf15cc5cc4ec5a47e56cca9c801d012e5942634cad70dda1b14439926b1d8a30cc6348a3f2d7e58045364ec59d8a5c44b3757298c2a184460d57278e3e1c743495725890e3c9ab91c58f25a15c862c386c12aba0ec427756238e0e588a855c64d21555c7e16392a2ae3b12e46a7571b8a46146c4f744fb8dce12dc360831f023e13ea863c6e7055e0ac4863565982e25962b8cc70909860b8496783b107520e7c017957d0b722fa2b8bc58729d55c5633190a0ab174d1cb3b4e97abae3a5a9f6d3ed2b155c4e2bd8a82ae230cfc76044cb899653eab79c0970781356e2c48d5aa8cf0514a33563982423082b01c213005d46b6b798c0691a716146c6446f8e0e361a090c1212e1e234c5db8c1b14c611bc0ea89dc9b5b1634968446f8c225752090cb3702422df45db8dad08dd304660a858f182136b628b85871aaa590a237c2d50b0e426c8ee887303a24a6cb0193b082432cdcb878b7d2e222edc603817f1d4e0b54369909b1b5a595c8ee91ad08de21cc24181ad028a3414090929b229658e49d85711866e2eda237c2d5213636b4b2b91dd235a21cc43e848325361fb4b3593b125460a5c2375149813a16240cf51238e12448a198c351213a483c89a858d2e220cc289dd13b22921634b88c15b269511be06e846e91df057c2bb88ee8f631ec427554a1ac9a57129b6d4a1013a37922aac5890aa919fe36c87b523f61f1c44a858d05ea0bdc396821d023e198c9b6467d8cfa19fc065570f91c62c74471835116d15c367c08e5b02963f8ab85c7691a2546068c08266ae13) (ReplayFast.packedGroup 6 0x460088a1d021a58541d786bd09de524c10a85712ada13b428b92cf0dda3c24853412994be2fb2086c01102524d6c10a810d0b66060c383910926b65914ab14129821a004450e86ed09ba3c2432b818320de086410a821120d200ac3ad853f025232b444595b70612592409a87191e9e176444683270842066a445c65720d200ac5f490391f4a222c19380a3017a236a7d2d27f0842236a445c2b311163e9281cc65720d200ac25583e09f4b166c1598df91f4a54bc81c4fef84c60aac9bf475b8022195c50e906f04320844834802b0dda043478481831fde1ba42668137021e04a45f4816d0eb6100ca5d41298022043450e906f042a1bb426e8f090252429e6348feaa0d3060c834506fab3a0042834d21b1a6a177233ac67524ed41963058ba2825304a42bc860b18913faea4491d68eb71d6c064822d25d91d6e0c18feb0d2a34c43ad4febaab248ec18f4fbba85e1a427d2c22d2ab251223add5b3266e0c7a094c60b18c104363768011143a3c240c18fef0cae4894b0686e7292a16c41c383b307421004aab90bf042259dca458fbb07a214fc452875b1b8212dc08688630e3a04a43318fa48253195c09492249f771bb40088a1d1e12060c7f78657244a52541d090bf2aae1004b06921707a214fc45281e30eb63704084810d1bf23ac44c44fb38dce19ec11486009f4b34e49918873263a54c27a8d1050a064742784d1890b6a1af41d5956d095a28e49cf81831fde195c85f8219042a3c241938f7b08224a1c6f791051ea205c40874f0988da3c248c794289ef7027c69795889ea3142429f4a5f950a07545004a139426193452f4ec589ca1b0a50eca1d0c2a382a73fd3d5051d39d639a869496ef1afc5bb4d979d02568c2f244e9876a365c2744b778d622dda71bd0bf0b6a44226a3cf0927fa11b25bbc31b16ee0c62663d39d0b45308e1569666973f12c425480ca96ef563c6a34a1d8dda004432b81830dce4bfca4a85b1009e28742a1946d16ee1d84a2b822722c21d6c4124b7780224bfca4a8a0f143a1bb400892ff292a013c2d886e70126060c1da83a50a7651d4a2b955d044e4584b3b802f0eb6166c6e090dd021a078cad28feb1ea23eec0c0861514c52876376801125fe525402785b10cae060c1eb8a1d2bb61d8426095d3087255f438a967522be2e7c25a80690ea61a441139606943b0f5c97f9495076a15147538a1d2cea1d6c8af8324943b16c40c19108941f013c48f494dae3631d245cc33d067e2872352c34927751a0e55e833916e917d655f833916ed159e88c954280230044273c61109cd13f6a1c8c7e89f715e462f44e78c16323226ec60b19990c1e3088615184505ee05c94b6823f193c339869080c71b9c18b8319045204d4923401180c60b6c0089729023e1b9c0bd86bd07fa06120bdd05302f5047e03182db00225ca4373811f20a6166c260853309a5047e03180112e521af40c283a9023d061627684ef0a6615fc2cd411fae52018c08f817b87a2166a08fc18305b60044b94838700c616e42dd85bd0b4e1bb42bf8d732e3253acb8085170d9a19e40c24063ae5205ec03184ad06860b6c00886ed023e39f41fe83070982139c3af95b309f613c4b3e972705d254ec33182ff008e137227dd729080605ea273c0112e52018c0bd84ad03060b6c08f8e7d0dda12cc1fe8307098a130426386bd0686019401782272812198c34584032cfa1374106953a860f100c276417b82f65ca4008830700c5138e3af96f6860f1bb48af83071c6e0194208430786860c1c0c1851709c65bf4ad997150d2905ee0bd81832e52004416d8063023e1b9c1d883a91cfa0ffc26986b9098e139c84c8227281219ec1e884010cc60d0c3768cf92b42469ca9d819d041a137645c972d2e7d134e361871909d505eeb94801100c60d0c35e8307079e05ea183c4ed09de145c38f871d2e2a1a420bdc06305b60044b9483b10306457c0bd86950cf6332c91f953882f746cc50581c92a71047e37384c3269634cc2bf905309de07142dc83a92b0a4dca031c6e700220b6c08f90532e52060c031858504b20ea4b7e9105095e11849cc40638dce004416d811f20a65ca403185330a2e05ec0c18e7d079e36f400b86c309c61394b7e83070d2a198c66384fa860f1b9c00882db20a639f456b8dbd002e1b0c26386cd058246a47a7969704524c3488d9157033644a443e87ed129a39fa08fc0112e52018c29986cd0a2e05ec16d86ed03061af42d385b9023e4d2c2bf97192b6e13bcb4b8387075217d40c2c6952a760b04104912910e621140c2912910fa1fb44398845060e17546918ba1066e2faa183d395279e4a8c5d241858e1a1754a12411f80225ca403185330a2e05ec2fb818305b65ca437386ed079e0c7c18386cd225221c416d86950cc6159c37384d280c705ec16d80112e521b9c1e8868320a6047c38393990ce6252c73e8695281208a41d48e750502018a08fc6e700220b6c0bd972907a21a0c82986cd0dda060c26e83cf1b7a005c36184b71c6e42641139409063e198c7a780b9037a019420884e719f256dc08f86ed126e54ecb248ec51f4a13f4709820d0d4a06145074e3787621044023953a8d070b6c00897290dce1bb40c185f72e660f3c18f871f0e3a0c1c34d417b85b60044b9486e7095a12ac7bd86730d0e1a0c0bd8e371f66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20be4ef8523185919761438dae897b12f42c7882e8bc308642f044e98cba13a24c5cc610af62a12477c33b11dd139e5a9852313610c464c5857d13cd09c64d8834d139d048609084e704e10bee2998d5e85770ebca4941218022048413882fb05760c4433d8ac7041a08ac32d960b17264e441ac8bb502c6393411f901a97270bec138812105762b1c1068011062219ec115865b2c161bb4191939106b2412c11e901a958f1bb4a9d431180221bb41888695059a33cca6d42bb85f609c409081830576161c1fe96fc857709c409084b3095a0bec32d8011158e0b34345868f07a20c44679875f01420aec5c98403250e1acc2764cf38d821ad442a9632958f12cc256865b158e5934a42875f01420a4c10695cd17261b94b938c130d622e4a609c4030c024d14a8944e789ce00443768c3295574f3c64742fb84e200443768c3318260044376832305f614fc5554c1384e200443768c1318670c8cb724c139866139a555c011272244922fac5f5067a0cdc5554bf787fe145256ccad91a452f167828ea51d723e62341d2470d052b26b0a83af24f509c61388657002204843768183160a529cab4821120d200ac5644b33935e14a45a44b058d7e0b7416f8aec89f713ec62348b991722ccc52b4a59993a591412c4a1f960a287c19e8a58960b0cfc1a08abe95b32c1456c467f80963dea1d0cbf713fd09c6273801104e20e842c386ed0cfe145c3d84bb58dda00441914abd86722dca55ad0a514e30ba44cdc3b1073e559a33fc6cd0cfe04841d0960d15ae29c455e8d2313365242538cd7307fe35aa4cdcd830da644a4439929b10e20cc4b3594ff04a64d1a33fc3a114e204821d0c99b292a048497f83a104e24e7c33f818329162fa485f499b93364bb40904a9d953a26aa4eacb410af22d224cdd3911a7221cc43e929b0fda266c9d69346933700449ce9347164e37745f7467f978a04840088bb5291219fc8c889d513360cf455a467f957a19fa5dacbc5024200443768183176a4bfca4a83a115912ed656b8d830da644a4691887318264a6c3088bb498670f440904bc582424e7c5e28abd98264e7419c8abc98270cf419b9322978b04849cf867f268e191c3258c8e970f28c42be8b4094d7492c5a4427184e20484535960d1c2629c61d482591ad64412535c271024229ac9cf93d694d709c43768a710c2229aa538c271024212b45e285170e2253cc5c38a70978b0484308921694e300449258bc494d729ac619857d14e129ae2bd857914d509c6634827100224644090939f2c1a00447f5899b13aa522455ace2320dd229e4538ab4970f426c43e87ed2cae4f9ca6a4b65a136480c43e4a9d93a6264c6ee89b69423284454d864315392846323864b16c9229e5b68ddd17a909c600886ed064609c233fd2ed23ad0c3e8ca93ff17e909c61388a8d061e4dcc36980110d8a31a4480973106b21ed482582d50f8e08f417a430f802209c454682c118d22404b9895c306b2229c8208a5b04a62842138c271182631a433f801106b204849c88e0b20822e1c1878ad7095a315434a85172e290c3e16a86cd0d8a1ed43d591d711de1f1c44a8331024e0f441874c1380220d6463482c10d9a4e44609866319e5304eae19041170e31a48d4918f058209c409090612506304c3208ad7095a16141d484751a5e4c34b1982e698271b143d587a7114e23bc198841f182652fc55c8df317cd4a0e3629323273a4304325861b17512e1e5c392c484e34a0c63482710cff56aca4282e684e34e4400883591c16360c825904105aa19fc13893468cff1b343628d230a2e19fc17d4e0ba6464e74163904a970f2e1c1298e0aa72300449c8539d8c222dd2941c12100220ba416e92832c664bb4331801121424e463089636a6ff26242948a6e951b50b454653738022184451953478c222bda99bcb910a4626f2991c61115514c7616e82eaa5db0f4417d4d838022360a962c0110c222c5290bcc551cff5c4c62f4abd8c222af2705c0110c222a6a62ac2591b2a44125e2c0110c222d2a5c3c0110c222d92090c6150242382a5a2c57d15092c16326864516092b6662a8b4515b22f1490b8b86958f39fc146412180221bb430a8ac72aae04828ffc5872b925b74ae584ea958f2b1c00897290cae1d848ff4c25adde2b343238c24a58719846544e75850e39d28ffd19107b219e48c784870d29304e55e8bf504a62dd25dacabd17ea37745ba4b3386822af2564c32319592b1eb9495572e521bb40088ac7232251d2563d72915921bb404986cd225221f43f68c13002218545da8b33158e46b616394d495935ca400886ed232251d4b9486ed01262b24609c61511992b26008972923221b3497f83870dda024c894861510e646b48ff9263258a2b243238c12a323525410892ff009e060c2d886e523220f5c1ac96750d8613346e25287a68a1a42925c57b14613466aeb81731a31491e19b833d1551485e12988cea3ff46b469151e38dda04828c8c18307aa559a88cc5b103061d842ee9457044e2232762c5d91d894426571857315dd43761d296c0a153025423850a78096068a837c2c7114d40e62d8837528ad3e9626085b12aa12f1e5e38ad50c8a2b02446c3a711193d3ea918d0c9e1331242bc8c60943b197ca4e488d8b620eec412488b9e82005a3add0cd0d29043638385b32a85) (q (ReplayFast.packedGroup 6 0x23c2958523042e1b4c09086c506c2029c378887310c208546a987b117fe1b2c53148618da61bc443e87ed10c22c8453148618da64a1c5c88c9d279e5bac2b8942528664d921b0c08f0a56148c10b86d302422f6c1b08bb68f6308541d784be86c33274a138bc10c8a4a0a110c9e10a3e275a10fc9850a3e25fa10bc2170da60484378887310b21bb4047851703a6405c1d086430b56438485783870412342c4f2839313d9085e10b8121011e029c04785290dda145c0e98b8c842f023c090821f0dda145c0e995351156271c369881710e621641108217139d088632185ab21c242bc1c983870412342c4e2421f8dda023c28b81d3133254d4294812116da3b741e88bd283a7161c3d840a78da61bc443887c5066e0b541a282f7029a5a7a047c0a716be029c09086d30dde21f43f6808f13a6074c4d293ad068a27020e9c0a7011e274c0e989c1296255120e9c26b02421b4c377887d0fda21c43e28873253605fc4e0833705aa0d14aaf95452c22233c110836510c2087c12b82c91451023e0538121011e1bb419194b103c63f7a047c0a706c2023c7cc8b65058e2bea047c6ed202e029c135836102fe048436986ef10fa1fb4438909d0dda0c8c5088bcb191e19246258589013a259c4b2834d26de595ca6a93b509060b0416282c903a2074c954921f033e47f46d8808f1dc12f2e9628a11014e0d8409086d30dde21f43f688710f8a42746fd896712ca4dbcb2b94d51a564ed424182c5059215cc0e994d309e62f2a6fdc0a718c52b663248c4a9423029c8258360941b23ec950436197de029e05389af02423b0437a887d0fda0d8450682c7275a38144804a0d8242029c56c83611d823a4c5068a8f1bf50d8656c80a70dda0c8c3768ee30c8e28443228a9506c2024a771c1210dda3b8c47d8cd12b06024c1b089d49dc704847838ee316b53c1e0908a9b0b56491c9e64ee38c8e3c1a760c0a7164d2b663768c330242029c37683230dea21cc42282ed04124bc45ad4a5983aa435a526c5b1116d26fe740953a91f742948ef83a719590aee0369259298d029e05386ed137e405c09082bb0da61bbc19f887d0fda23ec8d6899e91f71b4c377887d0fda2c8215dcad9014e1bb44df901702421b4c377887d0fda23ea053c1210dda26fc56c80a7202e0aea2d7c2230b5d0aee376832325be0aec4e686d30dde21e43d78abb0c8e0d045db805f149a509cac14a4d9aa60ed410492ff0496088c5f642bb8dda31a452683b525fe24049cb40a78dda26fc56c90170242029c37683230da61bbc43e87ed10e6078c7ef82bb11f607544cf89ed0c8e5c4247dccd314350aee3768323057658349ae920114bd029e4df86ed06462b6480b8121014e295436986ef10e62adc55d8bcf0c8e3b02053c2bb2c1a296410c935d014e480477188fb157d3e1e1d39566949b509c52686452b052b664df86ed01261bb419189bf06c22ad461986d31f0e0484836853f07a24d749008ad886c343741b08cac95b317d47848ad89f0f195c37683231f0d4bae19f8dfaa5bf151483652cda5ae567c22052c58dda0c8c8ef82ed29b642941099576a5430bb4b4d90a4937f26fc376832302420d64b1b905ea50f0cfc5215283a0824a02925c65b01760b3ca43828ca48f082417649bf82421bb436986ef10e6211497882092a7526864d092fb137d485e78f8d1aa40708241c38d0aa3ff037ca3350c7828236ecb2345ad9ea639cc0a88fec842f16b410b4e93867e0cf45064aad97122ab225fd2231d2612fc35f875ea0df2a0c9e08bea9f3f1ae48374c2d8d8230b2156c2ad218d30a619b8f9e860f0c1c614487581aa21d28f8c0e12cc5471636791c489ef1b5c27b51e1819e4baa788c0251e21076e06f81da9a8343746a04feb9fd651ba55ad1df156946fe8ef91fea37b16f4a045195838a46aa8c8c5872db944a62c0947c97d300ac5f450dd8b6a4372757c0751d5d4496362967aa1cb13148df41278dae049a6ebc6c70f21215e36d8856947711e451d469d8d3a375a790c6dd1e4141be35e92de90ef00d443b459989921662788c01f1e213c060d68f008ee705543b9506981ba4782097c1ad025d00260d9800883b706b40ed5061a5ee4b327d1c57923e131462bc8c509d27472c7494cad995a0bb2685d6ed2a2a342a528d4b10c862a0c9e09394936f26dc19f833712f5285e50b8a510a462a464be83411325289e513834115212ade7d18a5494a32adc1a08a50a0970cdc5d249b792fa0cec4db504194aa0cec5b94feba3be5592560cf9915820ce45bc4f99867a0cdc556490f8a56243a50bc33d067e25dc2918a169ef73dec526834115653dee19e833f142926e65c6851b0a5226e251eca3d16d60cec5264f059e0a2de419d8a5a9e0b0cfc19b8a46947b0cfc19b8a3c9d73540c8724b2183aa4f4a4e4d6370c962a3a487c51f13911cfe4878b2089af1b142d590e109ae1cfa752d1df2dbe266c1754e13828e3e42705c709237a1324a7d4daf841250dc2eb4d838aee4a02515ca2b0af615cc5174a2b968e15dc5154d23a822318a679d6eb16b530b69db956697972fbc63c92a117492ed6b3c8bca906b04841c383a9106a2e1ca1286d321c22a1c2be8c4a9727048490848358d8a1e4494088350d421b4436985cf16a515561c3855493cf279c522833f16e9279e19b833b14ad) (ReplayFast.packedGroup 6 0x269a629c38d0722314a61bc38f072230da799d6d111e138b63258e2c93df1b1c36489ee9e0f15a42b7871f08b24ff48784eff83aa2fc2771c34d170d3b8683a8e5b07de41f2760d5671d0e3b0270cc6c72785270e4e18e189d831afc65d95669d4714a44174e93a6aa15ec2b989869cdb5b0c58b4e558306558265dc43119752c9659285689ca3148c61d4e4f8d76391674082ea85170a2c14986552c11360617682131b0138fe7cb8f789c6b53646034a2d8e321c2438b8707002e59d45164c9999323e4c5244e13a052406c39490249c1742fc3b0871f2b91284650895769c0b3d4c7098e729bf713049674deb9c165682514d087145241226f0cd67042a1afcb404ddf99be4a143484dd781fa00226d8c0f5265936561058ad096cb2d946ef4d93802e104c3b64a4f809e293a6c1c37521f935ee722823d1c69357622f828f0c6e4eca5eccf6102a2052c77f498d97b226341fb83eb07e2398a6a9c5b30ca24cc2069d0551f7a412483e8f5301a63bc259ecb3d1c1935061f68dde9a571c74adc4cf39bc23012672c64f0d3532f681d8e73047641525d7c5b91769132e5d784cb005d30b638385b9116d2f664c68bd907da0f947374bd99cce0fcc8404bd380560f0a274cd7b09d1074e8ef81d321492f365e583bd2c3624548c8970709d526364c68bcd07ce0fa47394bcd9cda0fbc8444bcb8b0e16241de4bc5ac2638325dac67322ee52849cc4b6d868248425b2cea3046e2f1259ecf8f07d23e2a59ac64f0ce65c2a599d4550d21278eb21946d13c52c862c28472957b408c0a78f66956f4d3454e42b7856e098254ec63b0c7a0204213498da10641fc1fa8e649303260411d8f3a93033ccc0a38f6a92f71ad41744979931a25e44bd897713023dc44c34a9188c60ef24e1c9c31fb1296606891ae854f0a7c1538e3e84e73fc476782732019116622c93c8949f53bc1e144bd867612f2516c4751b7928a63119090944f339c87c8f26942f035c0ee4a11809e0bb24e0c9c114220fd41f38e4e942339541f4906683a70e8c0e949e3940a148463d49d79d020bb24e3c0c92411271603d808108d9270e1f48fd48cd31b1c33449c1a0d639441f79062937315d42be8a7a934f293c2bb8bcc814f130c05383770ad9268e2bb857514d12686894955c928335cc4a08d6a93332f041c98bce932b27342948bce9327492c05093ea930b5914235497f9d26289a4b2cc630af62a1a487cc630af2312a467c6f124d6375a2aac555264922ae03f807b0521229e92c8e2e86c315ec1b048619a120ba23e6c4c10f991b2e2d590e124064bc210bc217066e5cf22fdcc5f0ae631fa2f1c645154513a6ae485e32d99139e7ab8ce4897f15e456a43618ae6294a188cbd917690886106954a843f437485f8d40842f2af455d41d3985a0ba2053c4c3197a4d2a047c0a716be029c501808f014e074c36981210de221f43f694b127a62a1a0e9c0a717dd023e0478529014e074c63140a7814e26bc053808f1666087c047852b014e145c0908217164e08842fd8a31166e2e1c5a0833f0c8a0c42110c52316a1085e10f808f0a56148c0538121164e08845ad8a31166e085c321833f0ae20c4694086cf07a22d72110c52b0a46145c5168b35044215f42bb8b3d1b2a2d3a110c33f09ce190c908421f811e029c0e98b32842f2d6c5a88b370c860f449b2950d16b9029e053821f042e1b4c047812104421bc4438887d213a1fb41888361016a4eb21b0c995275e19941e889a28623088436981210de221cc94d821f042e023c37689a725f626e2110c0a7042e048440b887325362a72053c1210442023c10f8529014e2e32110c08f0a52087c10b86d302421bc4439929b114d087e10b86d3011e145c09086c506c20c4425f86cb119e1bc4439821f0bf621844c4421f8da604843788873119e145c36288ab043e5afc2748220915704844678517133e191cb7585711ab91b2e25f831106c2085c369808f0242264c4be8a910c8e145c36585fb2dae2712365c517121e270c1d78d931b06272a25fc311011e145c8df431186c2085c369808f0a2e048425f86f110e6211494d86cb098222ac18887cd070e48b44d04311919e1b4c0908ad706225baa467c33f067a25da455c51722651b2e0478361097e074c09086d30d950c46378926b10e61b1418890e1070e364c45596bf0aee278a455c9872c0226020e9c08f0a2e1bb40e944bf86c2085c4c994f5139d0d8610b808f0242148c29584bf06c2029c0908517172217eca448b7d075e37ac92185712e5a5baa41aca790aee31ba25fc6ed011e145c0e986d302420d84378887d0fda21cc2958523042e12fc41a8acb14b2298a41ac121193a2b5c41a88b9284a33ca41ac6d30de221cc870838726ca15c449a96eb067e286a25fc08f0a2e2baca36950514f2285c32389350aee20d46c98c6e86c3023c2958523042e1b4c28b81210d8a1bc44398bb717b632748998bc1156e5afc52a42178dda405c25f8361042e023c09089890742190c4e6833f2dd615ec4f644bf8dda22ac10a91cb097e0e9c1dd95672a1522ae1b082170da6023c28b8121139a1b2c2608989067e22aca6f96ea915715c4a1a89fe90c35afc4f246cb8a2e541432190e1070e364c4c4833f250215dc4fb4361811e14a410b8361179e14a4537833f03aa04841a6969e86c3))) (q (ReplayFast.packedGroup 6 0x23c32991130b0210cc1c38a3f0d9a1bc4438909d2a3a02e44bf8a950662023c51f94f30cfa48f450f86a08cfb0cc404784330b02171433e497f811e0cc421985810b8a25fc535867d0d412a7e0478331086645dc54f944509922e1a663cbed173f2dcc7119018970f0cc489483dc953f023c19886cd170e2e7c5c3808f06621b343788871213a2a545c3808f066210cc8bb8abf2cfe2a7a5cfc43322ee1bc44398845173e1bc443e87ed19a52e7e9b18bec970f023c198843322ee2a6436686f110e621149b18b5c932f41fc74487d90cc64f322d0c9971cd21af4b5744c9886616048ec86530992496c8db8d4b038e2e1c23880950b42326cac04b878ca61a1cac08b9e952b4ebc7b5936e8cfb2724a5c96f0894f16e43298581152a10cc894956f000e1e5412f802f1a3219f425390a896d7012c17549978f2a265c12f95d6952b026c1d69226947f10cc32984c3193a0ea46999641038e331a51ec4c3132f3a246a58663271124f640b887325363b74b35866304a2373a198c611132e023c32a8ac704120cc43668b0d102e21cc438929b213a24f485786a92196094451e832f2722424a49ec81710fa1fb4439929b0b8a0cc40478997161a18943318e690906185c3878a3f0bce5a541288b6b2baa0d940d680dd053a19c43f0893d12761dba51fc81710f220ac1988b411892088c7104a15a9c634024cbc611158e08241988f7b132e424c7719427102e21f47ba8ad4932f17144cb83318c22285419886ed03c60c8c4db83592082388c19b94c51fa50cc656382090c92424c4dc8b87102e21c419896b4942b1924563820927ae28fa4cbcf7b0c962acc54a8a15069a5a7c0ea8996947f424c36686f110e621142eb8393147d210e6d394f710850bdea3382f6a0971904387887110fa42743f6872d20960d929e6c89d275d137e1c984dea787021c90c53c1802248429dcc57d21253e6e1289532919f192490846a18d8a233c3508f9aa76b28c419d8b12a3ef311c3268af698170e3c6054d998c0e47da6a9d6b31aa5029e2bf80a68443007c1104d19803a34626a1cd431b31304e5738c1280c70b8c0315119ac1644620c7c33b031d4a9e06f92a694770dbc51d4d19817e34629d5cf572e3138b67169630a74b308c18f5093a1264a0274dc3930bad2a6e54d967f155138b603e80810ad5265e74d8e2d132d4e763748137099a52ea8b2c13722c94a3e06a928e8ceb16cc328863f0cea58728a9c0c922a53a8e113831e96ef161c00e95a693c32ddc2ef482f905e3a8c28d89e0a72f2e649928b8ca72b03b414951d782be0cca1bcc6ed05d60b6c619949317121bb4a85808f06461aec1bc4b8985b60baa556d6b3011d2a56324864b1529178e5568b890bc5137694084dd23ad4bf60db92fca7235ad45c253738e0e4eaa81fc2c7207d405611f9014a6ab0bac7629198a58b3a0c635d2c52b4e012c635437b86f633ba9a3c2c70e8d4c8e57d864315ed4c361008d35018208b297dc71d0709480e9018afca5eb0c9c0b1828ea5db5784aac52df9b164a1431e4277867a09dca7293ac99df43d467752c59d32523a950c58302e2218a943c20d04260b94b3b439fa3be5bf41d8839f1fd70884017465d80961972762cfeb11f646fca3782e51d89074e19181d28a5314a44de51c98da60b548e452838d7e54e2939c20b1c31491e117935d2d0548269048988a1ef0e4c87b52098a4629e261ec64b0c9a30f2576c21115d9480e4cf852315d5480607a84b495db34d457651af82be30a255bce83156d46b663c8523140543e66328393189941d6ad3907529453c5e5cf86949d830bac32985890d821ad435f82df1d825a6404c84332b4d352678b8bf08aef15dc6a44f0d857a4322613c0b700d12f463648bd0934f269c61348818d8e2202538c533098229c42764ead9d5a3c3400250d7828a3fb27acc5451d4e37e278bc33f066e292270bc63b0c7a16fc21c4df19be23c5c70b81471eb13c960a38004995b208c79243798b661944b598cad05ce0ddc1bc86b52d312dbe2138b6f005d432691f93a50ad1424684896c2a14b0044ac14f979eae3e5a849c6a11c3117b62d485eca1231af4afa4c598aa2424c25d8c58a0ff557c7ea9096a0eb01346354101834e03fc0b381012cc141ae2bc8b8ca0cf075450d50638d8a14a425d92f4a0970b04a2550178c921c4a5b5d6292cd62dd43248b6a9fab09440ad90c89f733bfc5444cd9810e3362620ce8b18812ace324864b15653e6636396a49f2f109c8294f938cb212b47c5c3a92c693e1e6158c05083a30627b8c3370f6a1c4c3f287d927a13dae2c686632d89381e2bc940e959b147419f971c829f053c0ab814d1c0d053e70d814f1eb91d26480873f159a1d2458d4f619b16167c31c4c379e963e140a28fe697b313ac6aa86b329f92f165ec8bc51bf92dee5bd8c369dc73b8ca134f3ba1e659c434848479822211a743c173021d39761c888c9163602d4b1b89c925ce1b342959430908f3d247f28fb9108e397265dc3bb1f0d2c7e2dc956f21ce18fa586cb0d06a20d345b54b0d961a0d2458f4c6bab4e028c05c915696f70ce419e8b7a98a73c24332890e986f2abc19b8ac2980316fc5b7ce8719752c8e31a8266961f1b643969273112d2b365918351161e2dba468c8d11802193456649a7986e314c635436186c2) (q (ReplayFast.packedGroup 6 0x3426608873303ee0984ad580c90e0e193c85d84b4982302ec8734b658d523e6c8654b338756024a590c6c92099264e2d9918892f31b249fd44558d8e193442287bd0f6a3a8422a827c90ab0d6400b485386b238fa423c6070b5217ba37dc6f92a124d0a37cc479088a214a22cc13f0282007405c8064876f37e470a83b7277e054c6ff43b79c2a37a46f6414f829e5c3216fc25d05210b7616e83590ed2005a16ec32308b21b7c16f82dd1d8a16c44238e0316410b7619182df2a42116471382dd2a421b7c17286f9009e0edc10d81f303f6304237cd2cf0d7a211a16ec2eb2dbe464491182dd06ea4da401787691a6601345bb45bb8b76401c82882411cbd16ee6848e43048a3ff216fc32308b21b7c37c86fb05be211c35e85b10b76389c42a804f07824b0c483485586461be422c86fb05be211c71385bb0d7a0b9436f84ef0e3e5c94599484785ca1b7c608916301923c9a16fd32f1c4e0c8c37c86fb08b21b7c17586c10d7e0b7c1ba8d1728ae032442a42df85be04fc16e8d6b2d9a211c38f8d6b29021b0499487690d7e1b7c5da95dd132625e424384b5017603d4115890a92f3078c945869b0456497c4bc49939326492c146802112722d92713c53d0df1380e36f949320723c4411580c91a2d364eb92898c84ef0b1c13b4d098486091c7134c118d860dfca2b4b6587b25154064972e8df30c8c3b5845988b21aec72286f786b2364a22cc4592a421be222cc32308b21ccc37b86f9299e2d94956858729e23a0c6b58c6a96cb14f437b83230df2533c22c83bd1d022d9437b8e8126ba5c3c1ac85191cb640bc11f907c8df31bdc17283231a121be4748484783c65c3c4238c1106b2166c4ee8d071f063d240a28fe49a135444684929307b9211eb878359108d342637b8e810a322d940f1970f06b23f8c72d8f4702a2277237bc3230dee1ccc1ee8f3b0e3e4daa37bc3230a7a1bda5d8c65b1a11211e0f1859b108d1bde39982eb0d6a1bf21dbc2e5009e08341db86fb0df246c4b7d43b797962f341db91b10dee2ec2700c1a31dc606826bdc5872df9260647b8e0d130205240aa8e03047a38024c0c9811af53836702814902aa3832848c32700da0aec17580b901d6160ca934bd3803a2f4a6bac71d0df93426193939500d92d96b38898c88b3544422c497986b22d94480897900be5b245e24b21a38e0bac2ef86b528bd127e05c8d0888b31164a37853d1ae91166a2383231aea1becab6949304320b9432b8d8525961af42da8d352122127c22c853d164235aca5a81412356043a655c0bb195542469f295b1078d35d619187331ae937c674095a3292524de6f88bc511ee24dc123823d028a380281fca6303aa2eda789c3df07ba02f47894e2d8d6638b2496c0110c49248eae7807f125a248c4788f33069240fa799cf3312e94106032916122be0c5a816cd3723660a3a7fdca6515a23ede16390aa853f07bc14f917c9eff0ebc93d85dc9ef755740178b171a9a2c8a7a6c6e92aba45940174ee383764a425cfc6e91dc52c8e1718b9e8c6702143198b231ff50ae615c95110bb9326e3278c9b0d213cde373939908c2252a40fc81f0d4e5c2207bc09501ed15ee571857b1435208e062813c800b001441182751e6d3b7675385451db93b8e17195f29dbb269c7a64e97a4ce10fa72ec3b1259d38b635e86c127d93886363857921ed373e09b9622876f54f41db84f0941328241e084ec8993132489344bf897e2b8a605c5c518060e4c60549b99a963a243ca964102f6071c61a49a39372268c61f4db3a8f62f3a68cc7091d2d331e12f8748973f1334ab94b8780fe01ec147447581de11d254fc6bb2361287e04b8b7687071c1c1c1917693930314063868092ff15e45e7495f8d822c5a0e9c20103a6162404787070dda257c8d88cb10d0e05f499d892892bf08040e9808f0dda110421880811251240e5d7830683a717143768201011e257c25691e30c1e0c8c0e98baf1205257e30886ed0402023c40b8873108a194c2e2835906460bb41048919269a4e6482f88c91392369a49ed6451bdd24a61918d809233162404c938e922f162404c938c920717141ac905f1cba1cfa3a6d3032cd91d262c191d11c591a861d4967c8cdf53844f245298a522e32336c64b24e516868ae8f6b0e990806308808f0b4208042f385b9273209443368929208119b640b887d0fda21c484e887325361b3404786170cda33ec337834d26de535484b8367035a120c06e829d0ce21f8448c89170edd19be40b88732536388c5aa8a3123ae2c4a336c08f06622c9c49e8b728403080436686f110e21f14494874884031b34378887d0fda21c43e2909d011e0cc42d086a107c612b43a4866d069a4ebca6a83670cc608049b781ad01ba4ebc14e8483011e185c1ac866f12c219c43f0895f0edd19be9d7829d26de0d3480c89171232088c953902c8cdb12b41f186cd16ba1bc443e87ed10e242741ac8cfb0cda19bc71183651cd20d9c06e8b551462240c4828b130b1e0754953815f1b663edc9cd8f7e8e93331c59346a18d9a1bc4438909d011e0cc43508cfb0cc64cec36686f110fa1fb4711836505824d22350cb2717da21c43e28b9e8cfb43aca854201845e468c1008dce8b431bb404783310b0210cc8489177153e12b451f9113070e0eb433e912709921d242d0467d8662) (ReplayFast.packedGroup 6 0x17a40088817041e21c484e96bd29f253cc9688f6b1259083e1078e7f12ca16aca06870927ae15c4a6685e90022196438686cd0a1e4384104838706ae026c1498cb129cd0d5e9eb940d128e2684175420fa81a1c249eb8571299a17a40088947102e21c484e835712ca37fc4c592ff0b62437410783b92bae55f21abc3570b661e5412f8d590772575a6ffd40d0e124f5c2b894cd0bd21994a7c892c9bf31b8c9fa4df7ab2e5c7a196d55d065937a635b8de899eb005c7a08cf50c3d37d69d191589bdb1614a55471ba31a19d4ab640918e3a1c6c04896a31d5137a610a95ac9b9f3dfc0494da3869209da657c447273132b62608dcf1bed30de58d81d32c6d309e2b1963a967b1af435f810e827f0f8c789951107ba59c4015813f167900160028cac94bf01dc6574883abf2220a50ecd352d81284e22395ac90f721ec88146f780421bdc92c8069017a03bc8b38a2c917f0b7417448618db20bd4a9691348c3b16c436f94570c3a458a421d00f03aa47b2375c21506f11a2633286431085157619082dc8ab31b7ca5484908a1f04849c145058dbe124639982dd0dfd10fe36086b31d450f1e00d8c2682e72ef41a48b808217284c90840a78cae14149d380a7087e10e4ab6935b019202f42488675254a1a52053c1730216195c9d38505014e1a549248491087619cc04086570bbe4b2c02783c70e661c747478e8d0ad2143c37541738cae141405386952492177c965804f274e124421d86730102574cb22410b8a0a029c34a8657274e124421d86730e1249242ef92cb0aca042c35a817324665912184cbb706922df20b9c505014e1a5432b93a7078e1ccc924933f01020c248e8817306462182184c657217e177a053c657274e56748758709014e157c67c961d087608548c742d18d621afc9d295e4814f195c16885df014e0b4632b93a70d7a16cca4c92fb1e0d029e10a80a70d12195c9d384911c1e35fc3848cf90aba4b2c027808123520b447468b052bd60ba4184832329a20502168c081217d029e32b93a7259643ac28280810d221564b0e871d019202f424780a70ad235fc2688a1d05a1156621d85b32b7904d609a8e868a0b141432b8a5f0ab1141632b85592ada0ddc24287070b664d6c93b88bf098614149a590fd02171b0c87a810b2c5915669e48f2b289d1416ab6935b009e121404083770b661564ae88561186e14147464c37890a55b493b86570b66297c6b988be94bf0ff4ab64559aada15643838a5f0d0e35ba608ce4717732ee4123823f20252ee6721823d1c61297e062935b0b66195c31d821521cd10d661b843514be368c121823d177245846fc8dec97733fcc1828bb8886b37d452f8da31bfe058c60883051bda37a411c84349bff37d482781531e7137d620388c100da01ac79c80b9003a051498c8f729b4b1c6c7124a5f9b46297c1914da383a23694a5e840700da01ac05c801d2631297e52f8da31b4b416c0a98f3e9b47297c0e894bd1b46369252fca5f1bea1dac6fcc4071d0137d61908df91b4a2ee461b917b1bfe172c52f94971bea41ba6ffcf7d028a3d0a6fcc76b14bd37b681781531e5d30de0e88435080e4cbc2848c3694bf297c6f68df5880e37c674090909bdb0c8452f832703a23044683819a9bd340140a98f2897733ca40a28f6294bf07441908d091b4a30dc2038df120de181c3098a5f1771369622c853700da01ac05c801d02753426190876b1822342468383271d7e2a1421a860720de1ccc8a086570d6235f444985dc9a13326c6d28f469937054c0ab8df4982330440a2814d1e8d304677d81531f0110d683e81531e950e8e7e7823d1f8d0e0e19e941a830b1714376838303060484008860f27320e8c4a581fd030a074c73e4185ac72130c72e953d0e920ffc0c243a38b8a0e0c09086b30022183c96783a323c60ea473e43a38d6644c496786e522ee10d468b43838706023c37383a28863161c6b991312cfa131c83a43a38746161c2e286ed2a7610c4741919918d510c63768383011e54ec10482db23be08346bd875f21320e1c898851722f6114436185a719350e8e1c186ed08621c242618f57276e023c608957d07960e8a218c43118231af42d386b70d7e4edcb9a851726520e1c608950f0412326e85686f49823171438ac90705d510c637684310e2a12b460883a323be4edcabe81d287470e8c1ea8dda982312b49db84b100d2114238ac431276e196438a8431212a074a38ac71508a2441c34d44318cb20e0c2c384c1098a10c4a1f867d03a64264113910504b2515a33ec07b010211c2218c4c10d821ae42569724870719f41c184310dce16e4b618c112e42414c73e4c11982216e43738707212930462608b34886345dc21885b90ce63a24b6187071e6e46f450f88248cfb16e49cc86730b0e1bb45da964d2c66304c33e86948c670044849444783ee111c3198659095a24649a691890b663fba34bc4ab193518ce319934d009607dc13086970176031460846338c66111c03f81f72b5655b490d956325424312319c1f721d618cc34a4c1183ce0aca223c4472b5519de7d091f6888f19dc223858901264d347419139009e489cad3467783ee30447f790e70cee0aac34a4c118d2e1c742238093269a4d7c853469783ee098487595ab0cee193c34944479a12304439981f7088e0984ad586770d2d)))) (q (q (ReplayFast.packedGroup 6 0x1cbc05d874709e621343f7812f00a600040068e2f01da4044444901f08964a3c212826b04ea09bc30b8ff11a4a4032444c0531c5e1da4b22840708b2409c381801112d5213639786872042033405e874f10121274229844b203a407c68b87692046100471780332afd1d1e81281ad00e61a1c810847b0e5e033442687ff29a620242a3849d0886112c3a3484d8e5e014c7178933080e408c45781531e591cbe34390210e5e408c3cac3f1204d1cbe1f18687204202f405b8d6d204e0fd41f38e2f203a03b407180eb00920dd468b936920223b3c7e283db09e6142427f9025035a3d9c02a8795053a40a42f9957d0e5d1e56343902108f601cc066835b29a6110c22585470e8f434c80f472f8536459c80d471183164684ae346cb8e52406a344d5a320391a1e07a80ef0bf740442f4d1751c5d15ee1f790268a030fdc81344fbac4a4072217d33f1f510ee62b18764859f4c44796427782a23cb2107d58f21610406404930a8087010c08082ef04ee023c217820f1b660b3c5f840438772010c27d825302020b1c3c544fb82020bbc13b808f085e083c69182cf192d12c616095168773083c13b810105de023c21783b9059e2e9a13bc42f020209dc258810100861c446d983b90bf60d1436c82c70f165ba495a44b189620404177842f03a61404383914689630404217827784ee10cc329871106a215ec33196c50c7a16341289135253a59aa13bc101085e010c5b98cd325622a52080c4b104ee0404107842f2a021c242b894cd19ae2d840e98b5a8963040421780432a022c4c25883490e1215c416394cd16c2581494a968489630404593427796ba040625894a9041e10bc021826b020200442f48ba70ae213ec64882770c0e094c64a8f37192d0406217820f0ae2040427dd1d90cb2024c59984ad122e28740b8952923a104062b891d909f61a24107842f128e10cc021826b0e1219642b88d8d1d82111c080863d0d0e2462344c043174a325c6fb8bee89f7010c27d85e90d9a205ca02887d17d62e843f6971e8bd32e9c1a48bf089f7010c27d8ba704a609da27dc0430d9a205ca02887d1eea2faa13bc0430e1a2fc4648820b04ed12c6a5484b0897f502c9b144b18962140440b887d0fda36cc021971f077112c600894a90a0110be3ca842f1ff2010c16384b113aa004440b887d0fda4a8c2f444b1885e3fe43ca8043058e09ac107871105de535404787e724d6205cb0286111e1213ec6579494885f010ca4587090ae210bc105945d09f510be0218795058e10bc48785e91be6107c3f492a2885f010c3ca82c70e1a1c44a5489d5111209dc12885e919724e6478442cf8e12533a080cb6f03ee3a12021c2cf008612fc21781010f2a522c7fc820f0ae217a42588be923b20d24312866318a60b6c3af91bd1a3112c63ca84bf06921954a458ff9041e1c4440b8e690c4a21f42c686630fda596c1b287490582025c1098292820310bca4585470f2a0b3c7fc8043097e083c0bf8711011e275430b86d30de221cc438929b0f8a17a41a291c9212e557cb0881012d3d10be16780430e5e1a240e9820f013a15c4388850117e225bc5b08709174e2c6c16a8d8728320d644268213041a00bc96695d7085e1a3c25684a90962549490f962700d23042344c2cf00861b2c4b78747192e2e9c2808bf10e5e083c04e84bf06920b6ca0c875f2a1e082410686891a323252426d6ed2d960944160913d065d1d1e280872f041e027425f9227070e1d1c42687ed041e2e9c5f8956b03a236a23a3c50108661c34973917719291b2e16780430e5e083c04e84bf0e1a1d1c6d986cd102e21cc42288590d962fbc219922722ee0e1c91e8bec8e8f0b3c021872f041e027438687470772246ca0c953b0412084c106924f1a322e8a3a3c2cf00861c4410784bf0cd7205cafe834910e621f40e8929b0fda452433583648e5f083c6f084bf0e222fac6488ba10742205cafe834910e607443a3929b229219ae160815b2a36487a25fc4bf1bc2324410784bf1ff2027428081830cd60b6ca0c8607192a1b9ca878213041a562a335c4bf1bc2060c3038613192a58e41e5892889af575caa9802e897f083c2b880110242195425f8db30f2a378404e843317d611c430784ad2c7112fe00884bf291637840e985fa897f12fc3088de109f512fe09080111bc2074c5ad8a951742225494d907e80870b3c57e820f221212fc5538abb0e220d24366872f0b1a25fc54c892d0022198c24188172baa5b14439887110fa06b457d88450fda23a44738ae30cd619941b28af90592335c57b84d721c24bc416c82d700864b1a4bfc2ef011e352c35e89968e5f0b3c57e86cd221212fc5538abb06921cbc44a929b12ca2a6483f808e92cb0044734494782e21344b204889868a17a23cac97f178117a68358b8486af19541498889012e331a167c5710e660d5c9828709059e0ee6b378b8c859f083c2b893050e1236cca4586bb06921d7c1dc8359093637c403282cf2a2d0ee635d86af06424454820861e86af083c8849123097d083e10783b91cfe08041ab85e88af71b6438883510e5a225494d966b1faa49321dcc20f14d64f5ca0694f306ae17a404785b3132e5af21abd40d0e12451c9eb420fa81a1c249eb8571299a17a4008881710fa1fb4107857b2d7a5c7ca79420fa81a1c249eb8571299a) (q (ReplayFast.packedGroup 6 0x46d48138183007e40747968b9f01e23f140de886706ea00341969023009207e60aa8e2e83d30fd48134107a04e000401f901d1e6a4e82072c0d501c900fe000803f07c60fa40368e2e807f3b3c2298387093203c47e2803f03d246d408341e981e23f140ab845301aa07a41358a1483d303c47e2815708a603540f4817f03f107a60788d771f89041e80d807d00fe02047d4900d08da0cac486403f8bf63b3c08380471fe23cb481385cb0162114c01f81e90fea101c1cd84d9204507a60788fc50eba28d40f0c17f031207847d441dba6e23d9a0abc47d08f640a4afd9024820f0004032410188a64362078c2771c5e3cb40a9902301d7101c05840e3864e3b3a058c06d000303ac76780e31c5e039c8088101204a00047e2868720421cbc078900d01620a0c72040f180a601dc3a340b1859e02ec05840eb82020b0a072d4e30115000616780bd017202ec68d80f11d9e40440ab80008163080c130400181621d7405c80bb017a346c76780eb1c5e00cc0008687204203346808f03011a407480f844324ed02c679680b9017602f468d8ecf01d638bc167872f2416501c0a381551ece003481140018a8e00040588fa901ca3b3c0c48f2c81cb151c0588fa9000203947e281811e5902c6167800102fe127a006c1070a124dc2000c1e91d9e040400680b100010036066868720421cbc080902508f607a476781db1f8a09d418a901d059e1654279800d1ece041c9b842758f9e203c25141db83d23b3c34390210202409423d82cf0e5e033405c81ad03b6406c13a8f67062a4074006859510724754ae38f2c801b040481280bd00190c5622981f9a9c628d20edc101204a06b4343902103a20b3c06680b903f207640ed8363202203b4717911d2c42041c09e830d8a12408a0fcc101204a1a1c810872f28c61e920f4c68720420404812847b059e033405c80e301ce039471790111f8a014c0d681f904ea406c1b1829b03b61e740f4886d0b2a10947d44275820e45ba0fcc0e51f8a038c0668f67223a40f43d0920b06e105ee7fa8fa8820304040bd415784d609d41378ff1201a07e413041018d0e40842798101203a0c3418a8e2f2d421d3c8dc85111ece055c80d96a71e590c5618684f3019a038c0758ecf1f8a14447b381a90e223cb2186c30d01d63f142818511204605347b3430d9c5e140c2888abc820313cc3439021020202cc23c901f26d214448118f67061a0c543c28e2f157a12923c2d01b0e5e1004b8744a5817a02ec05b84a51f8a443c46344a59c5e0dc43a7875523721e8c41f9309089e03e49908fa886e338bc39794071d9e039c463430d8d0e408408085111ece4da4811847d2052409c279872f094a38bc55e81570f0a2004297801110d1040608085032045040608084a51c5e0dc418644a5859e02dc02483752aba459a186c101059e38bc2528f67061a459a252c6872042055c41e878482af055c7e284f322e236da0abc4f30e5e02f405c80bb1a363b3ca03874f2372055c7b39309247e3ea20abc2cf061a041c6604101817a02ec05b901b02023b3c0ab8fc501d6443c808829b0a06408c25281b511511296717805300e61cbc06687ff0e9e0dc4a034157a036055c71784a522f6408a252c1571c5e03b48088363053606ac0808ecf094a0534454c5111ecd129603988a914b1055e0d581011d9e01cc279872f019a014c01985032046055c25295950e9e1d548dc87ff0f460d2c65f844f22da3ea40bf88899a1a3d9a080c72f0d0e408406680e301ce039471790111f8a0d8c0d58503204612940018100894b055c92b9594859f0b3c76780e7094904060299069020120f63fc930a901711e480f45e9a0460dc60aa8f2c859f0dc405b80bd01760b3c7e2910f094b404425285e8859f129471780331016408c1b8872f0d0e4084aca81570ea21d548fe87a3197e3ea4444901d059e110c225883c91131294717880b204600cc39795950ea247f4343902108a60b3a252c0e301d63b3c7e284a503163cb2252c0e31d9e1a1c8108889203a114c39780cd146a1d8c3fc84a4911303b41b88687017a35b41ba84012a820f6428585f90d2921367d4883dacba407a405c3710a0605ec1b848059f52151c3b28f668e8f0a5c953442589e656da1b8d0250e8e201480f837d05863b3c07180e720220a7414b9029201a586404a92bf1c810b0e8128687204211ec16187630ff21092161d0250e8e201480f837d058638bc07680eb20223f1414e829720524034b0c8443059d0b0e402901f01621cbc06682c3202203c47e28f2d02a2062c1b8940685870df414e829720524034b0c8443058620f2402c687204211ec402880b23fa213480880e701e23b3c7e2844b059d2136343902105360a5c80d884d1d9e112c8ba8e2f01d60b3c7e2484da01a038c7179027048a3fc414192e2900b1cbc3439021019a12742258ecf01ce3efc80847478d0e4084812847b00023b3c07180e5084a38bc0298fc50d0e408423d872f019a2024097886d02ae44747d49299204504be029880d1012482c097800300c1109639786872042033425140018d0e4084812847b0e5e033405e807300023d9c02a81b70ffe1dbc4048805093a110c229844b203a407c86985470b2a003627984f51a2e408a000c0bd017602dc0008fc501d64a7c2fd400180e61a1c810902508f6) (ReplayFast.packedGroup 6 0x3f140d6837d0876040430b8295008a57a4017826b04ba07acb2d900d04ae2f5c397440b83d23b3c22d90d285e3116c93041e983d23f141789025085e07a47e282f1204a3cb40c58015204603f40d3871103960dc43ba8ff7081640743cf90c523825b4a1b8c7a1085107a6209837102024094717902303d210ba1bbc17f235507a61be80cf1e5a06243b981e900de40721b8c371016310140584371807e407424690231e5a408400a845302fe06247d481bb21be3d9c1b892d920490dc606a847b09ea1f3a178c41302023cb401d8009000203440d6818b18da005422184050b2d0366000845b05e210148138e2f01b2404432e894285e3116c2cb42b78e8e12d2137c403080a0406811901f1e5a38bc01a800902025664810417b9e5a06f40e1817b1f8904068118e2f0002040499690231e5a002480e84d921a635cc4f641019e5a00d400480010886116c22b8ecf203a0fb4195817f031606247e293791f51022e00a849f002a3cb401d80090656501c42084430ea2464c0459011009e1a2c8cb85d907fa0dd424395752199022e135804f1e5a00ec004826f201a4d340fb85db0bb2045c15b826701f2567c31c403386ee4c4c8694015a0420354796803b0012022c8118033203a0f9426c8a3502021d7400a82f08067022c81190211e5a00ec019901f089611e43ca80e480670dd4045902320423cb401d800900de00cc812847b01ca25c42218e2f21a601242009312806701bc810800106e23f14019842486e301bc1ba8001084a07a60408f2d00760024a03832b0886434c613854706e23ea2045d02103d21d8c06a8f2d0076002420385030a1240947b383cf01f61df48fe9193146a022c08c901d08861354024891e8ec707a481080d51e5a00ec2038769203e112c23c808b0ec61fe425041e9a0423cb401d80091c5e332480e81e90656112c80f82cf859e0ffc3b441e9a04207a471743cf9e5a002427985092d5a3d9a186c00108be02041bb8d81230d0b3e1ff84f31e5a002403796890a1240947b381b71ebe43ec3aa940722f638ba037c3e3000201bc3c283ce80df0f8c0009025061a01bc167430d87c60ddc24687690002200486985470abe0c3425a9020861b13cc7968009093211ec18692fd1ecd0c361f18509061a355402483be90030f8c3b484f3091a0004221845708be408476780d508f61f3c7b3806f06191f3e0398f2d0012000407d81b71b923d7c14a877d1d6e47f49888fc4859f38bc3c283e30ed213cc796803500123ea43e7844308ae117c810830d1d9e03547b38189059e022a3e7cd8b06ee12343b491790b72434c9a58d9d077a1c7c6bf478587c60004b44902307e6408422b955a86e33cb40c480fd0e9e1d4408191fd06e2059a3accf2d1f52062471780cf0012000480e8cc90ee6408495e902286e33cb40c48001036606c4812901b091e48ac896837089f73cb407d818b0076002447995c688173cb40c080fd0012408c27d88df1c5e102c80e47479e5a110c22d93111d9d10a60008d8f090a3cb43c784290e8e40446e982af222d1d1e0d3800901ba0762397c00905620af480886fb2035102e1bb804908164c5227dcf2d034e400c810871101ae58843b984fb20491c460d38f2d01fa3d9c3888e2f01ae21dc3b9878f203a059c2a390c48e233d9c79680fd0012456c80e88df0ee246e498484f321851bee06e8c168df3153493a46878886112c1df804d1d9d17ee7968009039607040e38f671f8a3ea40c0903c855b0ab446345e9a4b23b3a2cad6a1262e1be2112c4930449046e71796a10ea2464c08d44a587d6409a01cc0392b290f3e0378e2e8587117c80f847907c61004717902701b60f3c40487ff052a0b0c9d0449fa2b638ba212cf351c5d0f3e221845f10161272019c0cf0012501c0198755204a1e8cb634371a01a4784808430da04238bc1f9830c865b456c80e432ba80e033c5fd43299c5e0024a0388c7129234bc767403381be002401994070ea21d548fe87a3011642cc65f844310990c56427812f835a037c004880d101e04bc90587a3280e59a450b8ecf058a3fc46979010859f1d6498442c3a3ea2522141d20b04ef4bcc8134275888624e20fcc4f309ea0f642499024837300244ee4107ad4211141b792c10ea1018e2028e2e8013018c71780090bd103c63459010801303c47e281e301e23f14004902100c638bc6b694730b1245d4658901080c700248108cf71e5a408c0788fc5029206e47b3400d880a4962004c009064e3cb47178107203a0fa406d80f11f8a051c0aa8f67204614249b895b700563ea40068ccf2c8a50bc812901f2052153422293432a1221aa006c0f11f8a38bc0a38f67037a055481185090282041c80e800d26e207e46b68e2d001201ec24c8001079e018c2fc8203a25a1a520fcd5b71f521da4639901f092640942a686fa820f03c47e28d6d06ea3cb40a381551ece408c0de850907fe4da40a095b71c5a1da49a990251f5215bc80f854d204e00441fa8da1183100fe0008f34801300247b3803f20460524796403f80123d9c01f901d22f638bc0a38f2c801303c47e281071e5a3b3cadb8fa9031206f409e80f9007e407400483ff080207e48114009960e1da48128009203d041e0788fc5037a00fc80e8001020e04ec00e8f2d0a12408c0aa83291c5d041e08380f11f8a))) (q (ReplayFast.packedGroup 6 0x4045902917163284767807d089a2c44070c0fd1f51022e7968089203a010481281cd000203642448dd5201a02840e88033203e0a8c0458ca300fa01ec7d4819b17563b3c44f844d10b9022e8068033203e188c3318f2d2046407426c902707d61014b9384f119aa3032044c0d9093e0284811850101ae3cb401a9025039a000406c84891baa028481195950ea247f40708ecf03160224045827281c31d448c9874f0f663cb401a81cd000212246ea900d0066407c004807b10fe1cd4650826b02fe40a4ab88013022d036605090231e5a002481080d91c5e00d44b840d9a042409400a8ecf0236037c000807b194240a40e68033203e124c06c80cb1baa0a54157900d202247c44088a3b0fba407433883750802322a06cc03300022e2c0e68dd5240d02860509024802b3cb40c58014814300cc80f800900024da480e806f2042037c05083e3080e38bcb5080a58eae1fe44d440a18a06124c1ec837f1b7200cc05280a101575cdc2cd40a58a06150a050c71d23f101be2818493080612d41ec8db90b3616049b592b90a7500ce796803300de3f140508ecf0316005420180a52d124092052c06f1f8a02847678f2d0316005424280330002100c05283cf0efa47f415b40a180de3f140809025035a02ac22d902100de3f14080902508f6037c22180a1203a0024070817f020603643a788092d421274097ce2f02370f8c92c41038156116c810806f1f8a0404812847b01be110c0198f690ed21274203812f1c5d04060378fc500663cb4b44850302020f8c2038fa91c5e33c47fa40e180de3f1406f800901c20762080c503038e089207cc0091141021631a8084815700cc0558503015601bc7e280331e5a3da4869876924c2151c2038fa91fea38ba055c06f1f8a02ac81080df014240740049025035a03840ec817f1a2238bc1f4831481c3028480e803300121e843ce920b01b25a8471784070ed102ae019848506fa254c2018d8b21fa252a037c03300de3b3c055845b28e502ae050901d01020024000902101c202ac717805301b65a843a7810301c612341be9645204e03e47b38101019632dc75b81a5037e40947d4919f203611ec43682a905420d3c814863502d6151c974410180020024040902101c202ac246964501f23d9c050901d1c5e5a8490580c5204238bc06d80530002040480d81b52bda055c6e991db2019040615e820281f306f40a082ad068d038e79680f901f6076a070c0a1203a002406c874f2d4202ac71740d9806646e428183cf204902ae071806f80663cb40378cf703c20052037c06f0142407401980091c5e033c2819025079e43ec3aa827680df3da401980a11e5a01bc7d48189002a33dc717901d0082002419584430eb101be119902500de0296209826f0ed101be019806f1ece08cc81281b700aa01cc0009021002a03540bf847b091a1da475b83e3080e0a548b98328814300cc18682cf1d9d01be0829370806707a476780d9008a01bc80e845f080200ca037c0a102fe0df424680d900de3ea4052902503663cb407e81e91d9e408c00488df0ee2040c0b385470872116c8108ec9015502860f48ecf01b20114052902500de3ea48118f2d00120004050845b08be59b4810901d07ca1364070852d0a6213cc27a86ed1ece59cc86f81811f89038679680fd0012209c8c988df030202aa06cc0a5204a104c08040ab8e4e3f12052c0a503d23b3c055809d1e5a01bc7d4800101b206048678fc481b307a476780a50156027422f901d00020dc47e28f1f196d02ae796902303d23b3c052845f203a1364020845b20420f94221806f1f5203f400480010156027c0bf88df0ef21fcc1cd85c51a060bb2055cf2d20460024022811a814b123c796806f1f5203f40f48ecf2046002400080e1203a036405280a32bd205fc0108e2f11be1dcc21c87710156151c54040d99e5a038480e8041091e01bc7d481e91d9e408c004800104d606640108045009610e4a4c8e2f1fe2151c30b83ed1fea3f1465b829504ba40340f682570f6e482cb50806101b240820ccc0e1203a15842478f2d00de3ea407e81e91d9e408c00480011ada02840bf88df0ee2040c1b88fc503320bc46de8be9070a151c0b381af03623d9c80d831308350dc6796902300de3ea407e800911be1dd40d38ec920420dc40e5871085e3195430b817f0ac2123c7d480810002067465b81c104ba4034653901b194218ec54e8e17164a55ec1ac40e183d20c34767406f80de40942b181c706ee0bc4810902303d23b3c0379025091e158c93c901d1e5a136402080e11ece58bc0ca91ff1f89038603783b9204901be178902103d23b3c811800901c2102c0ca8fc5035a037c0ec87a50ff2109480e806f109d109606f8009035a07643d287f907ca213a205c0e103d23b3c209810120463cb4688845f203a59b426c8a6e81c307a4767841305e24084080902308f63cb40bf8d110886117c80e83e501c2127440691d528022222070c2f1204207a4767817f01c2594c80842f183d23b3c209845b05e24094205817f1a220402205c40b0aca07a476782f1204a116c811842517be06ec68887351f8a38bc77a901c884b102c2af8d731ada00040f48ecf08b6408c7968d8f084a4d6439a93d5203a2b1c26c930514e9109620581e91d9e0bc4812845b090a0204209819523a2) (q (ReplayFast.packedGroup 6 0x3601c8403008a407400581ad0066407c7968009001a0224767400d80c6135401c800d0066407c005847f035a01e40008d6d015a14241e78f6721f6015405087da815b26ec01084691272119c39087330a7502262268fd080c70034022901d0066407c005847f035a01e4004806301123b3c05080ad1c5e014c14191e4815b02242f440a181ae229a044c00d008a4074019901f001611fc0d680791e5a03440c5844d01f20362031c03903a20224031934f214502260bf800d1e5a011480e80410066407c005847f035a01e40048e2f00a6035c08e91e480c7011480e8033203e002403184a924b23b3c22689de80c701140198001096a19642c4925908e500e60068033203e011480e800b08fe06b403c8f2d2046136401c8e2f01423ea4056854700c602249cd967d094a00244ec40638066407c03c8045203a002c23f81ad001a00e403140ad8066407c03c8045203a002c23f81ad001a408c01c8e2f080a408c7968033203e002c022901d01423ea403c847f035a003401c8e2f06de000404480ad1e0220dc6bc8275084502b60e1858d006635b42798dbb090e26ec1ef837f1b863d3cabc40a181fa06042a68ff7261e4e12006c001001a13cc0508e2f080a3c72050c2950016028405683e31e5a000420184872046409ca0081831ece02cc06540ad808a0164056800d09e6000424389bb096a439429e40b38066407c0e1962b02f502b6717901d0012408c1f689dc801b00347b380ad202202cc80682a30d1640a2059c00d1ece02b4808829500fe1a2c81482a92036072467e40ad80020a6c14b829d20364034814807f030d003679695c7014238bc27d800d1d9d028687d8755015a011480e800904ed011600581ad1e5a002402280a107c602cc7b380fb01e2571c3be91d523261e8408080ad11fa075c811915b1c5e00d408c82c509aa40442a2868f2949040600580b31ece03c479680fb01420f8c019901f08fe06b403c80091b924c7c06b9011118638ba078c4f3268902ce050915b1c5e409c1fb90230a124d12050c045093e002c0d68f2d001200d406b8cb2811700d4aca9213089d0116796817f03161cd4767400b8066407c79690250142408c0058479204201140458e2f006a56543a791b9016640741fe8b0706ea3d9c0fc95c6816740940508033203e002c23c9021090240a402290231e5a022c71780352b2a1d543d187510f7e1d3c3d980b308ee000426c836f072e110c2268417082a3b3c7fa807b1f52071c61a80cb04b64034397901102fe36fc9ea8ff0811740940508033203e002c23c9021008a408c796840522b6407426c8089039614445c189bb0e0600ac9499027181e00440a140899e5a408c26c8033203e00247b380fb24b204047674045a0461404717915b094a4072005c0a12046002c2808e2f008a005408d8ece808b0284811800b0a0238bc19680a120461294005c08b2052022480d81ab0142408c8128033203e01e47968001001638bc01a80d72b2a05ac3aa82a10f4617ec61a400b811640a4044901b0142408c8128033203e3cb400080f10016011414d82a1202230d40b181c71fe23ea407e81810206456c813901d0b960dbc7fb83990fe61de2081cf2d204a022c81480010112406c078800b008a0a8461a81c71f52060407e81ab0142408c81080151d92055c767400b8142408c8128033203e3cb402a800b1ece04bc81080151d9e045c80e84d9088a040a097c0551ece14448118f2d2c4a10144dd901d2526136449740f181be03740974045a04a022c81484970112406c0d58033203e01e4796800124d21ffc3a2879d01e23b3c03d804502ba05fc0c0809f1f5209ac0e380cb056240441b182ca82bb06ac019901f00f21ffc3ce80090df6593c097d0110d164082078c1ab1e5a00240c580150df603c2045c089203606ac05090230066407c03c8f2d0552022c80e812f1d9e00ec068801502ba127c0b5c05302d50576796812f1d9e062c068808b203a022480d82a90356028481190250066407c03c83e302ba38bc02991e510ee2c1c7b3415d87c6022c344412f81164074050902302ba04bc00083f320421194996415d8112406c15481ab0142408c019901f00f23cb40ae8e2f00a600d406b816ba2e656520aec08b02af407408bc40124b1022e044901b055206ac05090230066407c03c8f2d00120e1c26c80391c5e022c02a800b1ece0404767811b0206110c2228d11204259f4202892e820700cc80f836f1e5a010400483970fe21fdc3f7815d084604642a3817f03024e6c7d44101889a2c42045c033203e01e405090230112406c0d582a9007238bc796808b02363b3c068844d01b35aac954408b8066407c03c80a12046022480d81ab055200e47178f2d09b20e1c812808b01be034406e90211d9e40440228289204e10143b389311fe217942788912811700cc80f807903560aa401c8e2f06de3cb426c8041001247949548d1d0eea1fd48f9879d072e110c2268ecf008a3444af4817f04d61bec46f9011002645acab8900c8073014c1f680d722e600e2044c0a120464094019901f1e5a00040e680d9091237548068089203a010426c836f011638bc02983ed01ae00e43a7875124161fbc3df8397089a3b3c03d8ca12052297c42481a703522012045cf2d0142408c044901d09b24094019901f0012) (ReplayFast.packedGroup 6 0xebcab641579b32201c97341438cca16bc44c93ae825f044c0ea84e0825b04b45308982825b263c532852714e904ae35b8d6e823b56bc2ef411b867e4ad208cd3dd0d21045e1298da2820f191c90841038daa4ad2080c0c101861a0207cc57d0c9a1e42043cc0515a229945de8087058e338c7fd40f1a31e4f2a075c64f2dc25872071d5bf23d5038655783491585037e10f83c281b707dc131946b26f90366090845081af0d242d040cf8cae4b2c1c08fba81675accb678922816312ec2aa408981620112037d2470001018e9128a0f25dd01160448ae30cb601bc3998b49179e01143f28895275e198c34982c125462e32022cb49179e01141a680b318be1b1c021929b171a0cdc16a832f0f6a09449cc94c8808b31840598c5f01122b8c0228062816702246f08ae2816352a40374045979e2d249ae959b18c2022457182150426317c30380b100de534402240b198c2317c30389ed180e01ac02f8e3880df02c462f8c65014a074c618864916922f3c021861100de5baa058cc6501121bac57140ad869224b2052cc6501432f3c0448ae3014200445c6806f2bfa010c908808915c61924618866b014a29ba050c6eb18bd022e008808a81132f3c0448b49171a0d1402180ad18be1b1c0508382815b0b1c0448b49171a0d1419e86d9256a1e2c331825104a6587463140a181122d2419e826b0c96191c3268c5f18c630c40568c6526b61cccab6956308ae1b6467282c1014102b63238c630c96317c0448b49067a1b4c16380a196922e341a2878b06ca09443f1961d213a198c67d4089a95202840448c630c96317c2d9864d186246246328011067a024c40b8a6f10fa1fb4163836b014b07544f640a198ca004419e808b80864842044c33d0086185c32394a917263192031cbcf0c0e196c2f386d500c63194b02887d0fda27b45c68043066e57f4951928103aa0b043248a6f05260274618406f866e2e32031d1150e6631845e78b490cb61b1c02180631ee22e32031cb49179e1714a6486491b1a30c42c0858918b629bc8d78b8c80c30cf41638053869a4ad2023cd071dee52bc2b4404593da315c5a48125069a3db4b1e9030807f0034a4995ad292a195c1d9803f008a25244f0813726190116ad685b7292a524c0068045121655643ad4045a9a20de4a4a8c952b5a1adc35e935b001a308c02280c1018625d4340866512550116a4a95ad0d7a1adc611803f29a20de464a800d26b6524c1d986b10d7e34d409b831f079a561c4958665192d00fe00695ad0b6e5254117894929a20c8a01cc039007e39e4120900a807f091c1218e2a807341647258245200100d68af831e801b003420094928067030406196b30d010036200800c802b2c6c7e9400d87a2011c032816301de55b4ac4400b87463f9a004c0bf038e2cf401740018002407401f83fd204200cc80f8009007238bc1f18f2d006a036c03087570ff211e42514001802a408c01f83e31e5a00e4717803500163f14019901f001235b426c81072042409c1228ff100021d44a0383291d9e231c025800c80033cb400a902309b2002401c8e2f0066407c1b7803f006a0f8c81382451fe2002c7e280010f7e464c1cb8443089a3b3c9ea817f032a038446f4015807e0f8c01c8e2f0066407c004840307fe408400a901c807f00e4717803f203a15ec0dc403f86ea00fc27983d9092640949a2902128aa544401c8e2f00163f14019901f001235b407180452b6e5be47168fa90ade153481383f513b501162499025007238bc27993452042036c81484770bce00cc80f807900123d9c0db8053008a404414e8729225e406c17789c680a700e471780db205200cc80f8079201a481c151926f0fba19c2022d029092640940058fc500021b2c06380c919ba4ce4140902c807f00e4717800b1f8a00cc80f8f2d0002409c01f9021090e4d140228f6712aa3b3c067805307ee408c0379473204a110c23f81b7079e1f3c3be8fa923821be2029cf2d01f6409c0c180391c5e0024a03874f237204b4b5381b72036409465188c6808b409c0c1803900163f140de8b07008a384c12d88c6808b121c81381830072002c7e2912d118d00fe8138f2d007238bc01a8033203e002423c80db07ea331201cc03f01d6408c05890210066407c7968009203a01041b783e5088a13641cb87f10fee1fbc3e185a50c2e409c0908530802b5a8406d80a4801b0a24652400b8016003481080df002a3b3c022901d0002014c2218d1502fe00e42c681d10066407c79683750d0e13542c38d33033a1d947b39467006a229a029c00d002a3b3c01c806300a6229a031c00b001a408406f8033203e11fc0d6807906b6003400a8ecf008a4074026803900f6002c81080df0066407c23f81ad0012000414a80631ece0224814829d05464044806933502fe1284a7681d881130dd42cf849528aa1b942f98ccb0a1a3a32031cf2d01f6011480e800d0016408406f8033203e11fc0d680090942203440791d50f46571c095940103ba13cc17790230696345c4e3901a808b00e400680151d9e4084019901f0012165445340398016003481080df0066407c23f8f2d00120f8c01c901d00820dbc2228595093a38bc40684070fea587c811403987c6003400a8ecf001640840d68033203e01e4796800107fe10048118e2f00a6022c161817f1a29))))) (q (q (q (ReplayFast.packedGroup 6 0xd0407c40458352063458981ab174206bc5d3873329a201145c88b850c92046c5d1876b03c21e0428b8ba5137a022466181e90b5604941c9881b102a204c3e285d50472388c179411b808a2e140d494d11722179c2d486070236022473d851d137906be0d58ba1031a1bb410081d303ba2e145d18649278e493c1c3839304125b7c04441ab831a06d40d58ba703ba41920d5cde1154e06bc16382170356063458981b3035106d66f081ab031a2c4c0d48aa7042e0b1c0d79211174e06ce6a180890d9250720d5c18d0352010c6a18ac9174e5ae49c88a3f011d06360d494a9174e004440b887310fa1ef43f681ab17420de43758209154e085c16392ab035e484413e8043031a2b2452141af8352191c3268ba513262e120d5d14505b64a3416d82eb29522e9c008881710e621149788ba50c9e26f443e87ed1062498c36681a9123606bc52194c525562a9c109820d03562e8c2d485d326560e1c5c284ad22222e649c98ded011106ae0d4891b0dce0f442dc928717325ae40d541af80224bc45d2870705b606cc0d781b50b4e16a436186e7174506d60d485d326560e1ca018b8483672a9c6579363174506be35e86b305b6246c9438213041a2e6484c8b170112010c2948b91198602c45c241a9835e2e9c0d48efd16fa06cc5d186090d9e1bbc43e87ed027e0de410a8b73154e024c4de94c5255506ce0d481af174e3bf40218089027e246c97f83871a72583c4398b9124c64e5c3848d7103b906be0d4813f0e6606bc5d19495036a06e46fc41af96fa18342f381af137a04fc399865703522df402f81bf1b2e06e471441af8412567409f41a983662e9c5be8615035e070c5d186cf0dde21e43d7813f0dd60de45b98aa704120b1c0d4824e8387070c0d98ba716fa18540d7813f12360de410486f510f21ebc37582db043208445b98aa721320b1c6e0805b049d070e0e18ba3036607720e1c1b3174e2df430a81af16261b4c37788790f5e04fc375837916e62a9c10494b2836704fc3998657255e1d84a5481c3023506be0d78ba716fa26f429081d9172106be5be852b137906ae5c891770826514209fcb7d1742184c4de805f027e52a458981ab01120e442938733008a2e14324921503da1eb43fd8ba507f6078432784991746088c0ab9415049906ae0f9811a827f2df44de8b731742184c5d3852b0dea21cc09f81ab070e0e3c3a68b8483572dcc5d38b7d0c2626f429586f510e62114366805f123643847508ba5154e1c1c0d58b85008a0b6c3af806b035e28f491c8b990b362e442a1858f1ce106be2d384272bfe174a0d5c649278e47a45d18185148504fe4de852b24c61b345d0808900860e448cd96bb1f8224d49cb8b85174a2e442648aa6823726f458987331746046c5d092af1722049430381db17222c4c09f8b7c82371ccc32b8d43255e0ae2022cb1303a62e9c399804516fa2dcc08d9445173253445c89151011212e44de851d0b1e226a08dcaa7162653445c886dd24ca198c030404583a62e9c1f1811b154e082c022855927b6075a08dc61302362e941f18b1303a62e9c3999445173206bcb5c81ab011212ec0d9923083572dcc39981ab174607ce9ed8558835f184c08d8ba50c860f8c0e98ba70e6607cc85e8a9f226214d445f411b8e0e2c4c0fc8201174e07845d186db044616a408d88510bdd046e589870703f208045d381e117461b6c52185c5035e4994a8b866305822dcc711811a83f3533c0e98ba683e702242d581f3108a2164b4585cf0ba25ac455383870412342c5c241f38c2e023c5d381ed170a533c71183591b6907b64288b1303d22e8c36d822326ee17b20f4c617011e2e9c2d580890ed6145c0eb8e7b16fa53445c841e18e66193c339895111d61a4a0eecb7316262e9c369808f1c460d642dc81dd17421bac1bc8651154e2c7c108806119a6198c3f3961d24d6118487395bb0de202ec5dc83252312029a0eecba7011e16e47118b7316261b4c48d86110de2189443e86630fda4eb455386550c720df449441db9a862e8429c8b130ed6349c5d182230c0e388c1ac903128f23e120ecc53527e5075e3b58089072226f402f86131c460d6483b917b1cbd06d6399876b0cae4bfc1ff837503864abc0da413f824a04fa0e4d6711381070e30e92ee837f195c79d41b98e661b8437f832129a22df44de805f1d022c4c0da8ba326ba5a1a0dad3f30dc2195c48d85b1244a018c08e83d7074a13fc1ac8e8c835f2e845be8b73008a082c5538b13174621143028b8503a62e9c4228605170a498c3068733288a06bc0448391272e06ce29389bc835f1ccc0d5c8d302862e92022cb13174616a430681ab108a181497885d3170a2e941c881d30e0e011471d8ba68357183411187ad049606a602f89bc834f065490b417b8a7205ec50241a58b5622020cec53903330c8c55a418b8752161429985391d4a07cc74189412652541c98d95a1111d061e1048ea482f705ec0ae89ff030e004430181d30662061450041878a2e14cc4fa92f902f6061c12c843313ee2734438909d2e4626f20c3c5170a6627d497c8873108a05ec0ae89ff13ca19244e691e91312061475296f5140105ee0bd89ff2c1a2804b0a85a70a6627d4368851702421bbc43c882b0bd6280a0bdca03024214cc4fa86d10a2e1bbc439884502d74bc41048ac682bb) (q (ReplayFast.packedGroup 6 0x3d6c0a495551b8d01266b99168806f0024191801b00ca002468881e3006e0584b1c89c301d224e201bc07b2caa2454026859c8037130400d858703420274032804926d60bb200dc01b0376161c02480370cc202746d48e0119da4e0490f40498b0e44dc0328092806f00242c3913706461304967806507820bb4a0f80491c0200dc72041bb89820dd496741ab9322281200dc587226e130496781ab03760dd426092cf00ca006c1e041bb8caa0194264809d1b5206ec9068dcb23de30b46c541df8646078c7ef81618596080483740f7a06e40cc1f78e32802b0d6400a406585f60ec41d7853300121304b8b8d7301ee008c05b80bf00ca04ec0b080b7017e077c011813b0646188445d8201116903de0048a7101ee0c8a0b0c6e1297503de3708d26812b00b432a85c104be0242004c4c10dd20b6c04a853300121adc26940099712002416d8161012a03dc37484c107a20dea07bc6e909824d9438c83d1079233ba04ac4c10dd2002416d81611712025407b82e324720e0467742e3860e3a0422840959712084c16d82f124721ba45c484c121ea0c3418a82e3026e0c7c2c28095004613bc94181c52476198473a902c812b04dc330858505b6596404a431585e20c34330858505b65c0c33e8cb1170d0c3626082db05e2370c0b083c1061a13ba189c2cb20de2944287430d85e21ba416d857f0b0e13046e1816107820b8c6af830d2e065b3c284831e861b1ba409b8b23232a0c7a171c2f10dd213040b082db2472002417142f18e3213041ea84ef05e2060c1e3845085e313045c48719283e05841e080090e12441435b820d2b4633d404e8f7a85db5bcc96742e399ce453c2ff85c285bf421484583e91ced0b463a9873c849f1c24882861f2306005a0b0c2db1acd01a630f915f00d103de89b85350dd235d2048c63b2bce18fa00dc01b0caa1c1c675809716ee5084048824f0b31025626084ef013a54846d4851327f24834948823108e1002632a87070dd2130416d875f2aa230b42e085bf01ee025409b8b2300124cfc0b0831f248234dc31e41618e0e468c976863c81ef1c1c26095510b7e0b6c616875f0caa1ba407b8023026e32b429983db25be031c8d18d37063d03dea54953b0e0e1304aa885bf0b660b6c616875f0caa1ba49b9807f00f605f4b678a9d25ea0b4434592850a1210447c5838712de258c49f93c712b902569b98f9728c100fe59184cd026e1ba45fb81c7007e0b7c2998161012a496c8d54095803a025401f8b230dd213346a682e30e290256015813700462c8c37484cd17ee071c04a80cb05be078c01f853302c214dc20484011a9a0b8c01486612c5e156c2b184712a760a1c07b8e750cf633ba04ac2df007e14cc0b084090dd204dc59184cd17ee0bb43308095267e21ea176c03f1646353426686e9003a241c16f85372a750b7e09b84cd16461ba45fb81c705be35cc9ce42df826e13341e88b231a9a00fc2b3801d0052008c37483fd079a10045fb82e302c20b7c48381e3038e34c407bc653038e353407b80cb05da097418f828f25da117c31e42eda5a63284b1785630c790b7e011801d16463534266802b07a200a47a682cf864254ea01fc03f0056007401180290bb23dea165cfb914090b0e0c185451d4e03f215cc5a90c0e19b215bc3a12e2e5412158d64d26c20a32157c3bd07860134b5442ad9d5a350475842a98dee5642151caab279e2b62131c2a30a2e048437695f104c646b4a8291bf0dd64824901864716d9098e8d686432be2145c090946d0552205c439884504c50aa632182a302424844904833b266d0a8e15482a30a2e35cc02142a98086145c6b9946d0086145c154852318de15d43508e508553010c4fb85750d422792151c517106a147c8a189a318aa010a150c21505cd0a5e29a85390ab90a4e19b954c834f069c4cf41b18642349c29a82dc834f419c55d41898d8e2f420b2d1df1af504060d3819521fd03f683684f305de01f403f807b01023ef48248ef105263e441828301207641f45fc81ef03623d4c07e8189063a059430b8a290f1e48bc08085e70d310a4e7a982ef00fa3ef4938878323161df48fe80ff0102421c03d8ef100fe41248368189007621d475d908917f20bfc81d87370d320dbc2f390cd21050a26022846117f1034e03e807f00f65b3cae780d2850752a40f040eb8e6603aa08dc11b08a10a064768359014d09f6324884507264aea13bc4bf275909d638491552b51045e3238116815710cc0558d4a84e7149c044426f805a4182131cea5156a59f4172855284b714948f34257a5fe0ffc282422f9f4a08ba08fc673023d069e0dd81a680c31b6403042538e1237d209ac4d10269093e32a82de849b15e426f424b8b0e0e7a120c5732bbd088601282208473139c02142338e0e39b2118c6611ab908be3739118844b0cdc89d42038e124d520fcc21915d907b619e949f0692094caec858d2b6a056c315856a83d31ccc3bf92ad05ba28320eec8fb0642076416e41db86922d920ebc2e50a0d070e0088816837f0b0434940eb81d64d6a0dcce81176106d611880008163498c41880b083674994256867908824b5c1ce9060831b4774022411f8b721ccc327811f031a1a4a0d7c6571b9d06ae0ae809283533ddc72481471e790636ae093dc8237496403695a308e901160228b7281f3) (ReplayFast.packedGroup 6 0x47c1a487330cc63eb4075915f039a09540f3922921d1003e03a807300ee0584042800f1b123b6c0cb8927008a35a43998d6f0faa36344ad882d1a42259a007c09911d20114078800f12c2021403a807300ee0ce419987d5083e20b49cc89670c8e348413d93e312b5003e00780f182ee52a409d400f82c204cc0788085032a179c0bf80a9001e01dca5483591f96341c7b788fd03164112099c161010a03c437085e700e601dc0998ed7038a4d0476a933d0a2a062e29b8d8a826705dc099813a82ef0d34936413b91f20d2447a413380e601dc1908ed4823f047c09d40f18bce5912042c1610132494c04281330aca06f48c0408581e218bc04c80850e661a4c242826f2b7503c631b80990e663be4130802d01e241820b0c09902c2021404c816108c205dc1328267019200b4102917927b25912075c0990e6603ac0c5417781321ccc075895b0d8e062a0b0c07500ee3ebc0b08176831701d403b8927042e0114474895b1ad2192c3ec97050e2505de03b80751f621ca47d694a906b10586331809902c2047e03a8077124e01149a886d5023e25820b0c663027701d403c8077124e011447489671ad2191c8e686288133066404c819d1d5e01cc03c80771db204ec772915f25a504ee03c819d00e6026409d818b1ddd04ee0bb81610efe04ea0b0c09900e601e40ce8eaf24823b940cc81770eca3a7c0dd8eeb02c213d47748d171dce071c0e084fd0cbe48920e3c07300f243cc203952f1e4a378a0e0c07300f201dc76c85fd1da23bb42e58ecb21d608f476f418b8376062a0ccc099033a06ec039807901923abc91f8ee5092a01e40398198833b05dc04c819d00e601dc67094cf21a506760ce81bd8dc21b7cb22419d82ee4ea40de8d37033a372c9a081330e0e0a920cec1bb013201d40398eb3033a3ad20dec177274606f438394ce837b05dc86941bb82ee02640dd81c703823abc8a490d2837705dc8b4419d8e523aaa0ccceef03171ca477541778e12160c9824169869201120b0c9250692244204cc65b0f1202643a08733255a04ee03a807900ee249c4a780450112347c6b440998e66065c2378099260904ce9d193b322ad026603c807300ee1c243a0813319c2026467441338e82564c384809d1a7a45fc1348017019236f207dc8d90db2553a06ac909293623d204cd3b304a502562e2806f0dda023c07d80990402074c01b91df012a376cb1c860f01aa19241c3923d0caa51a402286f110e621f4422929b0fda2894104813317da4f445ae41338132061410040fb81aa19240268201013201bc565838f247a061457c40d5809a074c56a806f0b8a1bb406a9638812b131c26184c5012a287c01740d58132183c0e985c50dda00dca3486f110f220ac61d8b4124ba080404c81d3030a312204cc06f03a6010c04c808929b203ec5a08bff27de183c29280d510e621c443e870f108a498c3e287ed09b61a9c35594d50ba608d488640fb83a6022403794d90086171432491e301ab183c12d409980de1bb4a9b804303a62f044cc80892c2e2eda037c0fb013201bc0e980d51781026604c806f17b503ee07d820080df080403780fb8dda0662037c61100dd035604486d11aa2146c69f406f81321b34378804300aa013446781d315aa08040478045105e21f43f68b0d293e477495186250b1a074416086632cb603bc73e806e813304cc07d80d500861924308809882675c5c10040fb81aa1924100804d01f6006c92183d1070e48f455f40fb811203543248393247a0f445f640ef8b060d5c853874881ab0f44037c1d316821bb46248223064601ba04cd21100ab0cdc022404d809a192c13586ed00aa035400881c310e6211407785870b8a0b6c3ef953b0406082474195a70bae02641c3967d03165632077c0d5038621cc4228011009a01542c3864b04d6171437682db0fbe54ec10192c481ab0154026826b0dda03361918a0c8103067421840558402070c43988450c961b34008826b18d24a0402680812d6e015475040818402070c43e87ed10e62114008804d2e3e3a84b5c8055870e35aa026c04d06720112026c6ed04d60154100808f009a19cc9cc8caf00f75934b19950a80ab0044021864b2421013602686cd0086192c26e404d8c960cf45f6820b249d01265638209009208043248011009a01541a093b880ab01345638209009208040088a55067a0b1c0e1845510e501360248a1b0402192456382090afa31a4319404995ee1934221942511722b1c10486c50e261ed43f688730092295c66981c31465012636290ab058e2faa01dd1a72b2100de004801b0092058419180370036078c032800909e609ac2848503007602049e290d31b1630b45088d6a80773d6c7ee81b71e3203ec75e80731fae11fc01d8939019a03d48b380ef1f9a3f4c4c8829b1b9100ee7eb8f5b1fba06dc78c80fb00aa3af401d807b1fb203540b4844b052a02343ae91d51ebe04cc1a9835f2979012601b801b00ca00242608d5f1ae6595402481bb02ee04ec0de804c827701946af9655003635cc2608009006e01240dd813a837b271c87f83750782013c5638b1b1d7e2a220ddc0c7296a49dc0268d0702c206f4191807b97563c647ec8fdd1d7a3e746eb8fd6809b360c28a4049806e006c00484f30092072c0e081c7039a0c8c5d581611e323f6c75e8f9d1fa6))) (q (ReplayFast.packedGroup 6 0x2f4036967119ce1b8c2a1898c8033001c1c0837f004200ac013802d05b601ac00c8069162e3a540e4401980060dfc1be836d004200ac013802d05b60c0c17f830119ce4dcc1aa87430de61ce48ce875322be454c8bf85490e7a1cec07f81ef246e199c17c80410e46481400c8145030225ca003c0512e56012c03b805106020bfc00382db05de454c1ed83d90bce13cc27f8503019600c4aa885f901ee0ad407e805d1f1e0fbc704405d82020fbc02e81b705bd04061538e3d03de1a5456f8a0b1c21017602b83ef05be423482384830d321ea491790fb14be017409840fda10208fc73140cb809601448a983d909fe0f6c03b800706420b6c06585f90d2a56cc074c0090a89032e3a183e708a10316b01953a80a34d4c16d80510ed24cbc00b8d9300a201dc060c3210a8501469a982db0096142427f831f00a20f5cac880b680a3362c1ed8017019207fa025c00700ee0c844df898c800f01dc9a982db090e26ec66f953f09e600c40038051016e012c06082292d2e143409b955105c217e401785b9057e1d7c8c040b785b6142428385f72d2d012e05b8487096a196403b89bb19be02dc243953f09e600c40038051018a0c8402580cb0306327c07e88b31245012e03b89bb19be02dc243953f09e600c400382db017e04e4b4b82270bee17f42ff88b70996142c5c4804b01d2073c08081e281d30c84a9f8eb7076e28140088ea72ac10316243832105b6196c5c380cb02725a5c11385f70996084ca9d405180ee26ec19080512b9e002416140518d1a001c03b848719be54fc4dd84f3006202dc16d805127ba46a434582290d1e5a5c28885092a7e0c8425a81e70f9a42ec0624051800e01dc2438cdf2a7e26ec279803105b60144aa895430a1a10fc3af802e818b3a9cab0801105963fa41f78e1c80a3337c4dd848705b617dcb4b81391a61001e03b8cdf13760c84b6782ff0602001cad9868b1946002475c8ae6800f02dc24396cf00ee337ca9f89bb09e600c416d800700a203140e280e9025a03cc01485bd24665682096c65b205903a61678076818b01dc05b80071376031459192212ca103160288077016e001c24396cf0602337ca9f89bb09e600c416d888716464a0c0178507044231a4096405180ee02dc003953f00a2031403b80b705b6121c00389bb01d20404443953f0642084c634812d09fe13bc2a2412d86020d0c1908d5f055a0edc0968a0512ee25f40089346818b01dc05b82db090e001c4dd8cdf2d9e03a40808887018a032c15e9726818b0b6c08083012a7e014406292ff2a7e084c8738c69273252d42b88321260215147538f59055a281454690a482030bac74c819b0b122192074c01d038a56840ba85832442068a003c2db16d626ec07481c5090e5b3c920810105fe337ca9f84f300620c8416d89392602119c22d80072a7608246f58029099a550c0798dc10b4e027467f85031d4e0c4c04c8e1c81e7132c2d8821a81d30c84a9f848719be26ec279803105fe03a407996cf164600bc025953a81e746f466f40e981d224e4234846725c903a6025890a8063179c17787070eda09d4ac880310e720c0439e86f3053203a42a48adf246e07ac0f795cd0e7503a69209236816f54fc24380e901ea02dc30c9590816f337c4dd82db026602dc09b915f2d2d02de05b8cdf13760b6c079802f1d2a14348af843e81e704cc07a80f301d202e405b953f19be26ec03b832105b604ec71b915f2d2e0bf494b8d5f02ea0ab40968cbd1dc200443098b2a827703a4a9f8050826702dc66f89bb00ee0b6c11385f72a86132c45b92330a0e0bac18282ff01e603a405c953f0642084c1db8a050022455c0cd82ad025a0a2203bc13326a6337c4dd953f0c3e592c03b4133a6a6270492c806d017a0f6c1ec813322be01de16d8d6300ee0c5a099c0bd22be28b208fd35d0561046e1ef967121e63cec06480bd282d03ee2c78b5081e327dc0ea8be081d75b9c5a740d58ebe4262067c20d044e097c10340a98cb2162408d90ba8133026411d82472075026680a9054810b08fc7b240778a1a17fa03acc8d04462d6a039c7b1159201cc7ab88a311e2235cb598957128a3ccc45e4073875e35842748211043252ac944871f0e3a582c20180ce801f1b245d640038006003c43981c3008a241403b892700061b3400788730f8e58443c5823d102d003e022929b001e249a038c38702c9000e493807111d2000c19f807500e601dc1638085013209e438681910f361fac9554085810a000a04cc41f0fd24aaa042c1d51161000e00188ca80f31b1c80b4071924e0114038896d00ea52a448281e118522582038c96700e201d403b80451ad2249a038c07900ee1f544168d210c5a2584aab895a801f01d403b8d68800725b4a548045001e249c1ac885500ea01e403983491f6a3b946d58197032a3d147f0890500ea01dc6b487d90fa61f241a4817f0db20b5419b80a9000601c402184d505ed01c638986411b09003e04c8075001e1634a54807111c2242447c8339249a4a74a3f4071a9520d64038800f267e163404c807500f201cc03b808501aa35a4aa783490fae1a8c36c8eab1066155c142878911fd021603a807701f62372038c00f267e01d403b8071010a0c847d54085921201d403b835911f20d447d6407180ee01d4007933f1a52216c04c8071008a) (q (ReplayFast.packedGroup 6 0x36c03b40878066378405b91a91bb2463cb3a8087219902de0198de1235237648c79675016e021e39980870ed652542d881d723f102de0198de1231e46a49f28dd92cea56c49ad95630e66029c22e8d6e80c72cb41a88b788067195c399869b0d26122c0198d7d0ed64fcc37e87050d621b8c2ee820f05ba456c92a888500c6378404cc359014e558a031d587139205040f383b7016a3042019c6570e661a6c67b86932952083c01980630132102416e88c681331ccc32b812b0bb9018e32b873300661a4ca54869b091614dc1ac82a91add00ce32b87330d261a6c04c85370a6a1b84a52803300c6118c91240338e32195c01980b708c634ac885948d08924d6a05bc6570bba16d49a440998cae1ccc34994a9041e1a6c67b848b010e231c16e9255081255b4ac389c9182205040f389370169021e12b876a802b0b2c00a407d837e507203bc6570236362c6ef83d316fe437490092b280d30464349405d8cba039c8c385e480a316c40289615000d01462d886e700221bb41bc800705b61bac10885e1228a14fc4528f5301a63744b3b83cb0b3600bc847913f2a5e38347c8842121ad013e16d80cf01a9012e11185e70d761ad436095e30c0e5c3c818403b841608242f385c50d8e2a4c58e803b251a1b0435d82d30d7e578c4718b0b066e196c98285710096094419787d92536227438980790fca453432185cd16624a8c3318b390b0a4cec1608235055e40aa025c6d5051a0b0495a86630cca5b6459c403b8d6a1b842ae82e68063179c1a68223036a416a001c003234900b600188028057000c937402980061dba013c00325510086001885e800f001c5c48027004252a474089dd03c640fc01480311c3e3fb40aa8f22805303a42a14027804252a45c48007005200ac0088027005900ae00394a9184100a601094a91712082400389dd27d200ac5de8a65010e07546bb80288057001c01094a9171200449f488cd1d0227740f1903f2dfe387c763810b178a3c8c0aa8fa71fda560c03e81050a8a382c4684029977a29946028ad119b23eda013c1e31d02277498385451d4e16b2010d4a917123a0401080292952024c0158011171200ec5c480071d02231c4ee8027130205cc1808c10805352a404983070dce00ac4a58011000e2e2460d804b0b0600a41438e0080972e24a548093060e1b9c015894b0022001c01d89dd095e012c11f804f1f0e3cc40aa80272069013e3738b892952024c015803b05b60142025d4a901260c1c02586bd0dce2e24015803b05b6013c028c65921761624347802717b23c3a027d4a901260c1c373802b129600440038b8900763e1c5c48e81004e44c47538e6a809752a404983070dce00ac4a58011000e2e2401d8e811f66180488291f519f21a1434591ef179633ca01dce810d5e1c2422882e30e7208f425782d0805752a45c48e81000e00ac01d861e8057001ca54809318362e247408021060e00ac5c48e810042060c01381f5042654f45c48e8100420c1c11486e70022009c00389dd05b6434475382e91ab63b7418289a71cca051c7c4403b88a2455424d801102e500c60088c208057001c79b802b005100b660d802b809a2b2a014cd95177a30ac56881171701008600389dd08a2009c01089e322663a9a013c5430a8a1ba426080091bf63b14a7440219ce641b4a908e050b5a0c14676927f253e026200cd4e905d5005e0d3804d20dd001e00b8021000e568c1ba935305b6006401380292d9e05ba014c00706ea0b6c9a98021002e00ac01483db004e568c00c831f063202dc2fb96070bfe0c8445b850b2a7611248688e552aae02cc2958525115900ae01383752b4600649a982db144e013c5c4402786ea568c00c935305b6008c00e802725925444a2a80c9017a031c8a9831f0bee20941e183bf2aae153c78b402786ea4d4c16d8027005303248a983d71239009e1ba95a30032550c00e802305b60f6c2d88bd3001203cc9114019a6a60b6c383861f04ea0c7c8a983db07b213cc0184017800e0dd49a982db0032009c09b810925921da43619153002d009ead1802b0a1a5544383824e80331adc35e800706ea4d4c16d80192592544401591530bfe16c400e952b17a6030450440198a12001c010813700320dd41ed85b126a6009c38085b10d6e1af400494e92a75009e38086b705b64344a9d40198d6e0dd49a982db01860062010c00705b600840fd82ea804300a4ad1837526a60b6c01080270056143412786c280574b24063813c804f00840148025003e0dd49a982db004e00ac1e190bf19b60c842a092330a0e441413a80170ea61cf46f48d44805700a41ba905309ca441436182e9044209d400b888b233a1d4c39e915f22a648dc9998883057a00ea013c02b004e078c2c3913309d64b24a889153087d009e1ba8025004d00ae1db8025003e0dd49a982db005a0f6c1ec822709e60c6c18f8031005657ba016c029004a007c1ba935305b612348a98017063e0c6421e822706420f74502923906f20f0a015c029004a007c1ba935305b60f6c1ec82272e060c6c1e18321140a3e7c1bc4021804a007c1ba82db0e0e00ac1ed83d9185a0082015c025017a031c2468d532662194c48a40278052007c06f948c804335c41e140199b8a2e22003c007005a00ac16d802706fe00841be8019002e3a541c08b1707be) (ReplayFast.packedGroup 6 0x3e2093c10d18fe014c093812b013a3e4c003412b824e32140e18873108a32140298185187e32043248605249e061c01d4127808a2f8408680070cb632140e1887d0fda21c484e8879105621cc94d801105de1b34362805302fe0cdcafe92a3015a4b4433580dd035a0b04331829d09061a5402184ab0f6a00841288e17188a3222010c349066e54cc19986a905b20b5c0b3879323861f7401085ef0ce1045e19b866a821b1bac6424109acfe321a078c00705b901de2d9807681d70e4401d4057869a012c5774053822e015c08480f1021a049c095873329a2545c14181e522a21dac16086630a2e014c5298a2f270e4ada029c05317c24adc5aa40538086320ca98952f0c86044c69d80eb0d3a014c188412b97c2049c078811700ae0424a8b92650582198c095945316b104ae36a812702124ad402992dc824f52a408b410d821a31fa078c10d18fe045ca5489a30d8e2f8453d8c3f16aa03c408dc6492cc9032e32d94a91b0a434c42a405780ae001c08d83230195046e08d8007007604340938a7d16ae2f8c4fc8c5d03aa017c293811302b253049e941278256042408d89eb024e3a4c01d89cb0cd227f400389ad069a012c4ce8655130e0a0c1ac811f13f6078c07882231f8d04ae08d803b00be04ac529836101120e44293811301e21382095c03b0236017c003812b145e28ac5a381d50722149c922412b8256075453d412b869a00ec08d805f024e04241b387e70ffa04ac53683910a4e0fe2095c11b007609cc08d80430076046c02f8109069a0d9c3f3878702b2044c093804b15c206e40f18e1e824f001c01d810d0212184c53e8b5717c627e462e834d03aa149c089805f27e20d9a08dc03b021a046c309860d03e6321a08dc0070e664abc2ae849121de078c7ef907101e24e1a08bc0571909043602b80331909034e32b8a39095a46249cf83ab21ba16cc33f8da51a8d015e08b805701a6001c256810d06f246249cf83ab0b6619fc882846c81f32e6c578971f17c5034e10080d300562d5a069caad01f2005202bc9a300ae04249e08b93242239f40c182010c16185464380f90075015e08b80570236005600a80d281f303e404740d99ade363406c411b822e015c3bb80f9291104661a882d50fa61f6493587c9113a34e409383d118e1045e375810d821a080463f410d97c2070c43e87ed14f603c4ab58044821717c42f78729246903e61bc82090b661bac96581f902ba46241c386751cfa094436280f90c162bcc53f8be51f6e310a07cc9a30d8a042440b921110fa49ac61787ed2c1e042c086811701f228643268a6681f32bbc36280f919a62efa08bca2f152e13e459f410b94ee2ba427c8c38821329045b8833b14a5041e30b81210672041a082cc7f0203185c04786cd02421bc4439884525e208245c440f7802225949c3952f1ca24bac5e0405798823a2c3258ad280570bbc100802b16ea0bbc047967f17e616e407b805717b903fe5ee8b7501ef34144e7405787a22ed2015c2ef011e080407b802b00ae0b041a686ed01fe1a54b938c8d0b724e645d7823d2c9a0f44609840306b2031c81740ff85de023c10080f70ce6323202bc2ef00ae0cfca6a82ef040232341778baf0fce49ac84d83d105de0804a82405784022a0a015c0f7069a0bbc100808f0da61bc43128e6910e621c443e87c50fda03fc94d802b15164e641289097148900ae14e8483069a185c9e981ad01ba19c4014c7e10fba00a4015805705e503fe4f3836481ef182c36986f110e21f1443c882b0446546435485ee81d301cc00340c7929a324205ec0c7017a1a5a073c47d01c9036e19b83c48197281401d800713ae017c58d83591c99021e0ea900f24a24f4a01dc007176e036c5318b3701ce00ec19f80cb0ab2021c3f289dd207e4f4a06dcb370db20d34073803b01961b7c06d80e901ee0e0c56595570ed60a0c3c4851701fa156460f8c150196533c5ff841d183616ac3bf8089037212ec71a83bd0f1a3e8ca6b82d3048a3a5c73040fd90aa1bdc3e892f681ef2cdc1a685710086032c3bf82bb13ba1574863885281d3032c36386c9183607740444087819600cc9ed8c09010d039e01d80e7019600cc1418c2481cf00ec06595571836190c1418c1e807700ec60e404b8d8e192c1c1403b8bce001c0738c1b0c0e0c241ac803b0096088c59b404b800e4d74818403b800e0d64184803b00960baa01dc00706b2181c065803b200d039e01980ca81bf1f2c41585ee81b7036c06587170e3e4c1206dc64f0e3e1c5c06594cd01b6306c3638aa10c8252a4b87835901ce1e9c06f881301d2022407b82c7158a2b3cb58824326ad03de5588bb31776082c9ab40e9819652a438f8717226e07a44ee855d207e078c7e940e7819652a4b7f81e90085037e06d8c1b0d8e2a8432090c10e262ac45dd87c116d1036e38f871728ba032a069c007011d032e00380d3011e032c00ac007175e0052069c0d315a2001c619963881a7001c5de8b3b058e018466986630fca4a6c5c096390f163774128961d1855032e003963881831dec230931a816f23dc0a396db0351021e02187b480ef284c38d4015802a55b42d986571ec10056003808f0066024c00381e306460052019d4a9006637848c787330cae021c97f85dd2ada1ac495986fd0806195c043956d0066378439992ff0bca)))) (q (q (ReplayFast.packedGroup 6 0xd244ca40a5873a0eb4256803f0882162404e870709923fac70082312a8500fe01f8fea809b015c1ce83ad002e00d40e995f1014a1604219804d23b2135c25380aa8193070c4399263264a0222052c1d3070e070c439926300264c943768057006a0292055c5810e0e2684aeb96411a9626e40558d0d22561ac406481ff063d013612f8e84802f005c0268107020a047c07f85c50d8a010c99187b4820f04240c28105012a004408f88450b8a2b5c026810d020e0e1c6b58012820f17140828ad7012a070c93580ff0d8a041a086d22d2899041609385c5012a004408f884505b60414175812b088e1ac408687de820b013400886ed020904ae2c38203258a0baa093cc010b121714026864f012a049c25689170cfa55740228abb015a198c55b82ea824f001c04a411f90e6070c04a4119a13a076a086c6490b8a19043258ab315ae18ec55186630159005e100801101fe17140268abb008a005cafe4109806a015a083d60115a903fe07f82db0e1e041c2fa928d249d041e07f81c310e60b6c008884505d631a410492f1195e2b02082c2db014a09f456a40ff81fe3342080c6491d3503fe1778094813302649ad40d7831a2faa000c739000200ec30a860d192a0ed41dd865701ae0c8a07cc3a70b62060cad682152aee293496489bb28aa355a06bc22f123d03361c6803a81971c6438b87072906564c0cf40c1acfa46448988431179a266c271409f871200b204bc20d2639022e5648057800e0052023c045008e00d402b858d114a027c0458096813f2814a4f89cc8117022c06540978b8a080477b809680af011c89581e30b3652a477b8e230182053c21a80cd1e35011e0228057008e00d404f8a05019702945448c7b10862fc204fc057008e171401a8011013e26dc4528043139a560c1a4949f29be1684a97409f808e015c01a808b838621f43f68871213a21cc931801105b62294052808b201e2954b91801329ba035c543408b94f248745ed4057a952011e2e2820100ae004c2c0804701160d6404b81e31c46027c06080cb1a1203367ae81491fc5032e2e2820100ae004c2c08047012e388c0f183590116027c0608d091e35030601a80430b021c244e6804b260a267a04fcf791fa6416c0a684f513e9025e1ac8a05064630dc7bc905b02923cfa045c3590116078c7118fe520f63e0c0a689b7135e273425892b680af00d402b8359011602240f180451c463f9482e8d09131244844d740578a8e00d41ac808903c654bc9c38e2302263d1c78d8435193500d68a88057075200d4037d44701a5015e5648035806a327402b859b00de022e1ac808a80df01bcaa3408b864630dc82e406f80de13f201ac4ad006a19842c283a92bee5bf201ac03500af0ea46b54035806a441412c4035806a194c2c283a909e24e6404540358752161432995f709de131c01a89170a2607dc75240358b0a0ea427784c70ca63e2c04b8c9d006a098441180c0806b1acc00f81fd013e02e402b8034812f1b04994408b8752161464e84031309015e09e84c709dd014e35e895e806316040094015802a0254014c029011e1bb44818057011658dc018858723be05949b6851700a6025c0e89545027d025e32a8da90346595404b92db084e51dc31c40538dda023c48180290116015c018801b0d9a1bc443e87ed10e242749b6851702ca58dc58a8b531cd20cdc8ee866b25465c8c2c681d1122a0b04029408b80ae023c3768903011600c60158a33006207544d8408b8dda033401440578dda00a4594802b019a00a4594802b003603fa029c0ef002500c601586cd14662ca419f96371a5900a6014805300aa273a014c03b2d3a1bb469c887d0fda21c43e2909d0646023c30b8053136209c44e7913521424e2c1b2890309060a7468780dd00521514018867080a700ecb4e86ed0646275c02f85451ca50086b5985b30ca20474aeb871d2191004e5f0802118fe00cc0094021802652a40104027833e5194147402196aa009c32d82ef0042179c08f860704460d341ac90308043004c01082831901008664080211906004c3b592b90dbe009c1a682ef0b8a014c0d880570b12022ca68803b1796184c0448bfd06b241da045c0130ed61b7c95c81b10c86145c013865b0d8e022c1048f710089022e044808b21aa212c40e95488117014c04483931ffd015e98280fd0366032a010c0210025009e009873300ae15c40138d8d15ea022c0108af28117181c0a1402780ae004c0298cd30fca1ef490c80830086283414b8de480434ae43b582970085004e64280530026023c010802704d601dc5ab8b9b021232140108013011e009c135805300ee2d5c5cd82d517c60d34a61864f273219cc68985b904a2118419781192b89009e0138021021a31fa013c021190a004c047805300ee2bc2010cc85012a004e009802102023212010c013004232140298027020e022c0498ac90085022e010826b190a03e40e14027802600843238c8500a62dc45cd833d035e022a010caef0026321437581051909004e64281c310fa1fb4438909d10f220ac439929b00220bbc366805302fe049c0958ab911ca2a9419b95fd254602b496881ad053a03742418021004e45f48e0801303e2059c9d8412b990a070c0938053025601dc02680f88257049c64281c310fa1fb45f38b9d2e3e2bd207cc87d0fda) (q (ReplayFast.packedGroup 6 0x1bac01e960510e24274108802c807b00ac1bc82110dd6008c01086cd00ae034c0ae8ccd1a72427c026402d81a60132015c021002e323400b8b5b005359fc022402180a20084014803d004600b400b8caf005601245a1402d807a1bb401193990ce601ea014c021002e00f401480230dda00d401680c71a7221cc41891770086104c219801309fa3162028c0230ce6008401e805100ba048c015405d802e2d6a028c0230b7200f4b6c964d0c0100f616d803c809f005c45c8070807b00f479b8022807b008c32a802d0b721b9c38386c3096e070c010803d0086013c2dc86e70e0e1b0c26891d3019e1d7c68c404f90e242744398831002e004c27e855108264b84689403da3a616e43738707009e1b0a016c3d100ad008601186512d6616e43839495273219cc08e81f70042015c582939f005a0a02010d2ff22ee52549cc81f70ce6097413f80e30d2a115c8628021014d008e0288657011e014437580230e3a15c401e805d27821bac10b405d811e070c5e386cd20960d242f1403d8dd6015c2c480d280470144375805700ba034c02e805106f2084401186eb00ae00f463486eb011e52249e0403d847200f202ec05106f21bac03f805d2bd210840d1405d81063bcc03f808f05b601441bc821100461bac02b812109661144016927d0d2a017470040839de601fc02886eb06f2008c02b80a303f2036443182b302da079a03fc05100ae12b404781c310e61bac362808b0086216402b939f075637bc209807f0f6a21f43f6808301222fba04acf5108210246022971f15f5020e3668057273e023c37581c310f220ac090864727ee2be203fc70f15824f7c2fa4071a84a4842028c051002e323a028c0510242205c43e87ed10e601140478057002e1b14541833b2d7e311c2568beb25464f9c056405180ae014400b8121011e323c0228beb066e19ac05682a300e21994ac18c8d00864eaca1d4071802e145c1319133074101460478057002e070c439929b10b2014403885871d4a00d474182b718d6323c57b804503da2faa038c051038621cc00b86c500861a0c3da4051838621f43f6801700a20c3c00b971f15ed01465d4864715510136ab180a706861dec19a872c808344040094015811e16cc00a9189013100f602183af295500b60798050804708641bc4017802e008c016804d0d7a1b0426284c3158e00f432a820d0082024201ec0950022070c439884500e22b1c10492f124d600b402684c3002600f43628f052dc501c6038820900fd01c601e8095038600b400b8873108a004432480710bad01fe78a804d812a005c016803d0c9200440e18873108a2b1c10485d7070e17442d38da705b621c441080091b5e35ac27687190026145c36186e709ee31da020c07f01a900f60118bc1007a008c01685c50dda005c01b881710e221f484e87ed008201141a492a30c4a0b04331965b012a020c02b817b02fa0132041d2a3058255ac0e892d10b1a48745348c3b01de019eb918012809b03046b980f6808300f440b8873108a008c0b58c4a807b004404a402d812a02840118b890022070c4398845041200b40808bc10022070c4398845041204040118a690022070c4398845041204040e1887d0fda008c022921d13c900b600881c310e621145c4820901120404978802318962e24104801704260834044803d0d9a00440e18873108a0404438909d24c649ac01186c5008619bc3c88bc11276279401f801322964c9402081110716171c8318045038621f43f68871213a4a8c05692d105ae0b2416284830b2600b201fc7491b5a011201ec011038621cc4228101004601545e04025966a0f72011c1d3002e198402b8023073a2e2401e84ad06fa11b42358d2f004900f61ce94028047074c16d8011038621cc4228023251a4bc2011c01700ae00d437681d30022070c438909d0046013401e80670136020c01f80478a7e011a041c6ed0046005c02b81d30022070c438909d007a21f43f684ad01063c14a58910506e61c7444282c106d62fba041c05703a6008c02686ed002e00440e1887310e2427401e8067006a025c04d802f095a010c04182db0f2e19842c084d108d63c14a58842b026a02fc878815b0322291cafe8a5a817f4cfc59185a280cf015c01a80170cc2074c011804d0dda00440e18871213a00f404b9483017e12b403340bf802e084c1048057038621f43f6887324c621140088387007e174c2eb82630d4e1c3426d8a7313e62e3c90e8bd4807b0b6c3af809d017e5bb4b65937b220e00f438480cb11164e8c948403d818a5bb404e866129064dec2c496cb02fe0f8c2218cf9095a46f4064803d08fa11ec39540c99cde08dc81b403d819200f407240c99bce08dc76940c5ad9602742c4817f07c6110c3928cf9095a3b348059009007a039a05fc09d0b12068c7008ced2376487a026c017038621cc42280110cc222ac10492f112d1008e026802300ae00d400b86ed0a7e12b496b8046809b015c2568023138a005c0e982db0dda1ba41e483d1009a10b404b80ab059a34c41168139063e071459180c48157025c25682db05d6084c11986310d29013600b805703a612b401192d705b61984235846d004a34bc17540258e3a2212011c057095a005c01a81d3070e0eb402684c9002602940128023017e5b3c8e792cd25aa0324294937f1e16) (ReplayFast.packedGroup 6 0x192402b4037801a015c012c6490c8a0044a8f8016801b00340088643002e009401b890306b2027c191905e806f001c012c0370112009400680110c86005c020c4ad114a011c2c4809d08824b5c2098107070e447c0d04025804a027c1e880c90daa0114064800d002216a43218017005a0b54385870f0446406443087c70b1a152c0204025804a00de00680110c9600fa012c00d0022190c00b83d1095a1ba43838641006e436c33e80a525ae11ac6d281e3012e033c19380ab01360b348fa805303fe2482006c00d00de001c6198025175e0324038803f005a0b1c017c0e90089009661980170c8e00fa006c0250c82463405980e716660034256821f012a37ba012c641004a005c323802f00de001c619803e80df0eac037402f81ce2ccc66b84ad127900964c9802f18020092017c5b30c823592009c15b0202004c07f802e80cb078c0678fda8037045ca6540198062041c2354009834a005a000c01903b20004008811703b2019400d80010012077a032c1d9000200241918a0d03bd000632b801909821d8400092ff09de1c746ef40018032076400480010776024c03580d48003142400c81d90012024c19181e3019e3f7c7ed8001023e0c8c0f180cf1fb1006603983d103b20194299913301460764008801903b20194105803e803307642999133011e004406485a9006a019405086071c31002600480191a86001a00cc0d700131ba400484c105b6001ca7582fb0e320062041c05701120d2459086c909761b5485b90b90192104c041405180f2161c2c4857100e2015c022808906921b240618383007e37840088051006d030e324864d0022378401f4083a2ee005a03cc05500e1014607b84bb0c9205fc3638571018601e43d58e0710321fb484e824d000601441a480708007164c2c8808300e2036c9518153058a0b2400140518ae21c7c85c90b70e62198cb468016806f032408280c9008a04cc01b87190e3a1c7c0288ca900ad01460848050826b033cab5410982660114044807106920244067818e8133292c0694037888602fc2b8810900e20ae432484430d8e171436a834923f600fc01b8098826702fc07980890062015c06486071c41041630385710b12161c02280c780ae192403880c7066e3e62080c101020a004a096d3bd1bb903560f1832301a900061fe800101f3045c0084001825a58341da8cab296a52541dd915b0266000411e8db10e7a03e2099c12d030607d48b18487111a0d74b3a412d825a032409983af0c0e0042099c12d023a0322096c12d0e66516c0998135026e181c5f64137895a3734303811b8d8e31245428b450252046a09ac03313fe04cc693812d0e664abc357803318ea01d609282ef17d601d41a682f30e961f2444e87e726de334ca1c8af701e6361a099c033023a045c646412da95204b4019860716b504c63038b52825b2d743808539000d049e08e811716c5048e2ba805680ff0f8c03f403b87d200ea090c3f50075047e1f8803a80bf017c01d411d8c1a00ea08bc613007504561f3803a82230fbc01d410d8a4e00ea084c5470b15004e2b68012820f10cc0094105886e004a080c4cf002503fe268801281ef160c00940f38afe004a077c709002503068df80c0816315cc05840e9866e32e2061c6c72dc5014e35c8052817b030c05e40e78066024a059d1cb016501ce6a18072818b001c04f40918226034a047c08f008600d404880c5000e01c401680cf044903963648b6315fe2fcc627833d069a2d9a071c38f00750386303815681bb05c400940d985aa1b641a483370f6a1eac8fd969105261f1c90785930b22037417a829f212d00460088c9081af00440744073802201ca06ac0110355034e0088a04819f004416540b3802202ca065c01101c103260088c94818f004487c40c580222e9a05fc0111a9102b60088efe814f00445bd40a380223262050c0111605027e0088b1a81330044a21409180225102047c0112855022e00888d4810700444b5407f802214ba03dc011172d01de0088c7a80e300445f8406780222b7202ec0111791015e0088c4c80a30044544404f8022288a026c011165d01260088b4c807f004457e403d80222b0a016c01116c100ae0088a5c805300445244023802228da010c01114e9005e0088c96802b130c0094011802a1bac014801717d6015c00a80110046005c438909d00423a94b8b8213041a31d4022803f00cd008643e87ed10e24274439926325361b3401180150caa00440bf8021002e1b146468959008a02243058117238a0cdc1a492d103b655ac9518c4716b624b42c68483035a0a7416482db0cc6000c3af83a12cb61d24009854b1b3e4c9416c82d7022a027a014c021002e58146464015807a0054016801700522c54015887d0fda5c7c5944029802a008400b8029191900f600a802d0042005c54d8afe802b0054016c01100461bb4327802d2d6616ccad68077231a284c584863b014e160c7478f0c805b011400b81c310fa1fb457b971f17d500ae01080172c0a2d8a008c01100561bac00b906f005a0024a8280d6805b005c0164011807a00ac00880490cee013a024c03d158e00ac0e18871213a008c10886cd009900f602b802b038621f43f68017007a034c57b906f25562faa01ec01700ae00d4375802d874241bc06b402b80ae008c366802b06f2))) (q (q (ReplayFast.packedGroup 6 0x1a40938359000a01444da8b1900be018a034c5e716be0094b2280270c9e02f431c85bf07c1018e1a48e5e80a3009c327806b0d2100d60178017164d00be33285e705de00bc01a8359000a088c08e80550e5202d4031805f00a239da02ad03126c24d742dd403f80be397a01ac02f0cca002401a8bf50b52088c30382ef16f2018c16a806c806b00d40128054805f00bc3328663007d015601385e70cc6193c03486930556591431e403f8daa526c66982230fce1f2441d810b19a61f9c3e495190d3e088c1a682f3058e03a41248009004e047401f804700aa04944ff405580122e5463e8c3d003a15c41c1402f80aa00bc1a686650daa198c013806f0cb61a4c16083650fce20ec1118846806b198c013865b0d22179c0358403090e00d41c0837d0c7101be33186c705de179c111860700de190432c864f15b626945258e2114422b9400f843080df009cb4986930d2240c407a8ec2805f00243328663004e00bc580864f0d260b040748aa8805f198c013865b0d260b04017406d8daa037c17a406b890e362c1ed83810c71004600884eb0d6600da033c8f7016e051c12380848077019c03581150076397a035ce59022241e2033d0731cae048483b402980520222032c0f7009d017639f80eb2c6d015e04480eb019a2f0a001c2830005014e0f0800280a32314001404fa60a000a026cd2700050126a678002808f49940014041aa2e000a01fc419000500f63b58002806f45040014035a1da000a019c537000500b6371800280571b8400140298a72000a013c73300050096a6880028047005c1ac4021821a022200fc003000214e4005c0f1001500766c880028033000c00582970021005ea548002802b504ca56400b800625ec6d04007800652a4711400593ae000c92c800706b203c47408df100d601b47278fc311820004370801f003a02ec05c822b02ea0bac360828b2cbe001475f826d12ee10d40054005816a1cfc4808a8f02260012009c51d0111004600180010e3a1bf435a86b30e0a1c7c27680f105d6224c9a280030e3a1bf436f80010e3e1a4424a88da801f181cb1b40098066000e00180010012003c8e58073288e32ec07882a0801f0024007800300e6035c000832313c6004a007c003001201cc0124009802a008c053800f0012006400886c70006000409184310f56145c41084f700ed0056007800900221b1c0018001002a023c05f80172776009c03d401782d201c200ac00323be005c00c816507fe0302007c01900a5002600c8011008e004436380710012023c04d80448013003c00b8003002a03cc0008ea5156a092c17295070011003e01f8021008a01c41a48017002209dc00780c8804300fc03880110d8e028c03740178022045c00c8017005203140104017805a196c02280bf011e0064008804700e2006400886c70f4e015c40980e3245a00ac00b402d8006006400091df0a860302015c3370d8e1c4c3d597090fb20462014c003004b283400080f0801f000c01a8ea501023a0c373800e8047011400c805700221b1c0118025004f01c4047809a8047008c0658023004e00ac1a48028804f006402b80110d8e028c047801901421e9c20f93c300e1008e00c8021804201c4050808f00221b1c1c1402181420044363803d00ce026402740198032000c01a80f88033000c01a8001000e027c1ac80f120bd004e00180010a860192007c00300e600d4752824b156a0b94095400d841604b2001c0030089002606e810e8007002401b8de1224a0034021800f000601dc03883370d49003e021800d01b601c2001c0371bc2449400182c100f2010c00687b50fca4a8c0384003801e00dc6f0865b000603240e88043001a0144892801100f21eac90780710692009c04e8607018d000e00183d1000d003e01b8de1224a003404780bf0f6a1f9400781350055003e01b8de1224a002400180bf001a023c04484bd02be1eec40e879b000e3784008826b097602442bb8241049a064c69d80d1072a02343ae8829015a01fa001c0371bc2002400180bf224a0034008826b001e01244778020801f023c3da87e50976003c02680930045003e04782d511de1b64015808b216a16ac06c4003806e00246f091250022196c0388043001a01440bf809f066e430443787b50f561eec16081d10fca483c40e8027013a022425d80570106381c001824c801300dc6f080110112003c36480370086196c00680090032027c03c87ab241e01c486082c1170e015c018802d020e3dc4aaf820d0426004a00cc009001e00dc0038019017e0cdc04a80511de6017405280408033002400786c9006e010c00687a71026001c32d8057095a041c00c9177070e5b540644009801e00dc021800d00120e1c075807100ae1b2425692d70137033c06d4095817e0cdca01805c801301e400b86c9008600343da800929961f9404a8070801f00dc04d8017001e547c008400f8136005c2bc86c9001a0e4c038833712f2003c3dd88130fb22074b6a80c9273209440559097005902ae2dc80ef000e0b6c1e886e70d862294993409b80e200dc6f08011001a0cdc4bc800f10261fb462896b1012b090c9514093a43a034a037c08f0f6a1f9406792aa806f00dc3648088806f029c0218045001a1ed43f2803f2e3e01c2006c037001a193401f400d801a015a029c011008f) (ReplayFast.packedGroup 6 0x164001c011000a008c009800d002e006c0018025000e016c0058b5118f24ebc0308643112a2bac42c97110cb6189c53c805302f20072005c0230016004c00680170036000c01e8517006e009c5af8a310c862b32013c013007a145c1a68125275e3c8444b4023800a002c009801700361b1c001802500222f6c36b84b9005a2c9a00dc013001600440028009007a145c0128beb0033009c63a4013800a002400c801b004a31dc0098011191a2fb400b800d16ba00dc0438a84801b0024006401b9402006600a80050012005c00d80250032181c0988b29005614740134019800a001c00d8019004a005c01480232df200c40a88e231fcd00c600b8e231e9500a65e28005000e0094014801703c633b493f93750352446c00e80fb1eaa051c7ca4029802e001c1608247047623dc0a880672df23f2200dc0050012005c36a8007004a006c008806917b612e45f580218b5200a200dc223005e4ebc1a6801f112e227412387c90fda0bcc0a583688033005c017936126ba58fc01c4007800a009400340159402006c4e64007800e003e28b803d00220054007851d00362802007c009002a005c28b803d18ea31dc0078b50802b00644e6400780120014003803300160054008806917b6005c00086d709722fac593802117da000c016cbef0b5600a6711804505aa1ab48214015800a001c01480050012001c019801518ea005c0028009002a001c019800116a201849d7802115d6225463b8859000631e432186272e2229e400e80b102f10056004800b000e12e40168017000200dc00a803b1462226c9d7858f112a03bc931804f198600c4534403b8012001c005802d0086005c000803703c612e419f81d5025e353c2e48e1e802b010c00b803b067e021c0ea8015153100ee5188061143500de0048017006a00dc3258fa126461c1c0244037806a1b5c36480431c46085c4484035897200742c793671136225493180b119862d02016c0050066009e00484b9002e00045ad8061010e226c57b8a8328720072010c5e70c0e088c73c963f1c71002e4e6800b0037002400b89ff135e003e303801e8017002c500400d802e0002005c009002e00040018063008626bc05a94df0db20172003c007006e00b401e83591192396a003c009006e00b47398007001e396a003c037005a0d62002c0070022005c004801b001600144e789d1008a00344d5400580460014008801b0016126c00480210092014402b805f1cad0086008801b007e002e0048005002e232400780b50016017c7338051004e24040898dfc8037005c711801701fa0024008801b01d6015c4e7865900a600fa00dc01701fa00240118005003601240288e5720ee017c08b89ce8037010c0018009007e273c4e989b70035001e0118005004200240288007007632ac24392010046001400b85bb22c63042010c035002e0024001865901fa010c01080530022013405a800b1202017c097404d801200443648021008600fc4db804d20de29440758117103d013602194df10dd00d60118005002e00d402688c9093619640298a01007f0024011800500be00fc0f1811720de386a026c04d002100fe0118005007d013608e80090046001400b801f009a58dc01f89b0809b047432c801701d6013405a805f021a010c0978027120101362d4811d003e00bc36a8023000a005c24d872d00a6225444b93b5108a20ec08190570ba50036017800c806b004401a8005002e0024028804d001e02d4005805f1ccd013600480510046047402680eb20ed013608e801f00a2008c002801713622d0c02f80cd1cad00d600b88c90046001402a804d0012017c01a805100ca395a02ac0171192008c00286c90012014402a8e5700be281c4d989e900021b64324857900bb011419b889080ab033402a400b8016017202bc00b00ad004e0058012804f009c054406980160622021c00b008501960058c0a80c7002c4f740558016300a029c0272175014600583bc809b002c4f840358016319a015c00b1695008600585170a3200ac01b401f805e088c1a693af161e225c35490e2803b03bc03240198016022428e8bda8023002c044400d8c0e16a442b400b803e0042000c027006a00bc00680190e2e196432d800b140e0394633800100ea31da005c0190e3e003401a802f0d8e002c00e801f009a1acc275401d86b2010c017805317d9002e32d800a8033198c0178035001a0062005c00b06b2001400088c9011203ac08b80551cbe41dc11b8a4f200d0066646804517da00740138019003e366c01b401d866e1b1c013804300fa022450080270c8619246498c490e0e007402390bb0062008409487991509003601a8663007a007c1ac8063001a0d3402886c70086014e32d8641069a1b643318045042e5a3c3d582c10f8a1a54b0887b9043a3042006c0630cc60d6401e801f00a600d40448bef008a388c03486590cb62f0455d8393001901a601e801f00a3022401386910f72126c01e801f0e4201a454880eb00a101a6201803c80c700f400f8053006a58dc5f58043004e198c647804501120b5419b86c9230a2bdc32d86930582507430d878a806b2d6c331802f16ba014c711803d003e010c01380350d260b0459386c716be0114321968e80a3045c83b40358086196c593804b153100be00b86630cca00bc01a80090bce)) (q (ReplayFast.packedGroup 3 0xe4c6618e9d01c23e3440d8bed0ce620b43138bee801b00240088007001a005c59389cd00162f6c25c86d917d600f40108bec802b0c9c001400d800e002403440078006001400384070079001e002800d0036009400380150022005c01780190c0e00dc00f8b50800f001400a8011004a006c003801980120062003c007001a006c00980150022010c00b8607003e28c45a08393025d00360048017191a2d7400680130235003600480050086323400b88c900962be4500801100360094006803518ed006e0028025001d004e00180050f720c9c32c8041008e03b40b19107196a025c18580af0521002e0128004800f) (ReplayFast.packedGroup 1 0x50006002400b8011002a001c4e68beb164e002c0078bdb08b20494006840f081a004c0008bc10c92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42364 : (runProg 6 (evenMask 217) (s42364,get4 s42364 0) p42364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h48 h63 h64 h74 h76 h84 h90 h93 h94 h96 h99 h112 h116 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s42364 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3663,Z7521,(R u1 Z3 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4884 u48 48) u76 76) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1848 99),Z5657,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2661 u116 116),Z6751,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3868,(R Z7810 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,Z5032,Z1105,Z1105⟩,⟨(R u7 Z1993 7),(R (R Z5818 u48 48) u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2877 u127 127),(R Z6887 u74 74),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u1 Z404 1),Z4340,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1373,Z5299,Z1373,Z1373⟩,⟨Z2219,(R Z6136 u74 74),Z2219,Z2219⟩,⟨(R Z3120 u122 122),(R Z7053 u74 74),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z653,(R Z4740 u76 76),Z653,Z653⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5530 u93 93),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u126 Z2382 126),Z6460,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3427,Z7261,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3716,(R Z7592 u28 28),(R u65 Z23 65)⟩,⟨(R u20 Z922 20),Z4933,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1888,(R (R Z5691 u48 48) u112 112),Z1888,Z1888⟩,⟨Z2732,Z6793,Z2732,Z2732⟩⟩,⟨⟨Z295,(R Z3973 u76 76),Z295,Z295⟩,⟨(R u7 Z1143 7),(R Z5223 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2054 u48 48) u56 56),Z5890,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u57 Z2939 57),Z6912,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z496,(R Z4408 u93 93),Z496,Z496⟩,⟨(R u90 Z1424 90),(R Z5433 u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2251,Z6232,Z2251,Z2251⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7078 u74 74),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z4778 u76 76),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1741,(R (R (R Z5566 u48 48) u93 93) u112 112),Z1741,Z1741⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6548 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3471,Z7299,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R Z7643 u28 28),(R u1 Z44 1)⟩,⟨(R u20 Z982 20),(R Z4971 u93 93),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1923,Z5726,Z1923,Z1923⟩,⟨Z2772,(R Z6829 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z325 71),(R Z4068 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,(R Z5243 u96 96),Z1182,Z1182⟩,⟨(R u121 Z2112 121),Z5996,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2963 121),Z6938,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z4532,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u62 Z1520 62),(R (R Z5457 u48 48) u112 112),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2292 u76 76),Z6304,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3324,(R (R Z7133 u28 28) u74 74),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4822 u76 76) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1761,(R (R (R Z5601 u48 48) u96 96) u112 112),Z1761,Z1761⟩,⟨(R u121 Z2551 121),Z6660,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3534,(R Z7409 u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z163,Z3824,(R Z7740 u28 28),Z163⟩,⟨(R Z1070 u93 93),Z4992,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1960,(R (R Z5769 u48 48) u112 112),Z1960,Z1960⟩,⟨(R u126 Z2818 126),Z6857,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4203 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),Z5269,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2162,Z6056,Z2162,Z2162⟩,⟨(R u121 Z3047 121),(R Z6992 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z615,(R (R Z4655 u48 48) u112 112),Z615,Z615⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5492 u48 48) u112 112),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2332,Z6384,Z2332,Z2332⟩,⟨Z3378,(R Z7200 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z4850 u76 76),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R (R Z5625 u48 48) u96 96) u112 112),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6723,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3613,Z7455,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3689,(R Z7559 u116 116),(R u1 Z7 1)⟩,⟨Z864,(R Z4894 u76 76),Z864,Z864⟩,⟨Z1855,Z5666,Z1855,Z1855⟩,⟨Z2674,Z6759,Z2674,Z2674⟩⟩,⟨⟨Z268,Z3876,(R Z7844 u116 116),Z268⟩,⟨Z1118,(R (R Z5040 u48 48) u112 112),Z1118,Z1118⟩,⟨(R u71 Z2012 71),Z5824,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 Z2913 120),(R (R Z6891 u28 28) u74 74),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4371 u93 93) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1377,(R (R Z5418 u93 93) u96 96),Z1377,Z1377⟩,⟨(R u99 Z2224 99),Z6172,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7058 u28 28) u74 74),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z657,(R (R (R Z4744 u48 48) u76 76) u112 112),Z657,Z657⟩,⟨Z1717,(R Z5538 u93 93),Z1717,Z1717⟩,⟨(R u126 Z2394 126),Z6484,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3439,Z7268,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3727,(R Z7596 u28 28),(R u65 Z31 65)⟩,⟨Z961,Z4955,Z961,Z961⟩,⟨Z1897,Z5700,Z1897,Z1897⟩,⟨(R Z2743 u61 61),(R Z6804 u116 116),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z3997 u76 76) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1149 7),(R Z5229 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2059 120),Z5918,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2946 57),(R Z6922 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z512,(R Z4448 u96 96),Z512,Z512⟩,⟨Z1459,(R Z5437 u96 96),Z1459,Z1459⟩,⟨Z2258,Z6245,Z2258,Z2258⟩,⟨(R u63 Z3231 63),(R Z7086 u74 74),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4799 u76 76) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1749,(R Z5573 u93 93),Z1749,Z1749⟩,⟨(R u57 Z2509 57),Z6572,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3503,(R Z7322 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,(R Z7683 u116 116),(R u65 Z65 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4977 u93 93),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1927,(R (R Z5733 u48 48) u112 112),Z1927,Z1927⟩,⟨(R u62 Z2789 62),(R Z6837 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4092,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u20 Z1199 20),Z5249,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u121 Z2121 121),Z6016,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6950,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z550,Z4568,Z550,Z550⟩,⟨(R u63 Z1557 63),(R (R Z5466 u48 48) u112 112),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2304,Z6320,Z2304,Z2304⟩,⟨Z3337,(R Z7142 u74 74),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4829 u76 76) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 Z1793 99),(R Z5606 u96 96),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2572,Z6680,Z2572,Z2572⟩,⟨Z3575,(R Z7421 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3835,(R Z7759 u28 28),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1075 u93 93),(R (R Z5005 u48 48) u112 112),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1966,Z5775,Z1966,Z1966⟩,⟨(R u63 Z2839 63),Z6869,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4227 u48 48) u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5277,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R Z2183 u122 122),Z6080,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z3060 121),Z7023,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z623,(R (R Z4660 u48 48) u112 112),Z623,Z623⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5509 u93 93) u96 96),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2344,Z6404,Z2344,Z2344⟩,⟨Z3385,Z7218,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z4854 u76 76),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1831,(R Z5630 u96 96),Z1831,Z1831⟩,⟨Z2620,(R Z6731 u74 74),Z2620,Z2620⟩,⟨Z3617,Z7464,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3694,(R Z7578 u28 28),(R u1 Z13 1)⟩,⟨(R u90 Z899 90),(R Z4924 u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1870 u116 116),(R (R Z5673 u48 48) u112 112),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u20 Z2681 20),Z6774,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z287,Z3880,(R Z7851 u116 116),Z287⟩,⟨(R Z1127 u94 94),(R Z5209 u96 96),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2019 71),(R (R Z5841 u48 48) u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 (R Z2925 u116 116) 120),(R Z6896 u74 74),(R u120 (R Z2925 u116 116) 120),(R u120 (R Z2925 u116 116) 120)⟩⟩,⟨⟨Z444,(R Z4387 u93 93),Z444,Z444⟩,⟨Z1384,(R Z5423 u93 93),Z1384,Z1384⟩,⟨(R u99 Z2233 99),Z6188,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u62 Z3193 62),(R Z7068 u74 74),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z676,(R (R Z4770 u76 76) u93 93),Z676,Z676⟩,⟨Z1726,(R (R (R Z5552 u48 48) u93 93) u112 112),Z1726,Z1726⟩,⟨(R u63 Z2415 63),Z6500,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3446,(R Z7288 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z35,Z3735,(R Z7603 u116 116),Z35⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z4959 u48 48) u112 112),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1903,(R (R Z5710 u48 48) u112 112),Z1903,Z1903⟩,⟨Z2757,Z6809,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4023 u48 48) u76 76) u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),(R Z5235 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u120 Z2072 120),Z5964,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2955 121),Z6928,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z518,Z4476,Z518,Z518⟩,⟨(R Z1470 u61 61),Z5443,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2268 u48 48),Z6260,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7101 u74 74),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4807 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1753,(R Z5582 u93 93),Z1753,Z1753⟩,⟨(R u121 Z2535 121),Z6588,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3515,Z7342,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3786,(R Z7703 u116 116),(R Z87 u74 74)⟩,⟨Z1023,(R Z4982 u96 96),Z1023,Z1023⟩,⟨Z1934,Z5739,Z1934,Z1934⟩,⟨(R u126 Z2803 126),(R Z6843 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4104,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5256,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 Z2128 121),(R Z6029 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3021 57),Z6965,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z557,(R (R Z4624 u48 48) u112 112),Z557,Z557⟩,⟨(R u63 Z1566 63),(R (R Z5474 u48 48) u112 112),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2316 u61 61),(R Z6344 u116 116),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3352,(R Z7167 u74 74),Z3352,Z3352⟩⟩,⟨⟨Z758,(R (R Z4833 u76 76) u96 96),Z758,Z758⟩,⟨(R u99 Z1799 99),(R Z5611 u96 96),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2582,(R Z6696 u116 116),Z2582,Z2582⟩,⟨Z3591,(R Z7442 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z194,Z3858,(R (R Z7766 u28 28) u116 116),Z194⟩,⟨Z1080,Z5015,Z1080,Z1080⟩,⟨Z1974,Z5790,Z1974,Z1974⟩,⟨(R Z2848 u56 56),Z6878,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z368 71),Z4248,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1358,Z5286,Z1358,Z1358⟩,⟨(R (R Z2188 u74 74) u122 122),Z6100,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7032 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z632,Z4676,Z632,Z632⟩,⟨(R u1 Z1677 1),(R (R Z5513 u93 93) u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2348,Z6428,Z2348,Z2348⟩,⟨Z3412,Z7232,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z828 1),(R Z4863 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1835,(R (R (R Z5636 u48 48) u96 96) u112 112),Z1835,Z1835⟩,⟨(R Z2638 u35 35),(R Z6737 u74 74),(R Z2638 u35 35),(R Z2638 u35 35)⟩,⟨Z3632,(R Z7491 u28 28),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R Z7586 u116 116),(R u1 Z18 1)⟩,⟨(R u90 Z910 90),Z4929,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1876,Z5685,Z1876,Z1876⟩,⟨Z2722,(R Z6783 u28 28),Z2722,Z2722⟩⟩,⟨⟨Z291,Z3884,Z291,Z291⟩,⟨(R u7 Z1135 7),(R (R Z5215 u48 48) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,Z5855,Z2030,Z2030⟩,⟨(R u120 (R Z2929 u116 116) 120),(R Z6900 u74 74),(R u120 (R Z2929 u116 116) 120),(R u120 (R Z2929 u116 116) 120)⟩⟩,⟨⟨Z462,(R (R (R Z4395 u48 48) u93 93) u112 112),Z462,Z462⟩,⟨Z1390,(R Z5427 u93 93),Z1390,Z1390⟩,⟨Z2244,Z6212,Z2244,Z2244⟩,⟨(R u126 Z3198 126),(R (R Z7072 u28 28) u74 74),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z693,(R Z4774 u76 76),Z693,Z693⟩,⟨Z1736,(R (R (R Z5559 u48 48) u93 93) u112 112),Z1736,Z1736⟩,⟨Z2440,Z6520,Z2440,Z2440⟩,⟨Z3454,Z7294,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3753,Z7627,(R u1 Z39 1)⟩,⟨(R u20 Z974 20),(R (R Z4966 u93 93) u96 96),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1919,Z5717,Z1919,Z1919⟩,⟨Z2766,(R Z6816 u116 116),Z2766,Z2766⟩⟩,⟨⟨(R u71 Z320 71),(R Z4036 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),(R Z5239 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),Z5980,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2959 121),Z6933,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z538,Z4524,Z538,Z538⟩,⟨(R u62 Z1509 62),Z5450,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2282,(R Z6288 u116 116),Z2282,Z2282⟩,⟨Z3320,(R Z7119 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4817 u76 76) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1757,(R Z5593 u96 96),Z1757,Z1757⟩,⟨(R u121 Z2544 121),Z6608,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3522,Z7367,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z141,Z3803,(R Z7732 u116 116),Z141⟩,⟨Z1047,(R Z4986 u96 96),Z1047,Z1047⟩,⟨Z1952,Z5755,Z1952,Z1952⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6851,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4195,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1254 57),Z5263,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2151,Z6041,Z2151,Z2151⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6976,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4649 u48 48) u112 112),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),Z5483,(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨Z2323,Z6360,Z2323,Z2323⟩,⟨Z3372,Z7191,Z3372,Z3372⟩⟩,⟨⟨(R Z780 u48 48),(R Z4839 u76 76),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5617 u96 96),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2596,(R Z6712 u116 116),Z2596,Z2596⟩,⟨Z3596,(R Z7448 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3862,(R Z7789 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1100,(R (R Z5022 u48 48) u112 112),Z1100,Z1100⟩,⟨(R u7 Z1981 7),(R (R Z5798 u48 48) u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2857 120),(R Z6883 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z387,(R Z4319 u96 96),Z387,Z387⟩,⟨(R Z1366 u28 28),(R (R Z5293 u48 48) u112 112),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2212,(R Z6116 u74 74),Z2212,Z2212⟩,⟨Z3107,(R (R Z7043 u28 28) u74 74),Z3107,Z3107⟩⟩,⟨⟨(R Z649 u93 93),(R Z4736 u76 76),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1694 65),(R (R Z5517 u93 93) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2365 62),(R Z6444 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3420,(R Z7248 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z845 65),(R Z4877 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1842 u35 35),(R Z5645 u96 96),(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨(R u99 Z2656 99),(R Z6744 u74 74),(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3641,Z7503,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3666,(R (R Z7529 u28 28) u116 116),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4885 u48 48) u76 76) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1849 99),Z5658,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2668,Z6753,Z2668,Z2668⟩⟩,⟨⟨Z247,Z3873,(R Z7813 u116 116),Z247⟩,⟨Z1108,(R (R Z5036 u48 48) u112 112),Z1108,Z1108⟩,⟨(R u7 Z1997 7),(R (R Z5819 u48 48) u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2907 120),(R Z6888 u74 74),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4341 u48 48) u112 112),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1374,Z5301,Z1374,Z1374⟩,⟨(R u99 Z2220 99),(R Z6148 u74 74),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7054 u74 74),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z654,(R Z4741 u76 76),Z654,Z654⟩,⟨(R u65 Z1703 65),(R Z5534 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2384 126),Z6472,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3428,Z7262,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,(R Z7593 u28 28),(R u65 Z28 65)⟩,⟨(R u20 Z926 20),Z4935,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1893,Z5693,Z1893,Z1893⟩,⟨Z2735,Z6795,Z2735,Z2735⟩⟩,⟨⟨Z296,(R Z3976 u76 76),Z296,Z296⟩,⟨(R u7 Z1145 7),(R Z5224 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2055 u48 48) u56 56),Z5898,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z2940 57),Z6918,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z499,(R Z4416 u93 93),Z499,Z499⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5434 u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2252,Z6236,Z2252,Z2252⟩,⟨(R u63 Z3228 63),(R (R Z7080 u74 74) u116 116),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z4779 u76 76),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1743,(R (R (R Z5567 u48 48) u93 93) u112 112),Z1743,Z1743⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z6560 u28 28),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3472,Z7301,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3775,Z7654,(R u1 Z45 1)⟩,⟨(R u20 Z983 20),(R (R (R Z4972 u48 48) u93 93) u112 112),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1924,Z5727,Z1924,Z1924⟩,⟨(R u62 Z2777 62),Z6830,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4072 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u20 Z1183 20),(R Z5245 u96 96),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u121 Z2115 121),Z6000,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6940,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z545 u67 67),Z4540,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1553,Z5458,Z1553,Z1553⟩,⟨(R (R Z2293 u76 76) u112 112),Z6308,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3325,(R Z7137 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4826 u76 76) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1762,(R Z5602 u96 96),Z1762,Z1762⟩,⟨Z2556,Z6664,Z2556,Z2556⟩,⟨Z3550,Z7412,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z180,Z3825,(R Z7743 u28 28),Z180⟩,⟨Z1072,(R (R Z4995 u48 48) u112 112),Z1072,Z1072⟩,⟨Z1961,(R (R Z5770 u48 48) u112 112),Z1961,Z1961⟩,⟨Z2825,Z6858,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z361 71),(R Z4204 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R (R Z5270 u48 48) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2163,Z6057,Z2163,Z2163⟩,⟨(R u121 Z3048 121),(R (R Z6999 u28 28) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z618,(R (R Z4656 u48 48) u112 112),Z618,Z618⟩,⟨Z1614,Z5494,Z1614,Z1614⟩,⟨Z2336,Z6392,Z2336,Z2336⟩,⟨Z3380,Z7206,Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R Z4851 u76 76),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨Z1818,(R Z5626 u96 96),Z1818,Z1818⟩,⟨(R Z2611 u122 122),Z6725,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3614,Z7457,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3690,(R Z7566 u116 116),(R u1 Z9 1)⟩,⟨(R u20 Z877 20),(R Z4899 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1857,Z5667,Z1857,Z1857⟩,⟨(R u20 Z2675 20),Z6760,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z269,Z3877,(R Z7846 u116 116),Z269⟩,⟨(R Z1123 u94 94),Z5042,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2013 71),Z5833,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 Z2914 120),(R Z6892 u74 74),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4372 u93 93) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1378,(R Z5419 u93 93),Z1378,Z1378⟩,⟨(R u99 Z2226 99),Z6176,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u62 Z3188 62),(R Z7059 u74 74),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z663,(R Z4745 u76 76),Z663,Z663⟩,⟨Z1720,(R Z5543 u93 93),Z1720,Z1720⟩,⟨(R Z2396 u112 112),(R Z6488 u116 116),(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3441,(R Z7270 u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,Z7597,(R u65 Z32 65)⟩,⟨(R (R Z964 u67 67) u84 84),Z4956,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1899,Z5703,Z1899,Z1899⟩,⟨(R Z2744 u61 61),Z6805,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4000 u76 76) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),(R Z5230 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2062 120),Z5942,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2947 57),Z6923,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z514,(R Z4456 u96 96),Z514,Z514⟩,⟨Z1461,(R Z5438 u96 96),Z1461,Z1461⟩,⟨Z2262,Z6248,Z2262,Z2262⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7096 u74 74),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4800 u76 76) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1750,(R Z5575 u93 93),Z1750,Z1750⟩,⟨(R u57 Z2512 57),Z6577,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3505,(R Z7333 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3782,(R Z7688 u28 28),(R u65 Z67 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z4979 u96 96),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1928,(R (R Z5734 u48 48) u112 112),Z1928,Z1928⟩,⟨(R u62 Z2790 62),Z6838,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4095 u48 48) u112 112),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1206 u56 56),(R (R Z5251 u48 48) u112 112),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2123 121),Z6020,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3018,Z6953,Z3018,Z3018⟩⟩,⟨⟨Z551,Z4572,Z551,Z551⟩,⟨Z1558,Z5467,Z1558,Z1558⟩,⟨Z2308,Z6328,Z2308,Z2308⟩,⟨Z3339,(R (R Z7143 u74 74) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4830 u76 76) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 Z1794 99),(R Z5608 u96 96),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2576,(R Z6684 u116 116),Z2576,Z2576⟩,⟨Z3577,Z7425,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3840,(R (R Z7761 u28 28) u116 116),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1076,Z5006,Z1076,Z1076⟩,⟨Z1971,Z5777,Z1971,Z1971⟩,⟨(R u63 Z2840 63),Z6870,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4228 u48 48) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R Z5278 u48 48) u112 112),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R (R Z2185 u74 74) u122 122),Z6084,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R Z3069 u127 127),Z7024,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z625,(R (R Z4665 u48 48) u112 112),Z625,Z625⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5510 u93 93) u96 96),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2345,Z6408,Z2345,Z2345⟩,⟨Z3386,Z7223,Z3386,Z3386⟩⟩,⟨⟨Z811,(R Z4860 u76 76),Z811,Z811⟩,⟨Z1832,(R (R (R Z5632 u48 48) u96 96) u112 112),Z1832,Z1832⟩,⟨(R Z2634 u35 35),(R Z6732 u74 74),(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3618,Z7483,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,Z7579,(R u1 Z15 1)⟩,⟨(R u90 Z907 90),Z4925,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1871,Z5676,Z1871,Z1871⟩,⟨(R u20 Z2682 20),Z6779,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z288,Z3881,Z288,Z288⟩,⟨(R Z1128 u94 94),Z5210,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z5843 u48 48) u112 112),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z6897 u74 74),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨Z453,(R Z4388 u93 93),Z453,Z453⟩,⟨Z1386,(R (R (R Z5424 u48 48) u93 93) u112 112),Z1386,Z1386⟩,⟨(R u99 Z2235 99),Z6192,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7069 u74 74),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z677,(R (R Z4771 u76 76) u96 96),Z677,Z677⟩,⟨Z1729,(R Z5553 u93 93),Z1729,Z1729⟩,⟨(R u63 Z2417 63),Z6504,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3447,Z7289,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,Z7607,(R u1 Z36 1)⟩,⟨(R Z969 u67 67),Z4960,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1905,Z5711,Z1905,Z1905⟩,⟨Z2758,Z6813,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4024 u48 48) u76 76) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),(R Z5236 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2075 120),Z5968,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z2956 121),Z6929,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z519,(R (R Z4485 u48 48) u112 112),Z519,Z519⟩,⟨(R Z1471 u61 61),Z5444,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2270,Z6272,Z2270,Z2270⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7103 u74 74),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4808 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1754,(R Z5587 u96 96),Z1754,Z1754⟩,⟨(R u121 Z2538 121),Z6592,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3517,(R Z7358 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3787,Z7727,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,(R Z4983 u96 96),Z1032,Z1032⟩,⟨Z1937,Z5741,Z1937,Z1937⟩,⟨(R u126 Z2806 126),(R Z6844 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4108,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,Z5260,Z1235,Z1235⟩,⟨Z2131,(R Z6032 u74 74),Z2131,Z2131⟩,⟨(R u57 Z3022 57),(R Z6969 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z559,Z4628,Z559,Z559⟩,⟨(R u63 Z1571 63),Z5475,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2318 u61 61),Z6348,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3353,(R (R Z7168 u74 74) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z764,(R (R Z4834 u76 76) u96 96),Z764,Z764⟩,⟨(R u99 Z1802 99),(R Z5612 u96 96),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2584,Z6700,Z2584,Z2584⟩,⟨Z3593,(R Z7444 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3859,Z7771,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z5017,Z1082,Z1082⟩,⟨Z1975,Z5792,Z1975,Z1975⟩,⟨(R u120 Z2852 120),(R Z6879 u116 116),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4313 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1362 u28 28),Z5287,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2189,(R Z6104 u74 74),Z2189,Z2189⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7037 u74 74),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z638,Z4680,Z638,Z638⟩,⟨(R u1 Z1678 1),(R (R (R (R Z5514 u48 48) u93 93) u96 96) u112 112),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2354 62),Z6432,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3413,Z7239,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z830 1),(R Z4864 u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1836,(R Z5638 u96 96),Z1836,Z1836⟩,⟨(R u99 Z2651 99),(R (R Z6738 u28 28) u74 74),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3633,Z7492,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,(R Z7588 u28 28),(R u65 Z20 65)⟩,⟨(R Z913 u84 84),(R (R Z4930 u48 48) u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1877,(R (R Z5687 u48 48) u112 112),Z1877,Z1877⟩,⟨Z2723,Z6784,Z2723,Z2723⟩⟩,⟨⟨Z292,Z3885,Z292,Z292⟩,⟨(R u7 Z1137 7),Z5216,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2031,Z5874,Z2031,Z2031⟩,⟨(R u120 (R Z2930 u116 116) 120),Z6901,(R u120 (R Z2930 u116 116) 120),(R u120 (R Z2930 u116 116) 120)⟩⟩,⟨⟨(R Z464 u26 26),(R (R (R Z4396 u48 48) u93 93) u112 112),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1391,(R Z5429 u93 93),Z1391,Z1391⟩,⟨Z2245,Z6216,Z2245,Z2245⟩,⟨(R u126 Z3201 126),(R Z7073 u74 74),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z4775 u76 76),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1738,(R Z5560 u93 93),Z1738,Z1738⟩,⟨(R (R Z2448 u112 112) u127 127),Z6524,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3456,Z7295,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3754,(R Z7628 u116 116),(R u1 Z40 1)⟩,⟨(R u20 Z976 20),(R Z4967 u93 93),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1920,(R (R Z5718 u48 48) u112 112),Z1920,Z1920⟩,⟨Z2767,Z6817,Z2767,Z2767⟩⟩,⟨⟨(R u71 Z321 71),(R Z4044 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5240 u48 48) u96 96) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),Z5984,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2960 121),Z6934,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4525 u48 48) u112 112),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u62 Z1510 62),Z5452,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2289 u112 112),Z6292,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3321,(R Z7124 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4818 u76 76) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1758,(R Z5594 u96 96),Z1758,Z1758⟩,⟨(R u121 Z2547 121),Z6620,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3524,Z7392,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3806,(R Z7737 u28 28),(R u20 Z158 20)⟩,⟨Z1049,(R Z4987 u96 96),Z1049,Z1049⟩,⟨Z1954,(R (R Z5761 u48 48) u112 112),Z1954,Z1954⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6852,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4197 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5264,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2157,Z6044,Z2157,Z2157⟩,⟨(R u57 Z3033 57),Z6979,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z599,(R (R Z4651 u48 48) u112 112),Z599,Z599⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R Z5488 u48 48) u112 112),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨Z2325,(R Z6364 u28 28),Z2325,Z2325⟩,⟨Z3373,(R Z7192 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z782 u48 48),(R Z4841 u76 76),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R (R Z5618 u48 48) u96 96) u112 112),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2605,(R Z6713 u74 74),Z2605,Z2605⟩,⟨Z3609,(R Z7449 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3863,Z7791,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1101,(R (R Z5029 u48 48) u112 112),Z1101,Z1101⟩,⟨(R u7 Z1986 7),(R (R Z5800 u48 48) u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2858 120),(R Z6884 u74 74),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4320 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1369,(R (R Z5294 u48 48) u112 112),Z1369,Z1369⟩,⟨(R Z2213 u35 35),(R Z6120 u74 74),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3116,(R Z7044 u74 74),Z3116,Z3116⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4737 u76 76) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1695 65),(R (R Z5519 u93 93) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2367 62),Z6448,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3422,(R Z7253 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z847 65),(R Z4878 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1844,(R Z5648 u96 96),Z1844,Z1844⟩,⟨Z2657,(R Z6745 u74 74),Z2657,Z2657⟩,⟨Z3653,(R Z7512 u28 28),Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,Z7535,(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R (R (R Z4887 u48 48) u76 76) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1851 99),Z5661,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2669,(R Z6754 u28 28),Z2669,Z2669⟩⟩,⟨⟨Z259,Z3874,(R Z7815 u116 116),Z259⟩,⟨Z1112,(R (R Z5037 u48 48) u112 112),Z1112,Z1112⟩,⟨(R u71 Z2007 71),(R (R Z5821 u48 48) u112 112),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 Z2908 120),(R Z6889 u74 74),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4343 u48 48) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,Z5303,Z1375,Z1375⟩,⟨Z2221,(R Z6160 u74 74),Z2221,Z2221⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7055 u74 74),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z655,(R Z4742 u76 76),Z655,Z655⟩,⟨(R u65 Z1704 65),(R (R (R Z5535 u48 48) u93 93) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2391 126),Z6476,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3430,(R Z7263 u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,(R Z7594 u28 28),(R u65 Z29 65)⟩,⟨Z943,(R Z4952 u93 93),Z943,Z943⟩,⟨Z1894,Z5694,Z1894,Z1894⟩,⟨Z2738,(R Z6796 u28 28),Z2738,Z2738⟩⟩,⟨⟨Z297,(R Z3984 u76 76),Z297,Z297⟩,⟨(R u7 Z1146 7),(R Z5227 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2056 u48 48) u56 56),Z5906,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u57 Z2941 57),Z6919,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z503,(R Z4435 u96 96),Z503,Z503⟩,⟨Z1450,(R Z5435 u96 96),Z1450,Z1450⟩,⟨Z2256,Z6240,Z2256,Z2256⟩,⟨(R u63 Z3229 63),(R Z7083 u74 74),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z705,(R Z4780 u76 76),Z705,Z705⟩,⟨Z1744,(R (R (R Z5568 u48 48) u93 93) u112 112),Z1744,Z1744⟩,⟨(R Z2453 u127 127),(R (R Z6564 u28 28) u116 116),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3475,Z7303,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3776,Z7656,(R u65 Z62 65)⟩,⟨(R u20 Z986 20),(R Z4973 u93 93),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1925,Z5728,Z1925,Z1925⟩,⟨(R u62 Z2780 62),Z6835,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4076,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u20 Z1187 20),Z5247,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u121 Z2117 121),Z6008,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6942,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z547,Z4548,Z547,Z547⟩,⟨Z1554,Z5459,Z1554,Z1554⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6312 u28 28),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3326,(R Z7139 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4827 u76 76) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1763,(R Z5603 u96 96),Z1763,Z1763⟩,⟨Z2560,(R Z6668 u116 116),Z2560,Z2560⟩,⟨Z3572,(R Z7413 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3830,(R Z7744 u28 28),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R Z1073 u93 93),Z5000,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1963,(R (R Z5772 u48 48) u112 112),Z1963,Z1963⟩,⟨(R u63 Z2836 63),Z6859,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z362 71),Z4221,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 Z1316 90),Z5273,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2164,Z6060,Z2164,Z2164⟩,⟨(R u121 Z3058 121),Z7003,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z620,(R (R Z4657 u48 48) u112 112),Z620,Z620⟩,⟨(R (R Z1628 u28 28) u64 64),Z5495,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2339,(R Z6396 u116 116),Z2339,Z2339⟩,⟨Z3382,Z7216,Z3382,Z3382⟩⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R (R (R Z4852 u48 48) u76 76) u112 112),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1829,(R Z5627 u96 96),Z1829,Z1829⟩,⟨(R (R Z2612 u116 116) u122 122),Z6726,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3615,Z7458,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3691,(R Z7568 u28 28),(R u1 Z11 1)⟩,⟨(R u90 Z895 90),Z4922,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1859,Z5668,Z1859,Z1859⟩,⟨(R u20 Z2676 20),(R Z6762 u116 116),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z270,Z3878,(R Z7848 u116 116),Z270⟩,⟨(R Z1124 u94 94),Z5043,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z5838 u48 48) u112 112),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u120 Z2920 120),(R Z6893 u74 74),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4380 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,(R Z5420 u93 93),Z1379,Z1379⟩,⟨(R u99 Z2230 99),Z6180,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u62 Z3191 62),(R Z7060 u74 74),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z667,(R Z4747 u76 76),Z667,Z667⟩,⟨Z1723,(R (R (R Z5544 u48 48) u93 93) u112 112),Z1723,Z1723⟩,⟨Z2401,Z6492,Z2401,Z2401⟩,⟨Z3443,Z7271,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3732,Z7600,(R u65 Z33 65)⟩,⟨(R (R Z966 u67 67) u84 84),Z4957,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1900,Z5708,Z1900,Z1900⟩,⟨(R Z2745 u61 61),Z6807,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4012 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),(R Z5231 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2068 120),Z5956,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6924,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z515,(R Z4464 u96 96),Z515,Z515⟩,⟨Z1464,(R Z5439 u96 96),Z1464,Z1464⟩,⟨(R Z2264 u48 48),Z6252,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7097 u28 28) u74 74),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4805 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1751,(R Z5577 u93 93),Z1751,Z1751⟩,⟨(R u57 Z2516 57),Z6580,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3509,Z7334,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3783,(R (R Z7695 u28 28) u116 116),(R u65 Z68 65)⟩,⟨(R (R u20 Z995 20) u28 28),(R Z4980 u96 96),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1931,(R (R Z5736 u48 48) u112 112),Z1931,Z1931⟩,⟨(R u62 Z2792 62),(R Z6839 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z334,(R (R Z4096 u48 48) u112 112),Z334,Z334⟩,⟨(R u120 Z1212 120),Z5252,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2125 121),(R Z6024 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6957 u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z553,(R (R Z4596 u48 48) u112 112),Z553,Z553⟩,⟨(R u63 Z1560 63),Z5471,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2310,Z6332,Z2310,Z2310⟩,⟨Z3341,(R Z7148 u74 74),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z4831 u48 48) u76 76) u96 96) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 Z1796 99),(R Z5609 u96 96),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2579,Z6688,Z2579,Z2579⟩,⟨Z3579,(R Z7434 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z3841,(R (R Z7764 u28 28) u116 116),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1077,Z5013,Z1077,Z1077⟩,⟨Z1972,Z5784,Z1972,Z1972⟩,⟨(R u63 Z2842 63),Z6874,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4232,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5283,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R (R Z2186 u74 74) u122 122),Z6092,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨Z3071,(R Z7025 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z626,(R (R Z4667 u48 48) u112 112),Z626,Z626⟩,⟨Z1659,(R (R Z5511 u93 93) u96 96),Z1659,Z1659⟩,⟨Z2346,(R Z6412 u28 28),Z2346,Z2346⟩,⟨Z3388,(R Z7225 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4861 u48 48) u76 76) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,(R (R (R Z5633 u48 48) u96 96) u112 112),Z1833,Z1833⟩,⟨Z2635,(R Z6733 u74 74),Z2635,Z2635⟩,⟨Z3619,(R Z7484 u116 116),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3707,Z7584,(R u1 Z16 1)⟩,⟨(R u90 Z908 90),Z4926,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1873,(R (R Z5680 u48 48) u112 112),Z1873,Z1873⟩,⟨(R u20 Z2686 20),Z6780,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z289,Z3882,Z289,Z289⟩,⟨Z1129,Z5211,Z1129,Z1129⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R Z5845 u48 48) u112 112),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u120 (R Z2927 u116 116) 120),(R Z6898 u74 74),(R u120 (R Z2927 u116 116) 120),(R u120 (R Z2927 u116 116) 120)⟩⟩,⟨⟨Z455,(R Z4392 u93 93),Z455,Z455⟩,⟨Z1388,(R Z5425 u93 93),Z1388,Z1388⟩,⟨Z2238,(R Z6196 u28 28),Z2238,Z2238⟩,⟨(R u126 Z3195 126),(R Z7070 u74 74),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z680,(R Z4772 u76 76),Z680,Z680⟩,⟨Z1732,(R Z5555 u93 93),Z1732,Z1732⟩,⟨(R Z2423 u48 48),Z6512,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3449,(R Z7290 u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3750,Z7619,(R u1 Z37 1)⟩,⟨(R u20 Z971 20),Z4962,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1911,Z5712,Z1911,Z1911⟩,⟨Z2761,Z6814,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z317 7),(R Z4028 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R Z5237 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2078 u112 112),Z5972,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2957 121),Z6931,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z531,(R (R Z4487 u48 48) u112 112),Z531,Z531⟩,⟨(R Z1473 u61 61),Z5445,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2271,Z6276,Z2271,Z2271⟩,⟨Z3318,(R (R Z7105 u74 74) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z722 7),(R Z4809 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1755,(R Z5588 u96 96),Z1755,Z1755⟩,⟨(R u121 Z2541 121),(R Z6596 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3519,Z7364,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3789,(R Z7728 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,(R (R (R Z4984 u48 48) u96 96) u112 112),Z1044,Z1044⟩,⟨Z1942,Z5743,Z1942,Z1942⟩,⟨(R u126 Z2807 126),(R (R Z6846 u28 28) u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4113,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),(R (R Z5261 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z6036,Z2136,Z2136⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6972 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z561,Z4636,Z561,Z561⟩,⟨Z1574,(R (R Z5481 u48 48) u112 112),Z1574,Z1574⟩,⟨(R Z2320 u61 61),Z6352,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3355,(R (R Z7170 u74 74) u116 116),Z3355,Z3355⟩⟩,⟨⟨Z770,(R (R Z4836 u76 76) u96 96),Z770,Z770⟩,⟨(R u99 Z1805 99),(R Z5613 u96 96),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2585,(R Z6704 u116 116),Z2585,Z2585⟩,⟨Z3594,(R Z7445 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3860,Z7772,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z5019,Z1088,Z1088⟩,⟨Z1976,(R (R Z5796 u48 48) u112 112),Z1976,Z1976⟩,⟨(R u120 Z2854 120),Z6880,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4315 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1363 u28 28),Z5288,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2196,(R Z6108 u74 74),Z2196,Z2196⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7038 u74 74),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z646 u93 93),Z4716,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5515 u93 93) u96 96),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u62 Z2356 62),Z6436,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3415,Z7244,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4869 u48 48) u76 76) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1837,(R Z5639 u96 96),Z1837,Z1837⟩,⟨Z2652,(R Z6739 u74 74),Z2652,Z2652⟩,⟨Z3635,(R Z7499 u116 116),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R Z7589 u28 28),(R u65 Z21 65)⟩,⟨Z917,Z4931,Z917,Z917⟩,⟨Z1879,(R (R Z5688 u48 48) u112 112),Z1879,Z1879⟩,⟨Z2729,Z6789,Z2729,Z2729⟩⟩,⟨⟨Z293,Z3886,Z293,Z293⟩,⟨(R u7 Z1139 7),Z5218,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2052 u48 48),Z5878,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2933 57),Z6909,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z466 u26 26),(R Z4400 u93 93),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1392,(R Z5431 u96 96),Z1392,Z1392⟩,⟨Z2246,Z6224,Z2246,Z2246⟩,⟨(R u126 Z3202 126),(R Z7074 u74 74),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z4776 u76 76),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1739,(R Z5562 u93 93),Z1739,Z1739⟩,⟨(R Z2449 u112 112),(R Z6528 u116 116),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3469,(R Z7297 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R Z7632 u116 116),(R u1 Z41 1)⟩,⟨(R u20 Z977 20),(R Z4968 u93 93),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1921,Z5719,Z1921,Z1921⟩,⟨Z2769,Z6824,Z2769,Z2769⟩⟩,⟨⟨(R u71 Z322 71),Z4056,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),(R Z5241 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),Z5988,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2961 121),(R Z6936 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z4527 u48 48) u112 112),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u62 Z1515 62),Z5455,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6296,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3322,(R (R Z7126 u74 74) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z4819 u48 48) u76 76) u93 93) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1759,(R Z5596 u96 96),Z1759,Z1759⟩,⟨(R u121 Z2548 121),Z6628,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3528,(R Z7393 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z159,Z3820,(R Z7738 u28 28),Z159⟩,⟨Z1053,(R Z4989 u96 96),Z1053,Z1053⟩,⟨Z1955,Z5762,Z1955,Z1955⟩,⟨(R u126 Z2815 126),Z6853,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4199 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5266,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2159,Z6048,Z2159,Z2159⟩,⟨(R u57 Z3034 57),Z6983,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z606,(R (R Z4652 u48 48) u112 112),Z606,Z606⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R Z5489 u48 48) u112 112),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨Z2326,Z6368,Z2326,Z2326⟩,⟨Z3375,Z7193,Z3375,Z3375⟩⟩,⟨⟨(R Z783 u48 48),(R (R (R Z4842 u48 48) u76 76) u112 112),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5619 u96 96),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6715,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3610,(R Z7450 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3864,(R Z7792 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1102,Z5030,Z1102,Z1102⟩,⟨(R u7 Z1987 7),Z5803,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2863,(R Z6885 u74 74),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z392 1),Z4328,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1370,(R (R Z5296 u48 48) u112 112),Z1370,Z1370⟩,⟨(R Z2215 u35 35),(R Z6124 u74 74),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7049 u74 74),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4738 u76 76) u96 96),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R (R Z5525 u48 48) u93 93) u112 112),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u62 Z2368 62),Z6452,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3424,Z7257,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z849 65),(R Z4879 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1845 99),Z5655,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u99 Z2658 99),(R (R Z6746 u74 74) u116 116),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3654,Z7513,Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R Z7537 u116 116),(R u1 Z6 1)⟩,⟨Z859,(R Z4889 u76 76),Z859,Z859⟩,⟨(R u99 Z1853 99),(R (R Z5665 u48 48) u112 112),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u20 Z2670 20),Z6755,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z267,Z3875,(R Z7838 u116 116),Z267⟩,⟨Z1114,(R (R Z5038 u48 48) u112 112),Z1114,Z1114⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5823,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u120 Z2912 120),(R Z6890 u74 74),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4356,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1376,Z5308,Z1376,Z1376⟩,⟨(R u99 Z2223 99),(R Z6168 u74 74),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7056 u74 74),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z656,(R Z4743 u76 76),Z656,Z656⟩,⟨Z1712,(R Z5537 u93 93),Z1712,Z1712⟩,⟨(R u126 Z2393 126),Z6480,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3434,Z7267,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3726,(R (R Z7595 u28 28) u116 116),(R u65 Z30 65)⟩,⟨Z958,(R Z4953 u96 96),Z958,Z958⟩,⟨Z1895,Z5696,Z1895,Z1895⟩,⟨(R Z2740 u61 61),Z6797,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z298,(R (R Z3996 u76 76) u93 93),Z298,Z298⟩,⟨(R u7 Z1148 7),(R (R (R Z5228 u48 48) u93 93) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2057,Z5910,Z2057,Z2057⟩,⟨(R u57 Z2945 57),Z6920,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z509,(R (R (R Z4443 u48 48) u96 96) u112 112),Z509,Z509⟩,⟨Z1455,(R (R (R Z5436 u48 48) u96 96) u112 112),Z1455,Z1455⟩,⟨Z2257,Z6244,Z2257,Z2257⟩,⟨(R u63 Z3230 63),(R Z7084 u74 74),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4782 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1746,(R (R (R Z5570 u48 48) u93 93) u112 112),Z1746,Z1746⟩,⟨Z2507,(R Z6568 u28 28),Z2507,Z2507⟩,⟨Z3501,(R Z7305 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3778,(R Z7680 u116 116),(R u65 Z64 65)⟩,⟨(R u20 Z989 20),(R Z4975 u93 93),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1926,(R (R Z5732 u48 48) u112 112),Z1926,Z1926⟩,⟨(R u62 Z2781 62),Z6836,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4084,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u20 Z1193 20),Z5248,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2119 121),Z6012,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6944 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z548,(R (R Z4564 u48 48) u112 112),Z548,Z548⟩,⟨Z1555,Z5465,Z1555,Z1555⟩,⟨Z2295,Z6316,Z2295,Z2295⟩,⟨Z3333,(R Z7141 u74 74),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4828 u76 76) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1764,(R Z5604 u96 96),Z1764,Z1764⟩,⟨Z2566,Z6672,Z2566,Z2566⟩,⟨Z3574,Z7414,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3833,(R (R Z7746 u28 28) u116 116),(R (R Z189 u67 67) u76 76)⟩,⟨(R Z1074 u93 93),Z5004,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1965,Z5774,Z1965,Z1965⟩,⟨Z2837,(R Z6861 u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4225 u48 48) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5275,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2167,Z6068,Z2167,Z2167⟩,⟨(R u121 Z3059 121),Z7010,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z621,(R (R Z4659 u48 48) u112 112),Z621,Z621⟩,⟨(R (R Z1629 u28 28) u64 64),Z5504,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2342,Z6400,Z2342,Z2342⟩,⟨Z3384,(R Z7217 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R Z4853 u76 76),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1830,(R Z5628 u96 96),Z1830,Z1830⟩,⟨Z2613,(R Z6729 u116 116),Z2613,Z2613⟩,⟨Z3616,(R Z7459 u116 116),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3692,Z7572,(R u1 Z12 1)⟩,⟨Z897,(R Z4923 u93 93),Z897,Z897⟩,⟨Z1862,Z5670,Z1862,Z1862⟩,⟨Z2680,Z6764,Z2680,Z2680⟩⟩,⟨⟨Z271,Z3879,(R Z7849 u116 116),Z271⟩,⟨(R Z1126 u94 94),(R Z5208 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2018 71),(R (R Z5839 u48 48) u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2924 120),(R Z6895 u74 74),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4384 u93 93),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1381,(R Z5422 u93 93),Z1381,Z1381⟩,⟨(R u99 Z2232 99),Z6184,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u62 Z3192 62),(R Z7064 u74 74),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z675,(R Z4749 u76 76),Z675,Z675⟩,⟨Z1724,(R Z5547 u93 93),Z1724,Z1724⟩,⟨(R u63 Z2413 63),(R Z6496 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3445,(R Z7285 u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3733,Z7601,(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z967 u67 67) u84 84),Z4958,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1902,Z5709,Z1902,Z1902⟩,⟨Z2755,(R Z6808 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4021 u48 48) u76 76) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),(R Z5233 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2069,(R Z5960 u74 74),Z2069,Z2069⟩,⟨(R u121 Z2954 121),Z6926,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z517,Z4473,Z517,Z517⟩,⟨(R Z1469 u61 61),(R Z5441 u96 96),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2267 u48 48),(R Z6256 u28 28),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7098 u74 74),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4806 u48 48) u76 76) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1752,(R Z5579 u93 93),Z1752,Z1752⟩,⟨(R u57 Z2518 57),Z6584,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3512,Z7340,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3784,Z7701,(R u65 Z71 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z4981 u96 96),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1933,Z5738,Z1933,Z1933⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6840 u28 28),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4100,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1224 120),Z5254,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2126 121),Z6028,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3020 57),(R Z6961 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z555,(R (R Z4623 u48 48) u112 112),Z555,Z555⟩,⟨Z1564,Z5473,Z1564,Z1564⟩,⟨Z2313,Z6340,Z2313,Z2313⟩,⟨Z3351,(R Z7158 u74 74),Z3351,Z3351⟩⟩,⟨⟨Z754,(R (R Z4832 u76 76) u96 96),Z754,Z754⟩,⟨(R u99 Z1797 99),(R (R (R Z5610 u48 48) u96 96) u112 112),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2581,Z6692,Z2581,Z2581⟩,⟨Z3589,Z7435,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3854,(R Z7765 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨Z1079,(R (R Z5014 u48 48) u112 112),Z1079,Z1079⟩,⟨Z1973,(R (R Z5789 u48 48) u112 112),Z1973,Z1973⟩,⟨(R u63 Z2843 63),(R Z6876 u116 116),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z367 71),Z4240,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1341,(R (R Z5285 u48 48) u112 112),Z1341,Z1341⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z6096 u116 116),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R Z3092 u64 64),Z7026,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z629,(R (R Z4668 u48 48) u112 112),Z629,Z629⟩,⟨(R u1 Z1666 1),(R (R Z5512 u93 93) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2347,Z6416,Z2347,Z2347⟩,⟨Z3390,Z7229,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z823 1),(R Z4862 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,(R (R (R Z5634 u48 48) u96 96) u112 112),Z1834,Z1834⟩,⟨(R Z2637 u35 35),(R Z6735 u74 74),(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3620,Z7490,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3708,Z7585,(R u1 Z17 1)⟩,⟨Z909,Z4928,Z909,Z909⟩,⟨Z1874,Z5683,Z1874,Z1874⟩,⟨Z2719,Z6782,Z2719,Z2719⟩⟩,⟨⟨Z290,Z3883,Z290,Z290⟩,⟨(R u7 Z1132 7),Z5214,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),(R (R Z5848 u48 48) u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 Z2928 120),(R (R Z6899 u74 74) u116 116),(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R Z461 u26 26),(R (R (R Z4393 u48 48) u93 93) u112 112),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1389,(R Z5426 u93 93),Z1389,Z1389⟩,⟨Z2242,Z6200,Z2242,Z2242⟩,⟨(R u126 Z3197 126),(R Z7071 u74 74),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z687,(R Z4773 u76 76),Z687,Z687⟩,⟨Z1734,(R Z5557 u93 93),Z1734,Z1734⟩,⟨Z2438,Z6516,Z2438,Z2438⟩,⟨Z3452,Z7293,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3752,(R Z7625 u116 116),(R u1 Z38 1)⟩,⟨(R u20 Z973 20),Z4964,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1914,Z5715,Z1914,Z1914⟩,⟨Z2764,Z6815,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z318 71),(R Z4032 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R Z5238 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z5976,Z2083,Z2083⟩,⟨(R u121 Z2958 121),Z6932,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z535,(R (R Z4488 u48 48) u112 112),Z535,Z535⟩,⟨(R u62 Z1504 62),(R (R Z5447 u48 48) u112 112),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2276,Z6284,Z2276,Z2276⟩,⟨Z3319,(R Z7107 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4813 u76 76) u93 93) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1756,(R (R (R Z5591 u48 48) u96 96) u112 112),Z1756,Z1756⟩,⟨(R u121 Z2542 121),Z6600,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3521,Z7365,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3792,Z7729,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,(R Z4985 u96 96),Z1046,Z1046⟩,⟨Z1951,(R (R Z5754 u48 48) u112 112),Z1951,Z1951⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6848,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4116,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1253 57),Z5262,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2141,Z6040,Z2141,Z2141⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6973,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z564,Z4644,Z564,Z564⟩,⟨(R (R Z1600 u93 93) u96 96),Z5482,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R Z2321 u61 61),Z6356,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3359,Z7173,Z3359,Z3359⟩⟩,⟨⟨Z779,(R Z4838 u76 76),Z779,Z779⟩,⟨(R u99 Z1808 99),(R Z5615 u96 96),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2586,Z6708,Z2586,Z2586⟩,⟨Z3595,(R Z7447 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3861,(R Z7774 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1098,Z5021,Z1098,Z1098⟩,⟨Z1977,(R (R Z5797 u48 48) u112 112),Z1977,Z1977⟩,⟨(R u120 Z2855 120),(R Z6881 u116 116),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z386,(R Z4316 u93 93),Z386,Z386⟩,⟨(R Z1364 u28 28),(R (R Z5292 u48 48) u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2210 u35 35),(R Z6112 u74 74),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3104,(R Z7042 u74 74),Z3104,Z3104⟩⟩,⟨⟨Z647,(R Z4734 u76 76),Z647,Z647⟩,⟨(R u65 Z1692 65),(R (R Z5516 u93 93) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2358 62),Z6440,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3417,(R Z7246 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4876 u48 48) u76 76) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1838,(R Z5641 u96 96),Z1838,Z1838⟩,⟨(R u99 Z2655 99),(R Z6742 u74 74),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3637,Z7500,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3715,(R Z7591 u28 28),(R u65 Z22 65)⟩,⟨(R u20 Z919 20),Z4932,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1885,(R (R Z5689 u48 48) u112 112),Z1885,Z1885⟩,⟨Z2731,(R Z6791 u116 116),Z2731,Z2731⟩⟩,⟨⟨Z294,Z3898,Z294,Z294⟩,⟨(R u7 Z1141 7),(R (R Z5222 u93 93) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2053 u56 56),Z5886,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2937 57),Z6911,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z493,(R Z4405 u93 93),Z493,Z493⟩,⟨Z1393,(R Z5432 u96 96),Z1393,Z1393⟩,⟨Z2250,(R Z6228 u116 116),Z2250,Z2250⟩,⟨(R u126 Z3207 126),(R Z7076 u74 74),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4777 u48 48) u76 76) u112 112),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1740,(R Z5564 u93 93),Z1740,Z1740⟩,⟨(R (R Z2450 u112 112) u127 127),Z6532,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3470,Z7298,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3757,Z7634,(R u1 Z42 1)⟩,⟨(R u20 Z980 20),(R Z4969 u93 93),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1922,(R (R Z5725 u48 48) u112 112),Z1922,Z1922⟩,⟨Z2770,Z6828,Z2770,Z2770⟩⟩,⟨⟨(R u71 Z324 71),Z4064,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1177,(R Z5242 u96 96),Z1177,Z1177⟩,⟨(R u57 Z2099 57),(R Z5992 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2962 121),Z6937,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4528 u48 48) u112 112),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u62 Z1516 62),Z5456,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6300,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3323,(R (R Z7128 u28 28) u74 74),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4820 u76 76) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1760,(R Z5600 u96 96),Z1760,Z1760⟩,⟨(R u121 Z2550 121),Z6656,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3531,Z7398,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3823,(R (R Z7739 u28 28) u116 116),(R u20 Z161 20)⟩,⟨Z1056,Z4991,Z1056,Z1056⟩,⟨Z1957,(R (R Z5768 u48 48) u112 112),Z1957,Z1957⟩,⟨(R u126 Z2816 126),(R Z6854 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4200 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5268,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2161,Z6052,Z2161,Z2161⟩,⟨(R u121 Z3046 121),Z6986,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z609,(R (R Z4653 u48 48) u112 112),Z609,Z609⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5490 u48 48) u112 112),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2330,Z6380,Z2330,Z2330⟩,⟨Z3376,Z7198,Z3376,Z3376⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z4849 u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5623 u96 96),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6716,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3611,(R (R Z7451 u28 28) u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3866,Z7808,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,Z5031,Z1103,Z1103⟩,⟨(R u7 Z1992 7),(R (R Z5817 u48 48) u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2864,(R Z6886 u74 74),Z2864,Z2864⟩⟩,⟨⟨(R u1 Z398 1),Z4339,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1372,Z5298,Z1372,Z1372⟩,⟨(R u99 Z2217 99),(R Z6128 u74 74),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R Z7051 u74 74) u116 116),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z652,(R Z4739 u76 76),Z652,Z652⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5528 u93 93),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u126 Z2380 126),(R Z6456 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3425,Z7260,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4883 u48 48) u76 76) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1846 99),(R (R Z5656 u48 48) u112 112),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u99 Z2659 99),Z6749,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3661,(R Z7520 u116 116),Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42364 ok42364)
