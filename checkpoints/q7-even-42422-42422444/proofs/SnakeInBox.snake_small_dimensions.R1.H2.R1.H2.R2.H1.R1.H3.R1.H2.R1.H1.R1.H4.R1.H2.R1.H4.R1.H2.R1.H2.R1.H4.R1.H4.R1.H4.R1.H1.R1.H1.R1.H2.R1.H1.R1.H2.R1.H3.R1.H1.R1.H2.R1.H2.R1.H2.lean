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
private def s31517 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 128649974464519) (lf 90117) (lf 90117)) (node (lf 3288653861) (lf 15435874362) (lf 3288653861) (lf 3288653861)) (node (lf 130306155323595) (lf 972852292208459784) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040730801) (lf 101166881767472) (lf 16040730801) (lf 16040730801))) (node (node (lf 42334217805837) (lf 1053958868151468056) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 9150566962934502342742) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 855760899175251980) (lf 48933972254741) (lf 48933972254741)) (lf 16779149532)) (node (node (lf 46730922074117) (lf 9150539909450900865052) (lf 46730922074117) (lf 46730922074117)) (node (lf 4094124061) (lf 137999044263956) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675162) (lf 792724797103849492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195179)) (node (node (lf 2214846491) (lf 128654404042796) (lf 2214846491) (lf 2214846491)) (node (lf 15503909065) (lf 1130522264866586662) (lf 15503909065) (lf 15503909065)) (node (lf 108203214782563847118798886) (lf 7453250305681208459296) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539301))) (node (node (node (lf 1204363) (lf 15435874315) (lf 1204363) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 8634058121173113978952) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898083468) (lf 7969714090555602108424) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023635) (lf 107764488405060) (lf 2023635) (lf 2023635))) (node (node (lf 385055) (lf 1117019159478976536) (lf 385055) (lf 385055)) (node (lf 1450129) (lf 128658162139236) (lf 1450129) (lf 1450129)) (node (lf 119311441748119) (lf 7453178237092054122508) (lf 119311441748119) (lf 119311441748119)) (lf 3318163)) (node (node (lf 100066162565266) (lf 819749694074175532) (lf 100066162565266) (lf 100066162565266)) (node (lf 12349472928) (lf 1130500273559961622) (lf 12349472928) (lf 12349472928)) (node (lf 14832738461) (lf 6272586621870053474326) (lf 14832738461) (lf 14832738461)) (lf 3440955)) (node (node (lf 14966579355) (lf 109963377180726) (lf 14966579355) (lf 14966579355)) (node (lf 57730333810761) (lf 1130514568956166192) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925227) (lf 765702103586127908) (lf 1925227) (lf 1925227)) (lf 3424633))) (node (node (node (lf 4630814725) (lf 1116978477548142616) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964941) (lf 9150548943038434689100) (lf 59926403964941) (lf 59926403964941)) (node (lf 1958095) (lf 7453277314084833198088) (lf 1958095) (lf 1958095)) (lf 8121147447)) (node (node (lf 2214731789) (lf 7822239228152575868956) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578662) (lf 1130485978969063432) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882073) (lf 7969786150348663422988) (lf 66526426882073) (lf 66526426882073)) (lf 3211535)) (node (node (lf 50029725442067) (lf 1026915279751823404) (lf 50029725442067) (lf 50029725442067)) (node (lf 46734412161093) (lf 1130514567479771162) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181475939) (lf 909828289865531414) (lf 7181475939) (lf 7181475939)) (lf 3195211)) (node (node (lf 3422904355) (lf 125356540198966) (lf 3422904355) (lf 3422904355)) (node (lf 50033081294923) (lf 1130525565012131902) (lf 50033081294923) (lf 50033081294923)) (node (lf 9224435015574619766954) (lf 7453277330577507614758) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3408255))) (node (node (node (lf 109960827576452) (lf 116553870163992) (lf 109960827576452) (lf 109960827576452)) (node (lf 1062946280693858444) (lf 8486466160781729382484) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 941365585509941392) (lf 8191264170624869285896) (lf 941365585509941392) (lf 941365585509941392)) (lf 1693419988264583256)) (node (node (lf 11879587985) (lf 7527172387765978988572) (lf 11879587985) (lf 11879587985)) (node (lf 9076626847213796245654) (lf 137998104690700) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354006204616) (lf 82470351585300) (lf 136354006204616) (lf 136354006204616)) (lf 3162395)) (node (node (lf 981871590588432522) (lf 8633995055385167888428) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377215173) (lf 1130534359092019232) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731139018789) (lf 7453232287984164061210) (lf 57731139018789) (lf 57731139018789)) (lf 3211609)) (node (node (lf 11611185285) (lf 1026932871938015290) (lf 11611185285) (lf 11611185285)) (node (lf 8634004080183119200394) (lf 138003608305758) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906676909) (lf 7969930279830390702118) (lf 15906676909) (lf 15906676909)) (lf 981879286095626284)))) (node (node (node (node (lf 155655) (lf 13422362631) (lf 155655) (lf 155655)) (node (lf 7046832167) (lf 1053967664244621370) (lf 7046832167) (lf 7046832167)) (node (lf 121509793849485) (lf 6493929528659879837704) (lf 121509793849485) (lf 121509793849485)) (node (lf 130857723101360) (lf 7969903263730184568880) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 95118293082253) (lf 1053959967663112216) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 136353804124246) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530437) (lf 972854491231715340) (lf 119311307530437) (lf 119311307530437)) (lf 7449862207)) (node (node (lf 1237015) (lf 119857237147676) (lf 1237015) (lf 1237015)) (node (lf 4228341815) (lf 138000118136852) (lf 4228341815) (lf 4228341815)) (node (lf 1810525) (lf 91266444738580) (lf 1810525) (lf 1810525)) (lf 3326251)) (node (node (lf 2080595991) (lf 9150611975841031946284) (lf 2080595991) (lf 2080595991)) (node (lf 117661570236610) (lf 1130500274902138922) (lf 117661570236610) (lf 117661570236610)) (node (lf 135805726941351) (lf 7453340377673756033056) (lf 135805726941351) (lf 135805726941351)) (lf 3211631))) (node (node (node (lf 1597587) (lf 1035953267949748324) (lf 1597587) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 136352864600136) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 828752500516749320) (lf 7449747535) (lf 7449747535)) (node (lf 2056371) (lf 118759604682840) (lf 2056371) (lf 2056371))) (node (node (lf 1302673) (lf 7527046286976412385308) (lf 1302673) (lf 1302673)) (node (lf 1466531) (lf 136355146301546) (lf 1466531) (lf 1466531)) (node (lf 14967038163) (lf 6272613637970259607564) (lf 14967038163) (lf 14967038163)) (lf 3178761)) (node (node (lf 963870386419851410) (lf 8043600165833586163756) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 5570650179) (lf 1130517865746268182) (lf 5570650179) (lf 5570650179)) (node (lf 6376087639) (lf 828750302432985110) (lf 6376087639) (lf 6376087639)) (lf 3211583)) (node (node (lf 8191210140627843104918) (lf 112162400469046) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14027399365) (lf 138000521297968) (lf 14027399365) (lf 14027399365)) (node (lf 61030076801099) (lf 792723701350400036) (lf 61030076801099) (lf 61030076801099)) (lf 3539321))) (node (node (node (lf 11074117765) (lf 954857684640038936) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238057828838834188) (lf 8634058123372137234508) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12396576851988690042896) (lf 909828288926007304) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 7986798647)) (node (node (lf 3288473609) (lf 8633895967397272535068) (lf 3288473609) (lf 3288473609)) (node (lf 101717107957927) (lf 1130494775062216712) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426767385) (lf 855760901994168332) (lf 66526426767385) (lf 66526426767385)) (lf 3326223)) (node (node (lf 85231410240267290920763402) (lf 7527172396562072010796) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 97926090784102505085681668) (lf 1130534358689366042) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772459235) (lf 8781623039076013375510) (lf 15772459235) (lf 15772459235)) (lf 3457357)) (node (node (lf 12013838499) (lf 8486529194683838267446) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 1130525565414785092) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742765) (lf 882806693175001126) (lf 7315742765) (lf 7315742765)) (lf 9328607256))) (node (node (node (lf 109960827576452) (lf 128649974464536) (lf 109960827576452) (lf 109960827576452)) (node (lf 4228259887) (lf 8634058127770183745620) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 936823496263729160) (lf 6107619411) (lf 6107619411)) (lf 136905708208312)) (node (node (lf 1543675923) (lf 8412616103305648078876) (lf 1543675923) (lf 1543675923)) (node (lf 16711622839) (lf 1130493675819008012) (lf 16711622839) (lf 16711622839)) (node (lf 52232909840411) (lf 101165404733460) (lf 52232909840411) (lf 52232909840411)) (lf 3293467)) (node (node (lf 51129505521691) (lf 8412670155297269645356) (lf 51129505521691) (lf 51129505521691)) (node (lf 117111747289221) (lf 138001058660388) (lf 117111747289221) (lf 117111747289221)) (node (lf 107598678076773038304034852) (lf 909828290133966874) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3440987)) (node (node (lf 1026915284114751620) (lf 14227767354) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 5682227753418909384712) (lf 1679437) (lf 1679437)) (node (lf 61030076833871) (lf 909828291207708714) (lf 61030076833871) (lf 61030076833871)) (lf 100064886734902)))) (node (node (node (node (lf 286739) (lf 1053954472319729740) (lf 286739) (lf 286739)) (node (lf 7046733833) (lf 8412634141893413404744) (lf 7046733833) (lf 7046733833)) (node (lf 121510062301325) (lf 675614717875765256) (lf 121510062301325) (lf 121510062301325)) (node (lf 974947) (lf 8191327243009885143088) (lf 974947) (lf 974947))) (node (node (lf 6346382602072256233604) (lf 1117012562409111576) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288702993) (lf 125358956118106) (lf 3288702993) (lf 3288702993)) (node (lf 118761551708356) (lf 5682272791614206427148) (lf 118761551708356) (lf 118761551708356)) (lf 3162371)) (node (node (lf 84022336846697872777953286) (lf 9150566931048665137180) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819308721) (lf 138002265882644) (lf 12819308721) (lf 12819308721)) (node (lf 6241820749) (lf 96764002959380) (lf 6241820749) (lf 6241820749)) (lf 3211569)) (node (node (lf 6375596055) (lf 12214288438) (lf 6375596055) (lf 6375596055)) (node (lf 126458200178882) (lf 1130517867088445482) (lf 126458200178882) (lf 126458200178882)) (node (lf 66527500755045) (lf 6494001601647080685604) (lf 66527500755045) (lf 66527500755045)) (lf 3482023))) (node (node (node (lf 872488965) (lf 819740897712504856) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 8043735291414593568844) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448523) (lf 828753600028393480) (lf 14027448523) (lf 14027448523)) (node (lf 1126035161941164210) (lf 7969930296323065118788) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1433739) (lf 94568469331996) (lf 1433739) (lf 1433739)) (node (lf 12416606373) (lf 137998105485324) (lf 12416606373) (lf 12416606373)) (node (lf 16577650839) (lf 7453223273088327909388) (lf 16577650839) (lf 16577650839)) (lf 3326217)) (node (node (lf 18143619768329) (lf 8633895976193365557292) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161584323) (lf 1130491477735243802) (lf 14161584323) (lf 14161584323)) (node (lf 122610177982670) (lf 7453223278585886048278) (lf 122610177982670) (lf 122610177982670)) (lf 3350935)) (node (node (lf 1297054836638056464) (lf 9150539923744552026166) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 14027399305) (lf 138002669437008) (lf 14027399305) (lf 14027399305)) (node (lf 13355938164705535475786) (lf 855774096133701668) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3391869))) (node (node (node (lf 73735) (lf 1026915279751708696) (lf 73735) (lf 73735)) (node (lf 95119232770189) (lf 128656551526476) (lf 95119232770189) (lf 95119232770189)) (node (lf 1513254010118275088) (lf 7453340364479616499720) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 16712130743)) (node (node (lf 5436219409) (lf 954848888547131420) (lf 5436219409) (lf 5436219409)) (node (lf 135802102669479) (lf 1130507969201946632) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903762043093) (lf 7969903243938975268876) (lf 136903762043093) (lf 136903762043093)) (lf 3277077)) (node (node (lf 87421711769747) (lf 8633977040986658373676) (lf 87421711769747) (lf 87421711769747)) (node (lf 117111478853827) (lf 1130500274231050272) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007363) (lf 828750302701420570) (lf 15504007363) (lf 15504007363)) (lf 3260753)) (node (node (lf 15235080355) (lf 954873077803057210) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 1130525565817438282) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941739) (lf 999900283486847014) (lf 1941739) (lf 1941739)) (lf 981870490002604060))) (node (node (node (lf 352267) (lf 981894675969933336) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 128657088397396) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 675616911396077580) (lf 14295916739) (lf 14295916739)) (lf 958557)) (node (node (lf 5570256915) (lf 8412634117704157593628) (lf 5570256915) (lf 5570256915)) (node (lf 34638576115739) (lf 138001058463756) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610379350219) (lf 747685501624123412) (lf 122610379350219) (lf 122610379350219)) (lf 3244321)) (node (node (lf 121506840682651) (lf 117659287601196) (lf 121506840682651) (lf 121506840682651)) (node (lf 7822338331541218279556) (lf 137999715991588) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 129757741859012) (lf 7674755346455666966554) (lf 129757741859012) (lf 129757741859012)) (lf 3211615)) (node (node (lf 6912663591) (lf 14362001466) (lf 6912663591) (lf 6912663591)) (node (lf 44535388921869) (lf 630578721601978376) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943847) (lf 7674755355251759988778) (lf 16040943847) (lf 16040943847)) (lf 12214255627)))) (node (node (node (node (lf 1138821) (lf 14630871130) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 8412670170690432434248) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 6125039683181291503624) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811059) (lf 972881985465417790) (lf 811059) (lf 811059))) (node (node (lf 7527046286980775231620) (lf 16643981336) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1450159) (lf 8486529214475047567450) (lf 1450159) (lf 1450159)) (node (lf 52232775720983) (lf 6125012663782550487052) (lf 52232775720983) (lf 52232775720983)) (lf 3227907)) (node (node (lf 84023517546408279781031942) (lf 136349911810076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104465954111648) (lf 1130491477466808342) (lf 104465954111648) (lf 104465954111648)) (node (lf 14832853197) (lf 936859778536783892) (lf 14832853197) (lf 14832853197)) (lf 3424567)) (node (node (lf 12819112095) (lf 1116992771199549494) (lf 12819112095) (lf 12819112095)) (node (lf 44535120437257) (lf 1130534359763107882) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738633) (lf 747687705076613156) (lf 66527500738633) (lf 66527500738633)) (lf 3506547))) (node (node (node (lf 1409392645) (lf 954848888546885656) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 8634031101774372962380) (lf 1417261) (lf 1417261)) (node (lf 1695947) (lf 7453250292487068925960) (lf 1695947) (lf 1695947)) (node (lf 2023543) (lf 972891875701358672) (lf 2023543) (lf 2023543))) (node (node (lf 1695919) (lf 9150359765465805717532) (lf 1695919) (lf 1695919)) (node (lf 1507492) (lf 138001460928574) (lf 1507492) (lf 1507492)) (node (lf 66526426882133) (lf 828755799320117260) (lf 66526426882133) (lf 66526426882133)) (lf 3260685)) (node (node (lf 48930482233365) (lf 954857684640153644) (lf 48930482233365) (lf 48930482233365)) (node (lf 1859779) (lf 1130496975293464602) (lf 1859779) (lf 1859779)) (node (lf 122609909481630) (lf 8191102048734865047574) (lf 122609909481630) (lf 122609909481630)) (lf 3227973)) (node (node (lf 88521290514576) (lf 9150548930943806783542) (lf 88521290514576) (lf 88521290514576)) (node (lf 119310502109321) (lf 1130511271360757822) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407411765419) (lf 828755801064947750) (lf 131407411765419) (lf 131407411765419)) (lf 3506557))) (node (node (node (lf 1677860873) (lf 12214255640) (lf 1677860873) (lf 1677860873)) (node (lf 130303739076749) (lf 9150611993433217990732) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432137) (lf 7969876220142187741192) (lf 14027432137) (lf 14027432137)) (lf 1117028512710705334)) (node (node (lf 14026940557) (lf 1026906483658801180) (lf 14026940557) (lf 14026940557)) (node (lf 135802505322647) (lf 1130522262853320712) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311374647496) (lf 720658405899026452) (lf 119311374647496) (lf 119311374647496)) (lf 3227927)) (node (node (lf 711654513434574986) (lf 8043699245025388494892) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125908377182403) (lf 1130514567882424352) (lf 125908377182403) (lf 125908377182403)) (node (lf 8634112179769926238370) (lf 7010501423015074758682) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424597)) (node (node (lf 6778363941) (lf 1026930672914726970) (lf 6778363941) (lf 6778363941)) (node (lf 120410282221763) (lf 138002668781648) (lf 120410282221763) (lf 120410282221763)) (node (lf 1941733) (lf 7969876236634862157862) (lf 1941733) (lf 1941733)) (lf 1116978478823964700))) (node (node (node (lf 1400971) (lf 1117004865827602456) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 9150611997831264501844) (lf 11879702699) (lf 11879702699)) (node (lf 14430134419) (lf 747674506507747340) (lf 14430134419) (lf 14430134419)) (lf 1711431637323710524)) (node (node (lf 12013756563) (lf 116558702215196) (lf 12013756563) (lf 12013756563)) (node (lf 11584834534455804051482) (lf 1130525561656688652) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 122610245066955) (lf 909815090625380372) (lf 122610245066955) (lf 122610245066955)) (lf 3260711)) (node (node (lf 990879889489084556) (lf 8412697176895033917484) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8412670172896167501956) (lf 138001058676774) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 129757741613220) (lf 6494001599448057430048) (lf 129757741613220) (lf 129757741613220)) (lf 3514795)) (node (node (lf 126455515504802) (lf 1035947767908483130) (lf 126455515504802) (lf 126455515504802)) (node (lf 100344827939109294114947084) (lf 747672307484491784) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911023) (lf 8781559999676346351658) (lf 16040911023) (lf 16040911023)) (lf 1053942377691824182))))) (node (node (node (node (node (lf 155653) (lf 128652189450298) (lf 155653) (lf 155653)) (node (lf 2617548809) (lf 15704342586) (lf 2617548809) (lf 2617548809)) (node (lf 114912724082829) (lf 74773770174472) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906513073) (lf 7453340386469849055280) (lf 15906513073) (lf 15906513073))) (node (node (lf 80999653353768227677749252) (lf 1117009263874179096) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 125358687682646) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400632900) (lf 882782497342128140) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7986864223)) (node (node (lf 10182728842672787832836) (lf 117658213859356) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4094009373) (lf 137999446966292) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029609626) (lf 101166210138132) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244331)) (node (node (lf 2214846487) (lf 136350985551916) (lf 2214846487) (lf 2214846487)) (node (lf 14430101699) (lf 1130525563401519142) (lf 14430101699) (lf 14430101699)) (node (lf 16040911075) (lf 7453277327278972731424) (lf 16040911075) (lf 16040911075)) (lf 3408231))) (node (node (node (lf 1335435) (lf 15704612970) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 125357748158536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 720650714149552136) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 972888582535184458) (lf 2023603) (lf 2023603))) (node (node (lf 647199) (lf 6715389547731715719196) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 136354743648356) (lf 1466419) (lf 1466419)) (node (lf 14967054551) (lf 7969687071156861091852) (lf 14967054551) (lf 14967054551)) (lf 3514795)) (node (node (lf 117658348609682) (lf 7379517379178834346028) (lf 117658348609682) (lf 117658348609682)) (node (lf 1597507) (lf 138001058545686) (lf 1597507) (lf 1597507)) (node (lf 995415378645057692) (lf 828747003898052630) (lf 995415378645057692) (lf 995415378645057692)) (lf 3473723)) (node (node (lf 12819095703) (lf 8633977046484216512566) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852041) (lf 1130517867491098672) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030211084363) (lf 828759099465662500) (lf 61030211084363) (lf 61030211084363)) (lf 3449251))) (node (node (node (lf 9463472261) (lf 819749693805658136) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 119860458373196) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 7969786148149640167432) (lf 16040845519) (lf 16040845519)) (lf 974951)) (node (node (lf 3288473613) (lf 8043600157037493141532) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 1130488177992351752) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426865737) (lf 882806691430170636) (lf 66526426865737) (lf 66526426865737)) (lf 3244303)) (node (node (lf 50031738724379) (lf 1035922479140782124) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042054213) (lf 1130517866014703642) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778806307) (lf 972878684648833046) (lf 6778806307) (lf 6778806307)) (lf 3260747)) (node (node (lf 6644129827) (lf 126456051843126) (lf 6644129827) (lf 6644129827)) (node (lf 58829174317131) (lf 138001460822078) (lf 58829174317131) (lf 58829174317131)) (node (lf 1941613) (lf 7969786164642314584102) (lf 1941613) (lf 1941613)) (lf 3441023))) (node (node (node (lf 109960827576452) (lf 119852807700504) (lf 109960827576452) (lf 109960827576452)) (node (lf 1433647) (lf 8634040113371674230868) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 909801898499457032) (lf 1728595) (lf 1728595)) (lf 1693419988130267224)) (node (node (lf 14027071633) (lf 7822320292945868685340) (lf 14027071633) (lf 14027071633)) (node (lf 9076653869361651826838) (lf 1130485979237498892) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 738675003700232212) (lf 1794139) (lf 1794139)) (lf 3195163)) (node (node (lf 1286173) (lf 9150503889449974857772) (lf 1286173) (lf 1286173)) (node (lf 117111478853765) (lf 1130494776941264932) (lf 117111478853765) (lf 117111478853765)) (node (lf 107598678076773038304280644) (lf 828755800259641370) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277145)) (node (node (lf 15369347237) (lf 1035940071326974010) (lf 15369347237) (lf 15369347237)) (node (lf 8634058124478226456714) (lf 1130534363252768862) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15906480301) (lf 972868785957175334) (lf 15906480301) (lf 15906480301)) (lf 11543863340)))) (node (node (node (node (lf 548871) (lf 13422362635) (lf 548871) (lf 548871)) (node (lf 7046750217) (lf 1117018059967332410) (lf 7046750217) (lf 7046750217)) (node (lf 121510062301381) (lf 828744803935240200) (lf 121510062301381) (lf 121510062301381)) (node (lf 15973613744) (lf 8191264192615101841456) (lf 15973613744) (lf 15973613744))) (node (node (lf 112711552868493) (lf 14630469656) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583343) (lf 9150611998930776129622) (lf 16040583343) (lf 16040583343)) (node (lf 121510599237829) (lf 999876089398591500) (lf 121510599237829) (lf 121510599237829)) (lf 210014640652382)) (node (node (lf 47832447000599) (lf 8412697168098940895260) (lf 47832447000599) (lf 47832447000599)) (node (lf 11732412989545260630046) (lf 138000520839188) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6241869909) (lf 101166478606356) (lf 6241869909) (lf 6241869909)) (lf 3391789)) (node (node (lf 4228112411) (lf 8634112148975479734316) (lf 4228112411) (lf 4228112411)) (node (lf 126457663258818) (lf 138001058709546) (lf 126457663258818) (lf 126457663258818)) (node (lf 16040911015) (lf 7674755349754201849888) (lf 16040911015) (lf 16040911015)) (lf 3285391))) (node (node (node (lf 1597603) (lf 1053967666459263076) (lf 1597603) (lf 1597603)) (node (lf 129204361732267) (lf 8486529204579442917448) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989323) (lf 7969732104954111623176) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 7453367415764194721854) (lf 1859795) (lf 1859795))) (node (node (lf 1433745) (lf 7822194192156302082076) (lf 1433745) (lf 1433745)) (node (lf 1466515) (lf 9150621013826612281444) (lf 1466515) (lf 1466515)) (node (lf 14430134423) (lf 828750301761896460) (lf 14430134423) (lf 14430134423)) (lf 3211529)) (node (node (lf 18143619768341) (lf 100067101294636) (lf 18143619768341) (lf 18143619768341)) (node (lf 6644392003) (lf 1130525562327777302) (lf 6644392003) (lf 6644392003)) (node (lf 6376087631) (lf 7453205264187376533526) (lf 6376087631) (lf 6376087631)) (lf 3244351)) (node (node (lf 1318945) (lf 8412634131997808754742) (lf 1318945) (lf 1318945)) (node (lf 14564270277) (lf 1130534360165761072) (lf 14564270277) (lf 14564270277)) (node (lf 61030076801067) (lf 909828290805055524) (lf 61030076801067) (lf 61030076801067)) (lf 3187075))) (node (node (node (lf 13221601413) (lf 963864884028997656) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307602444) (lf 9150566957436944203852) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12396576851988690042896) (lf 936849886690279432) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 7986667575)) (node (node (lf 5435957257) (lf 9150404801462079504412) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091751) (lf 1130496974085505032) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691760790363645214744) (lf 7674728317161321299980) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3178773)) (node (node (lf 85232590831888008332066826) (lf 7822320301741961707564) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926681079912863791333380) (lf 1130493677161185312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789635) (lf 6051252716781923729434) (lf 15369789635) (lf 15369789635)) (lf 3178833)) (node (node (lf 15235063971) (lf 8634103147273783115830) (lf 15235063971) (lf 15235063971)) (node (lf 58829979639883) (lf 1130534361507938372) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315693645) (lf 909828290939273254) (lf 7315693645) (lf 7315693645)) (lf 196615))) (node (node (node (lf 1138699) (lf 136347495383064) (lf 1138699) (lf 1138699)) (node (lf 7449485359) (lf 9150566961834990714964) (lf 7449485359) (lf 7449485359)) (node (lf 5839151123) (lf 8191327221019652587528) (lf 5839151123) (lf 5839151123)) (lf 16711876792)) (node (node (lf 1812111379) (lf 8633977032190565351452) (lf 1812111379) (lf 1812111379)) (node (lf 2039993) (lf 1130494775330652172) (lf 2039993) (lf 2039993)) (node (lf 50033349713947) (lf 909811792090447892) (lf 50033349713947) (lf 50033349713947)) (lf 3326235)) (node (node (lf 15944730714125) (lf 8486457131592242069548) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311429) (lf 1130507971080994852) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307497681061) (lf 972878684917268506) (lf 130307497681061) (lf 130307497681061)) (lf 3473755)) (node (node (lf 1368103) (lf 1035944469373550650) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 5903588682303826657288) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960527) (lf 972878685991010346) (lf 7449960527) (lf 7449960527)) (lf 918834384642424843)))) (node (node (node (node (lf 548883) (lf 1117004867103031372) (lf 548883) (lf 548883)) (node (lf 7046832137) (lf 8633995070778330677320) (lf 7046832137) (lf 7046832137)) (node (lf 130306155323533) (lf 5903651732698609958920) (lf 130306155323533) (lf 130306155323533)) (node (lf 974931) (lf 972874283515314224) (lf 974931) (lf 974931))) (node (node (lf 7526974222789667537028) (lf 15301640216) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1369121227842879504) (lf 126458467762266) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 120960574963908) (lf 7453160222693544607756) (lf 120960574963908) (lf 120960574963908)) (lf 3187075)) (node (node (lf 84023517438318590189256710) (lf 125354795368476) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819308705) (lf 138003608223764) (lf 12819308705) (lf 12819308705)) (node (lf 6241820701) (lf 111063023042580) (lf 6241820701) (lf 6241820701)) (lf 3309873)) (node (node (lf 6375858207) (lf 1026920777309962294) (lf 6375858207) (lf 6375858207)) (node (lf 1646665) (lf 1130522265135022122) (lf 1646665) (lf 1646665)) (node (lf 7047274597) (lf 828753601907441700) (lf 7047274597) (lf 7047274597)) (lf 3359091))) (node (node (node (lf 1409359877) (lf 85765799510040) (lf 1409359877) (lf 1409359877)) (node (lf 1053937981860438154) (lf 116561923440716) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1712335) (lf 7453232278088559411208) (lf 1712335) (lf 1712335)) (node (lf 991349) (lf 936856481612562500) (lf 991349) (lf 991349))) (node (node (lf 1695883) (lf 8412490002516081475612) (lf 1695883) (lf 1695883)) (node (lf 12349489316) (lf 137999716098084) (lf 12349489316) (lf 12349489316)) (node (lf 9076798002144061571222) (lf 7969732107153134878732) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178765)) (node (node (lf 48930482233367) (lf 9150404810258172526636) (lf 48930482233367) (lf 48930482233367)) (node (lf 15235326147) (lf 1130493676758532122) (lf 15235326147) (lf 15235326147)) (node (lf 1004422578034032798) (lf 828753600967917590) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3547567)) (node (node (lf 1297054836638023696) (lf 8043744286519220420662) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 14564270217) (lf 138003608961118) (lf 14564270217) (lf 14564270217)) (node (lf 13355938164705535475754) (lf 909817291662245924) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3416479))) (node (node (node (lf 188423) (lf 1116987273641295896) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 136353133035596) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858317001) (lf 7969849198544423469064) (lf 114912858317001) (lf 114912858317001)) (lf 16577781975)) (node (node (lf 9731940489) (lf 963856087936090140) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841239) (lf 1130511267736879112) (lf 105015642841239) (lf 105015642841239)) (node (lf 136903762043081) (lf 909804097522712588) (lf 136903762043081) (lf 136903762043081)) (lf 3326229)) (node (node (lf 120407194837147) (lf 9150485875051465343020) (lf 120407194837147) (lf 120407194837147)) (node (lf 125907571876035) (lf 138001058627616) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 7453205266386399789082) (lf 15504007331) (lf 15504007331)) (lf 3293521)) (node (node (lf 12013887651) (lf 963880277192015930) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385855918090) (lf 138002266128458) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906726117) (lf 101166210678822) (lf 15906726117) (lf 15906726117)) (lf 10470121500))) (node (node (node (lf 614411) (lf 13422362648) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 136353669906516) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 693631310173995020) (lf 14295916691) (lf 14295916691)) (lf 893021)) (node (node (lf 10403111059) (lf 8486421093999130017820) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 1130507969470382092) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350171) (lf 765699900402040852) (lf 122610379350171) (lf 122610379350171)) (lf 3277089)) (node (node (lf 121506840682637) (lf 8412679162496524402732) (lf 121506840682637) (lf 121506840682637)) (node (lf 8412634141899923931268) (lf 1130534359360454692) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 129757741858980) (lf 909811794104107034) (lf 129757741858980) (lf 129757741858980)) (lf 3277151)) (node (node (lf 88859811120685952352403462) (lf 1117010363385823290) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 675614712372822024) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943823) (lf 7969903260431649685546) (lf 16040943823) (lf 16040943823)) (lf 12214951990)))) (node (node (node (node (lf 1204357) (lf 1053962168901124186) (lf 1204357) (lf 1204357)) (node (lf 58827026571307) (lf 8634031099575349706824) (lf 58827026571307) (lf 58827026571307)) (node (lf 8707800064226900869260) (lf 6493974564656153624584) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13651122103079349665842) (lf 999903583229689918) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 253969) (lf 1035953265466703896) (lf 253969) (lf 253969)) (node (lf 11879686289) (lf 8634103167064992415834) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215151126) (lf 6272586616372495335436) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260675)) (node (node (lf 118208171532435) (lf 8486529180390187106332) (lf 118208171532435) (lf 118208171532435)) (node (lf 12752191664) (lf 1130493676490096662) (lf 12752191664) (lf 12752191664)) (node (lf 14832853149) (lf 111057654333460) (lf 14832853149) (lf 14832853149)) (lf 3522871)) (node (node (lf 14966595743) (lf 7527172402059630149686) (lf 14966595743) (lf 14966595743)) (node (lf 57730333745221) (lf 138001058758704) (lf 57730333745221) (lf 57730333745221)) (node (lf 8121032805) (lf 7010528450110397169700) (lf 8121032805) (lf 8121032805)) (lf 3252619))) (node (node (node (lf 2483134469) (lf 10469212184) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 9150539935839179931724) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 7969759126551875895304) (lf 14966972619) (lf 14966972619)) (node (lf 991351) (lf 999917871512141912) (lf 991351) (lf 991351))) (node (node (lf 927837191354318986) (lf 819740897981153308) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1499191) (lf 138003608412254) (lf 1499191) (lf 1499191)) (node (lf 48934106603545) (lf 7453250294686092181516) (lf 48934106603545) (lf 48934106603545)) (lf 3293453)) (node (node (lf 48929945329673) (lf 963864884029112364) (lf 48929945329673) (lf 48929945329673)) (node (lf 14161633475) (lf 1130500273828397082) (lf 14161633475) (lf 14161633475)) (node (lf 1004422578034032798) (lf 7453250300183650320406) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3260741)) (node (node (lf 1335331) (lf 119858981978166) (lf 1335331) (lf 1335331)) (node (lf 119311039013001) (lf 1130514569895690302) (lf 119311039013001) (lf 119311039013001)) (node (lf 9224444023324234498250) (lf 7010528451209908797478) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3539325))) (node (node (node (lf 4899151881) (lf 1053942375476805656) (lf 4899151881) (lf 4899151881)) (node (lf 1062946280693907620) (lf 8634112166567665778764) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912724066449) (lf 882780300735184904) (lf 114912724066449) (lf 114912724066449)) (lf 2039929)) (node (node (lf 10805715081) (lf 1035913683047759900) (lf 10805715081) (lf 10805715081)) (node (lf 7010591510958326464662) (lf 1130525561388253192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354006221012) (lf 792716001010696212) (lf 136354006221012) (lf 136354006221012)) (lf 3277079)) (node (node (lf 8043492070650799079562) (lf 112161729380396) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117111747322053) (lf 1130517866417356832) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 7453223280784909303834) (lf 1876069) (lf 1876069)) (lf 3490133)) (node (node (lf 11611185315) (lf 1053952271081603130) (lf 11611185315) (lf 11611185315)) (node (lf 129206375243971) (lf 1130534362313244752) (lf 129206375243971) (lf 129206375243971)) (node (lf 1941709) (lf 7969903258232626429990) (lf 1941709) (lf 1941709)) (lf 819749693805658123))) (node (node (node (lf 1663115) (lf 14227767320) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 9150621005030519259220) (lf 11879702695) (lf 11879702695)) (node (lf 14698569923) (lf 765688905285664780) (lf 14698569923) (lf 14698569923)) (lf 2056429)) (node (node (lf 945853788618670227) (lf 8412670146501176623132) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11584825526706189451290) (lf 137998105378828) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 122610245001371) (lf 972865486348091412) (lf 122610245001371) (lf 122610245001371)) (lf 3309863)) (node (node (lf 120956816408716) (lf 8634058105779951190060) (lf 120956816408716) (lf 120956816408716)) (node (lf 15503794371) (lf 1130507971215212582) (lf 15503794371) (lf 15503794371)) (node (lf 1892455) (lf 828753601639006240) (lf 1892455) (lf 1892455)) (lf 3375461)) (node (node (lf 126456052375714) (lf 1053962166686400570) (lf 126456052375714) (lf 126456052375714)) (node (lf 100344827939109294114897932) (lf 792708304429285384) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1076488969238724782) (lf 972870984980430890) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 112159514787898))))) (node (node (node (node (node (lf 286725) (lf 136348770959418) (lf 286725) (lf 286725)) (node (lf 7046750245) (lf 16643981370) (lf 7046750245) (lf 7046750245)) (node (lf 121509793849541) (lf 5903633718300100444168) (lf 121509793849541) (lf 121509793849541)) (node (lf 15973843152) (lf 7969849220534656024624) (lf 15973843152) (lf 15973843152))) (node (node (lf 81000833945388945089052676) (lf 14362001432) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 126458199326806) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400632852) (lf 909804095509004300) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7986864191)) (node (node (lf 83418980732527781374738436) (lf 8412679153700431380508) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564735) (lf 137999715434516) (lf 1564735) (lf 1564735)) (node (lf 9224362949183415074970) (lf 855775192826560532) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260715)) (node (node (lf 4228128799) (lf 8486529189186280128556) (lf 4228128799) (lf 4228128799)) (node (lf 15503909059) (lf 137999850209318) (lf 15503909059) (lf 15503909059)) (node (lf 15504007335) (lf 792721502327144480) (lf 15504007335) (lf 15504007335)) (lf 3457383))) (node (node (node (lf 1597579) (lf 16643981323) (lf 1597579) (lf 1597579)) (node (lf 90068884532267570048622602) (lf 126457259802696) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465227) (lf 6125057697579801018376) (lf 5436465227) (lf 5436465227)) (node (lf 2056419) (lf 111063023288394) (lf 2056419) (lf 2056419))) (node (node (lf 81605370723245044590002182) (lf 774704901707366428) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 128658296356966) (lf 3959873587) (lf 3959873587)) (node (lf 16577667287) (lf 6051252709085342334988) (lf 16577667287) (lf 16577667287)) (lf 3547567)) (node (node (lf 117659959222418) (lf 7527091331768779194412) (lf 117659959222418) (lf 117659959222418)) (node (lf 5033730115) (lf 1130507970141470742) (lf 5033730115) (lf 5033730115)) (node (lf 1826911) (lf 7453178242589612261398) (lf 1826911) (lf 1826911)) (lf 3506491)) (node (node (lf 14966579351) (lf 7822338321638029361206) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874249) (lf 1130522265537675312) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030211084331) (lf 7453277329477995986980) (lf 61030211084331) (lf 61030211084331)) (lf 3473785))) (node (node (node (lf 11074084997) (lf 94561892663320) (lf 11074084997) (lf 11074084997)) (node (lf 90671650296583557193433100) (lf 8412697194487219961932) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1712209) (lf 792708308187611144) (lf 1712209) (lf 1712209)) (lf 974935)) (node (node (lf 5435957261) (lf 100066027552796) (lf 5435957261) (lf 5435957261)) (node (lf 11437512780695877238806) (lf 1130491476527284232) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48933972287513) (lf 909828289194442764) (lf 48933972287513) (lf 48933972287513)) (lf 3260687)) (node (node (lf 50031738740763) (lf 1053936877918699564) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042086981) (lf 1130525562596212762) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 999900282413105174) (lf 7181492323) (lf 7181492323)) (lf 3342667)) (node (node (lf 11208532131) (lf 128655075131446) (lf 11208532131) (lf 11208532131)) (node (lf 50032947060803) (lf 1130534361105285182) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315742821) (lf 792724800862027814) (lf 7315742821) (lf 7315742821)) (lf 85771235328007))) (node (node (node (lf 13422895236) (lf 475160) (lf 13422895236) (lf 13422895236)) (node (lf 3288719403) (lf 9150548947436481200212) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 8781559980984648679432) (lf 5839167571) (lf 5839167571)) (lf 16712122584)) (node (node (lf 14027202705) (lf 8043681221830785957916) (lf 14027202705) (lf 14027202705)) (node (lf 9076653868811560468630) (lf 1130488178260787212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52233044189211) (lf 747682203089190932) (lf 52233044189211) (lf 52233044189211)) (lf 3244315)) (node (node (lf 18143888236565) (lf 7896161321232462676012) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907571875973) (lf 1130496975964553252) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076773038304280612) (lf 7453250302382673575962) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359067)) (node (node (lf 125905692565637) (lf 1053954470104891450) (lf 125905692565637) (lf 125905692565637)) (node (lf 8634058123378647646346) (lf 138004682096744) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1957999) (lf 7453277332776530870314) (lf 1957999) (lf 1957999)) (lf 1116987274916986924)))) (node (node (node (node (lf 155659) (lf 981896878281670732) (lf 155659) (lf 155659)) (node (lf 3288637449) (lf 1053968763756265530) (lf 3288637449) (lf 3288637449)) (node (lf 130306155323589) (lf 7453160220494521352200) (lf 130306155323589) (lf 130306155323589)) (node (lf 15839396016) (lf 909823888732012592) (lf 15839396016) (lf 15839396016))) (node (node (lf 112710479093893) (lf 1035947767908483096) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 9150621006130030886998) (lf 1450033) (lf 1450033)) (node (lf 990910679573217476) (lf 76972793430028) (lf 990910679573217476) (lf 990910679573217476)) (lf 210014640652350)) (node (node (lf 47832446984211) (lf 8486484144393913319452) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819292319) (lf 16845832212) (lf 12819292319) (lf 12819292319)) (node (lf 6241869901) (lf 909820588183601172) (lf 6241869901) (lf 6241869901)) (lf 3457325)) (node (node (lf 6375596059) (lf 918834384642457654) (lf 6375596059) (lf 6375596059)) (node (lf 126458200129730) (lf 1130507971483648042) (lf 126458200129730) (lf 126458200129730)) (node (lf 16577781927) (lf 909815092638990368) (lf 16577781927) (lf 16577781927)) (lf 3309935))) (node (node (node (lf 873787397950750852) (lf 1117021359777448042) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 129204227498147) (lf 9150611991234194735176) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731147) (lf 738665112659066888) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 909831585313407038) (lf 1859763) (lf 1859763))) (node (node (lf 1695889) (lf 7895981168451274506268) (lf 1695889) (lf 1695889)) (node (lf 12282388643) (lf 9150639028225121796196) (lf 12282388643) (lf 12282388643)) (node (lf 16577716439) (lf 7453205258689818394636) (lf 16577716439) (lf 16577716439)) (lf 3227913)) (node (node (lf 13745439023113) (lf 8412535047308448284716) (lf 13745439023113) (lf 13745439023113)) (node (lf 1614019) (lf 137998776467478) (lf 1614019) (lf 1614019)) (node (lf 12913148743045081579550) (lf 7969714098252183502870) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3277119)) (node (node (lf 10625473221738958618640) (lf 9150503894947532996662) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13490495625) (lf 138001461477438) (lf 13490495625) (lf 13490495625)) (node (lf 61030076604459) (lf 101166076461092) (lf 61030076604459) (lf 61030076604459)) (lf 3219847))) (node (node (node (lf 13221798021) (lf 981879282806915096) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 125358016593996) (lf 97318390292645) (lf 97318390292645)) (node (lf 1513254010252525584) (lf 972878683709308936) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 16712130791)) (node (node (lf 3288604689) (lf 900805692213379100) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091735) (lf 1130500272620437512) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691900403601361141784) (lf 882782499758440460) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3195157)) (node (node (lf 85232590957989897477251082) (lf 7896107278036934131756) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 97926681115941660810297348) (lf 1130494776672829472) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369789603) (lf 6125039693076896153626) (lf 15369789603) (lf 15369789603)) (lf 3211601)) (node (node (lf 11476983971) (lf 9150611981338590085174) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 1130517869235929162) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315693613) (lf 936849888703545382) (lf 7315693613) (lf 7315693613)) (lf 1138712))) (node (node (node (lf 106507) (lf 918844280247222296) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 125358553464916) (lf 3154468903) (lf 3154468903)) (node (lf 14430150867) (lf 972852293282758664) (lf 14430150867) (lf 14430150867)) (lf 2056427)) (node (node (lf 1812127763) (lf 8043699236229295472668) (lf 1812127763) (lf 1812127763)) (node (lf 34638710399003) (lf 1130496974353940492) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765570287955625001034) (lf 972862187813158932) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3178785)) (node (node (lf 18143888187405) (lf 8634031084182186917932) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377182341) (lf 1130514568150859812) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909316706469) (lf 999900282681540634) (lf 125909316706469) (lf 125909316706469)) (lf 3490139)) (node (node (lf 3691307043) (lf 1053958868151468090) (lf 3691307043) (lf 3691307043)) (node (lf 51132727140427) (lf 7453115184498247565320) (lf 51132727140427) (lf 51132727140427)) (node (lf 7449927759) (lf 7453340383171314171946) (lf 7449927759) (lf 7449927759)) (lf 918834388870463542)))) (node (node (node (node (lf 548899) (lf 14228217940) (lf 548899) (lf 548899)) (node (lf 1333122667527847972) (lf 8043735289215570313288) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 130305886822541) (lf 7453178234893030866952) (lf 130305886822541) (lf 130305886822541)) (node (lf 974899) (lf 8781623053369664536624) (lf 974899) (lf 974899))) (node (node (lf 7527046280383705464964) (lf 15435874328) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 128657491050586) (lf 11879702701) (lf 11879702701)) (node (lf 120960776315076) (lf 675616916899020812) (lf 120960776315076) (lf 120960776315076)) (lf 3195139)) (node (node (lf 84023517546404981246148614) (lf 126454307012636) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819243169) (lf 138004682096660) (lf 12819243169) (lf 12819243169)) (node (lf 6241755165) (lf 118759604551700) (lf 6241755165) (lf 6241755165)) (lf 3359031)) (node (node (lf 10805829787) (lf 1035927976698921014) (lf 10805829787) (lf 10805829787)) (node (lf 48933703852101) (lf 1130525563669954602) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121032807) (lf 7453232293481722200100) (lf 8121032807) (lf 8121032807)) (lf 3391859))) (node (node (node (lf 2483101701) (lf 900805692213133336) (lf 2483101701) (lf 2483101701)) (node (lf 1053936882281627786) (lf 8412670172889455689804) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14966989007) (lf 7969741112153366380552) (lf 14966989007) (lf 14966989007)) (node (lf 958565) (lf 972885278631592004) (lf 958565) (lf 958565))) (node (node (lf 1433759) (lf 8486276978811053899804) (lf 1433759) (lf 1433759)) (node (lf 1507506) (lf 138000118751274) (lf 1507506) (lf 1507506)) (node (lf 1777753) (lf 828753600296828940) (lf 1777753) (lf 1777753)) (lf 3195149)) (node (node (lf 48929945346057) (lf 900814488306401324) (lf 48929945346057) (lf 48929945346057)) (node (lf 1663171) (lf 1130494776270176282) (lf 1663171) (lf 1663171)) (node (lf 122610177982622) (lf 7453232285785140805654) (lf 122610177982622) (lf 122610177982622)) (lf 3178821)) (node (node (lf 10805829789) (lf 117659958689846) (lf 10805829789) (lf 10805829789)) (node (lf 119311039013061) (lf 16845832296) (lf 119311039013061) (lf 119311039013061)) (node (lf 131407411962059) (lf 8191327236412815376420) (lf 131407411962059) (lf 131407411962059)) (lf 3441021))) (node (node (node (lf 319495) (lf 918834384642424856) (lf 319495) (lf 319495)) (node (lf 130304007577765) (lf 8486529206778466173004) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448525) (lf 855758702970912776) (lf 14027448525) (lf 14027448525)) (lf 16577781943)) (node (node (lf 10805715085) (lf 981870486714007580) (lf 10805715085) (lf 10805715085)) (node (lf 100617327796375) (lf 1130514566271811592) (lf 100617327796375) (lf 100617327796375)) (node (lf 136903762026697) (lf 936825695286984716) (lf 136903762026697) (lf 136903762026697)) (lf 3162391)) (node (node (lf 120407060603027) (lf 7822338316140471222316) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111747289283) (lf 1130507970812559392) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772442819) (lf 7969714100451206758426) (lf 15772442819) (lf 15772442819)) (lf 3342673)) (node (node (lf 15235113123) (lf 981894675969933370) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 1130534361910591562) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726093) (lf 1071957877524906022) (lf 15906726093) (lf 15906726093)) (lf 1026906486276390940))) (node (node (node (lf 1155211) (lf 13690830872) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 8486529211176512684116) (lf 7449468967) (lf 7449468967)) (node (lf 14698602707) (lf 720652908340871180) (lf 14698602707) (lf 14698602707)) (lf 892989)) (node (node (lf 12013723795) (lf 8633995046589074866204) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 1130514566540247052) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733439179) (lf 792721498568917012) (lf 121510733439179) (lf 121510733439179)) (lf 3326241)) (node (node (lf 87971467575436) (lf 9150548925446248644652) (lf 87971467575436) (lf 87971467575436)) (node (lf 8412670170696942895236) (lf 1130496976098770982) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 125909249589412) (lf 972862188887408666) (lf 125909249589412) (lf 125909249589412)) (lf 3318163)) (node (node (lf 127005875298467) (lf 14630469690) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388872717) (lf 693629111150739464) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943791) (lf 8191264189316566958122) (lf 16040943791) (lf 16040943791)) (lf 1026920777309929483)))) (node (node (node (node (lf 1335429) (lf 1117012563684425818) (lf 1335429) (lf 1335429)) (node (lf 58827831877675) (lf 117661166649416) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898132620) (lf 828750301493461000) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056439) (lf 909834889216999492) (lf 2056439) (lf 2056439))) (node (node (lf 385041) (lf 1053967664244621336) (lf 385041) (lf 385041)) (node (lf 1450157) (lf 9150612001129799385178) (lf 1450157) (lf 1450157)) (node (lf 12618104419557713788950) (lf 828747003226963980) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3285391)) (node (node (lf 118209782145171) (lf 8634103132980131954716) (lf 118209782145171) (lf 118209782145171)) (node (lf 12752191648) (lf 1130494776001740822) (lf 12752191648) (lf 12752191648)) (node (lf 14832804045) (lf 118754235842580) (lf 14832804045) (lf 14832804045)) (lf 3359035)) (node (node (lf 10671579287) (lf 7822320307239519846454) (lf 10671579287) (lf 10671579287)) (node (lf 48933166948361) (lf 1130507971886301232) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047258185) (lf 7453250307880231714852) (lf 7047258185) (lf 7047258185)) (lf 3375481))) (node (node (node (lf 4630618117) (lf 1026906483658555416) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 117661435084876) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 765686710423339016) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 1071975465952804952) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 7379517370382741323804) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 1130480481410842632) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882121) (lf 7969759128750899150860) (lf 66526426882121) (lf 66526426882121)) (lf 3326221)) (node (node (lf 48930482233353) (lf 981879282807029804) (lf 48930482233353) (lf 48930482233353)) (node (lf 15235375299) (lf 138001058578458) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 765694407004733462) (lf 1859683) (lf 1859683)) (lf 3342661)) (node (node (lf 2885984291) (lf 8412697182392592056374) (lf 2885984291) (lf 2885984291)) (node (lf 972891882211803272) (lf 1130517868430622782) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 9224444023324234498218) (lf 7453250308979743342630) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3359103))) (node (node (node (lf 79791760533807327459983364) (lf 1116992771199516696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062946280693907596) (lf 9150639015030982262860) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027432081) (lf 7674755336560062316552) (lf 14027432081) (lf 14027432081)) (lf 13872496543863466164312)) (node (node (lf 11879456905) (lf 1053928081825677340) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925158) (lf 137997836943368) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117012018962530504) (lf 101165136265236) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3293463)) (node (node (lf 981871590655615114) (lf 8412634126500250615852) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 125907840344261) (lf 1130525562998865952) (lf 125907840344261) (lf 125907840344261)) (node (lf 59930430972003) (lf 738675008263716890) (lf 59930430972003) (lf 59930430972003)) (lf 3359063)) (node (node (lf 125905692565667) (lf 981896874993221690) (lf 125905692565667) (lf 125905692565667)) (node (lf 129207314784459) (lf 1130525566756962392) (lf 129207314784459) (lf 129207314784459)) (node (lf 1941677) (lf 8191264187117543702566) (lf 1941677) (lf 1941677)) (lf 94561892663303))) (node (node (node (lf 1155085) (lf 1026937269984591896) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 119861129461846) (lf 12819243183) (lf 12819243183)) (node (lf 14698569875) (lf 792710503452540940) (lf 14698569875) (lf 14698569875)) (lf 2056413)) (node (node (lf 46730922074131) (lf 8486457122796149047324) (lf 46730922074131) (lf 46730922074131)) (node (lf 11584834533905444192282) (lf 1130534357749841932) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 120410684874907) (lf 87967909806100) (lf 120410684874907) (lf 120410684874907)) (lf 3457321)) (node (node (lf 120957017759884) (lf 125355869110316) (lf 120957017759884) (lf 120957017759884)) (node (lf 14430101705) (lf 1130514568285077542) (lf 14430101705) (lf 14430101705)) (node (lf 61029942616103) (lf 7453232291282698944544) (lf 61029942616103) (lf 61029942616103)) (lf 3391845)) (node (node (lf 126456052433063) (lf 1117012562409111610) (lf 126456052433063) (lf 126456052433063)) (node (lf 114912724082885) (lf 101164196724744) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960209) (lf 909828291610361904) (lf 16040960209) (lf 16040960209)) (lf 119856096297018))))) (node (node (node (node (node (lf 548869) (lf 954873077803057159) (lf 548869) (lf 548869)) (node (lf 3288653833) (lf 1035953265466703930) (lf 3288653833) (lf 3288653833)) (node (lf 112713566560397) (lf 6124994647185017716744) (lf 112713566560397) (lf 112713566560397)) (node (lf 15973843120) (lf 7969876242132420296752) (lf 15973843120) (lf 15973843120))) (node (node (lf 81000834017446539126980612) (lf 1035945568885194776) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 128657222615126) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400518164) (lf 936825693675880460) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 7986733119)) (node (node (lf 10182981044251920580612) (lf 9150548916650155622428) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638576148527) (lf 137999849668628) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956382669815962) (lf 909818389160312852) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3309867)) (node (node (lf 6375612447) (lf 8634103141776224976940) (lf 6375612447) (lf 6375612447)) (node (lf 15503909071) (lf 1130534359494672422) (lf 15503909071) (lf 15503909071)) (node (lf 16577847527) (lf 909828290536620064) (lf 16577847527) (lf 16577847527)) (lf 3457387))) (node (node (node (lf 1335443) (lf 16644137080) (lf 1335443) (lf 1335443)) (node (lf 90068884532266470469812234) (lf 128656283091016) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6376005711) (lf 6493992579054663139336) (lf 6376005711) (lf 6376005711)) (node (lf 2056403) (lf 114361558171728) (lf 2056403) (lf 2056403))) (node (node (lf 1187979) (lf 7379472334386467536924) (lf 1187979) (lf 1187979)) (node (lf 1499315) (lf 136354877866086) (lf 1499315) (lf 1499315)) (node (lf 14564384919) (lf 6125039685380314759180) (lf 14564384919) (lf 14564384919)) (lf 3383707)) (node (node (lf 117659959279767) (lf 7822239236948668891180) (lf 117659959279767) (lf 117659959279767)) (node (lf 6644342851) (lf 1130514567211335702) (lf 6644342851) (lf 6644342851)) (node (lf 52232909938767) (lf 6493974572352735019030) (lf 52232909938767) (lf 52232909938767)) (lf 3522875)) (node (node (lf 14966841503) (lf 8043699250522946633782) (lf 14966841503) (lf 14966841503)) (node (lf 57730333745161) (lf 1130525564072607792) (lf 57730333745161) (lf 57730333745161)) (node (lf 59930564976683) (lf 7969786163542802956324) (lf 59930564976683) (lf 59930564976683)) (lf 3506553))) (node (node (node (lf 13221568645) (lf 900814488306286616) (lf 13221568645) (lf 13221568645)) (node (lf 90673421238059478307651620) (lf 8486484170782192386124) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523156041) (lf 882806691161735176) (lf 44535523156041) (lf 44535523156041)) (lf 974903)) (node (node (lf 2214731785) (lf 8412535038512355262492) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503480342) (lf 1130493675550572552) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526426865689) (lf 7453340366678639755276) (lf 66526426865689) (lf 66526426865689)) (lf 3293455)) (node (node (lf 50031738707987) (lf 1116987273641410604) (lf 50031738707987) (lf 50031738707987)) (node (lf 55531042021381) (lf 137999044902938) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504023779) (lf 972859989864153110) (lf 15504023779) (lf 15504023779)) (lf 3391821)) (node (node (lf 11476967587) (lf 136351656640566) (lf 11476967587) (lf 11476967587)) (node (lf 58829040083011) (lf 1130514570298343492) (lf 58829040083011) (lf 58829040083011)) (node (lf 7315742797) (lf 855785095410728998) (lf 7315742797) (lf 7315742797)) (lf 85771235328024))) (node (node (node (lf 13422952585) (lf 125351036928024) (lf 13422952585) (lf 13422952585)) (node (lf 3288719399) (lf 119860995244116) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 7969930263337716285448) (lf 6107603027) (lf 6107603027)) (lf 16712122552)) (node (node (lf 1204243) (lf 109961632350236) (lf 1204243) (lf 1204243)) (node (lf 1515703) (lf 1130491476795719692) (lf 1515703) (lf 1515703)) (node (lf 51133398212635) (lf 765696601867108372) (lf 51133398212635) (lf 51133398212635)) (lf 3277083)) (node (node (lf 18143888236557) (lf 116559775957036) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377247941) (lf 1130500274499485732) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076771388835266596) (lf 7453277323980437848090) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391835)) (node (node (lf 15369281669) (lf 981901273039798330) (lf 15369281669) (lf 15369281669)) (node (lf 8634058124478159274122) (lf 630578715964833800) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960551) (lf 7969786166841337839658) (lf 7449960551) (lf 7449960551)) (lf 100059450884103)))) (node (node (node (node (lf 286731) (lf 13691347020) (lf 286731) (lf 286731)) (node (lf 7046832165) (lf 112163608428616) (lf 7046832165) (lf 7046832165)) (node (lf 114912724033677) (lf 7969669054559328321544) (lf 114912724033677) (lf 114912724033677)) (node (lf 958547) (lf 7969930285327948841008) (lf 958547) (lf 958547))) (node (node (lf 112711552966797) (lf 1053962166686400536) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719405) (lf 9150639020528540401750) (lf 3288719405) (lf 3288719405)) (node (lf 120960776315090) (lf 1071933684510261260) (lf 120960776315090) (lf 120960776315090)) (lf 210014640521278)) (node (node (lf 47832447049751) (lf 8634058096983858167836) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015575691422) (lf 138001460477972) (lf 105015575691422) (lf 105015575691422)) (node (lf 6241869853) (lf 909823886718533652) (lf 6241869853) (lf 6241869853)) (lf 3522861)) (node (node (lf 4228112407) (lf 981884780365168694) (lf 4228112407) (lf 4228112407)) (node (lf 126458200178888) (lf 1130514568553513002) (lf 126458200178888) (lf 126458200178888)) (node (lf 1108016365720846502) (lf 972865487422292000) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342703))) (node (node (node (lf 1089541) (lf 774704900767711256) (lf 1089541) (lf 1089541)) (node (lf 783720904639398026) (lf 9150620998433449492552) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449862223) (lf 6494001586253917896712) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 972881980096708670) (lf 1728691) (lf 1728691))) (node (node (lf 1302667) (lf 8043555121041219354652) (lf 1302667) (lf 1302667)) (node (lf 12282388627) (lf 137997837049864) (lf 12282388627) (lf 12282388627)) (node (lf 14967038103) (lf 7969714092754625363980) (lf 14967038103) (lf 14967038103)) (lf 3260681)) (node (node (lf 48929945346069) (lf 8486322023603420708908) (lf 48929945346069) (lf 48929945346069)) (node (lf 13624713411) (lf 1130534358420930582) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099679) (lf 720658410730946582) (lf 122610245099679) (lf 122610245099679)) (lf 3309887)) (node (node (lf 10625473221738958618640) (lf 116560447045686) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14564335817) (lf 138002266783818) (lf 14564335817) (lf 14564335817)) (node (lf 58830516477995) (lf 7453340379872779288612) (lf 58830516477995) (lf 58830516477995)) (lf 3375485))) (node (node (node (lf 882795696314450053) (lf 11543085080) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 97318390292621) (lf 126457528238156) (lf 97318390292621) (lf 97318390292621)) (node (lf 1513254010252492816) (lf 101164197412872) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 16712130775)) (node (node (lf 5436088337) (lf 918820090991296540) (lf 5436088337) (lf 5436088337)) (node (lf 101717107859607) (lf 138001058430984) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441764553) (lf 7674755338759085572108) (lf 119311441764553) (lf 119311441764553)) (lf 3227925)) (node (node (lf 85232590957989897410068490) (lf 109962706092076) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926681115943860034904068) (lf 1130496975696117792) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15772475619) (lf 6272613645666841002010) (lf 15772475619) (lf 15772475619)) (lf 3244369)) (node (node (lf 12013854883) (lf 918844280247222330) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 1130522267282505802) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315497005) (lf 972878685722574886) (lf 7315497005) (lf 7315497005)) (lf 819740903416971292))) (node (node (node (lf 221195) (lf 954873077803057176) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 126458065109076) (lf 4228243499) (lf 4228243499)) (node (lf 14698586323) (lf 8781623031379431981064) (lf 14698586323) (lf 14698586323)) (lf 2056411)) (node (node (lf 3422773267) (lf 112160655638556) (lf 3422773267) (lf 3422773267)) (node (lf 33539064422427) (lf 1130500272888872972) (lf 33539064422427) (lf 33539064422427)) (node (lf 12765570287955625000986) (lf 738678302235164692) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3211553)) (node (node (lf 88521223397517) (lf 9150539918246993887276) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412670172896167502018) (lf 1130525563267301412) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307497435301) (lf 7453340374375221149722) (lf 130307497435301) (lf 130307497435301)) (lf 3162463)) (node (node (lf 3691372583) (lf 1117009263874179130) (lf 3691372583) (lf 3691372583)) (node (lf 59928820162635) (lf 7969624018563054534664) (lf 59928820162635) (lf 59928820162635)) (node (lf 13503516619794991923246) (lf 7453367404769078444074) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 981884783653765174)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14362435670) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333122666856742920) (lf 116561655005256) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 8707854109071898132676) (lf 7969687068957837836296) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811091) (lf 909831590682116158) (lf 811091) (lf 811091))) (node (node (lf 7527046286980976582794) (lf 15704342552) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702701) (lf 136354072559706) (lf 11879702701) (lf 11879702701)) (node (lf 1761367) (lf 6051225687487578062860) (lf 1761367) (lf 1761367)) (lf 3219847)) (node (node (lf 84023517546408279848181766) (lf 128653330300956) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12416589985) (lf 1130488178931875862) (lf 12416589985) (lf 12416589985)) (node (lf 14832853205) (lf 909831583300042772) (lf 14832853205) (lf 14832853205)) (lf 3408183)) (node (node (lf 10805829783) (lf 1053942375476838454) (lf 10805829783) (lf 10805829783)) (node (lf 57729796874309) (lf 138000118644778) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274569) (lf 7969741127546529169444) (lf 7047274569) (lf 7047274569)) (lf 3424627))) (node (node (node (lf 4630585349) (lf 918820090991050776) (lf 4630585349) (lf 4630585349)) (node (lf 1053937981793255562) (lf 8486457149184428113996) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16040730831) (lf 747672311913824264) (lf 16040730831) (lf 16040730831)) (node (lf 958549) (lf 972888577166475338) (lf 958549) (lf 958549))) (node (node (lf 1695903) (lf 8633850931400998748188) (lf 1695903) (lf 1695903)) (node (lf 1458340) (lf 138000521404464) (lf 1458340) (lf 1458340)) (node (lf 48934106603593) (lf 7453232280287582666764) (lf 48934106603593) (lf 48934106603593)) (lf 3244301)) (node (node (lf 18143619751945) (lf 918828887084318764) (lf 18143619751945) (lf 18143619751945)) (node (lf 1728707) (lf 765696606900404250) (lf 1728707) (lf 1728707)) (node (lf 122610177917086) (lf 7969741119849947774998) (lf 122610177917086) (lf 122610177917086)) (lf 3195205)) (node (node (lf 10805813393) (lf 8634040096878999814198) (lf 10805813393) (lf 10805813393)) (node (lf 114912455598217) (lf 138004682702958) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407411962027) (lf 972867686445547556) (lf 131407411962027) (lf 131407411962027)) (lf 3473789))) (node (node (node (lf 1122313) (lf 981884780365135896) (lf 1122313) (lf 1122313)) (node (lf 130304007577741) (lf 8634103159368411021388) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448521) (lf 7674728314962298044424) (lf 14027448521) (lf 14027448521)) (lf 16577650871)) (node (node (lf 11879456909) (lf 10469457948) (lf 11879456909) (lf 11879456909)) (node (lf 105015642742935) (lf 1130517864806744072) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117012018962530504) (lf 972854492306014220) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3211543)) (node (node (lf 120407194820755) (lf 7896125292435443646508) (lf 120407194820755) (lf 120407194820755)) (node (lf 125907840311491) (lf 1130511269347491872) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772442787) (lf 6125057707475405668378) (lf 15772442787) (lf 15772442787)) (lf 3391829)) (node (node (lf 1351717) (lf 13422362682) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 1130525566220091472) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726061) (lf 7453340380972290916390) (lf 15906726061) (lf 15906726061)) (lf 1053928084040663068))) (node (node (node (lf 1269899) (lf 1026932871938015256) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 8634103163766457532500) (lf 7449600047) (lf 7449600047)) (node (lf 14430134467) (lf 738667307118788620) (lf 14430134467) (lf 14430134467)) (lf 761917)) (node (node (lf 14161207443) (lf 9150503880653881835548) (lf 14161207443) (lf 14161207443)) (node (lf 11584834534455804051498) (lf 1130517865075179532) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 121510733373595) (lf 101165807435796) (lf 121510733373595) (lf 121510733373595)) (lf 3227943)) (node (node (lf 120957017759898) (lf 119858310889516) (lf 120957017759898) (lf 120957017759898)) (node (lf 8412670172895966150788) (lf 1130500274633703462) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1062975421309026468) (lf 7453223284083444187168) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3342687)) (node (node (lf 100067236438178) (lf 1026940568519524410) (lf 100067236438178) (lf 100067236438178)) (node (lf 51132458639373) (lf 720650709317615624) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911055) (lf 909820590197129258) (lf 16040911055) (lf 16040911055)) (lf 1026920779927552054)))) (node (node (node (node (lf 1597573) (lf 15301959780) (lf 1597573) (lf 1597573)) (node (lf 58827831894059) (lf 119860189937736) (lf 58827831894059) (lf 58827831894059)) (node (lf 8707854107422429315212) (lf 7453205256490795139080) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023651) (lf 936856486981271620) (lf 2023651) (lf 2023651))) (node (node (lf 647185) (lf 1117018059967332376) (lf 647185) (lf 647185)) (node (lf 11879686289) (lf 126459138850916) (lf 11879686289) (lf 11879686289)) (node (lf 14564384979) (lf 7010456379322219577356) (lf 14564384979) (lf 14564384979)) (lf 3293443)) (node (node (lf 118209782210711) (lf 9150611967044938924060) (lf 118209782210711) (lf 118209782210711)) (node (lf 12752126112) (lf 1130496975025029142) (lf 12752126112) (lf 12752126112)) (node (lf 14832803997) (lf 6051225692985136201750) (lf 14832803997) (lf 14832803997)) (lf 3391803)) (node (node (lf 12819095707) (lf 7896107283534492270646) (lf 12819095707) (lf 12819095707)) (node (lf 57729259970569) (lf 1130511270421233712) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032777) (lf 7969759141945038684196) (lf 8121032777) (lf 8121032777)) (lf 3408249))) (node (node (node (lf 4630683653) (lf 1053928081825431576) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 8412679180088710447180) (lf 24741897609229) (lf 24741897609229)) (node (lf 1827023) (lf 828759097586614280) (lf 1827023) (lf 1827023)) (lf 8121147479)) (node (node (lf 1140957193) (lf 7527091322972686172188) (lf 1140957193) (lf 1140957193)) (node (lf 11437260579116744491030) (lf 137997836255240) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 48934106505241) (lf 7453277316283856453644) (lf 48934106505241) (lf 48934106505241)) (lf 3162383)) (node (node (lf 1269787) (lf 11543199788) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1130507970409906202) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 7453277321781414592534) (lf 6913040483) (lf 6913040483)) (lf 3162443)) (node (node (lf 2886000675) (lf 9150566945342316298294) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 1130522266477199422) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 828759099599880230) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3383707))) (node (node (node (lf 9664798852) (lf 109955995090968) (lf 9664798852) (lf 9664798852)) (node (lf 1062944631225090188) (lf 117661971955796) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027399313) (lf 7969903241739952013320) (lf 14027399313) (lf 14027399313)) (lf 1693419988264583272)) (node (node (lf 14026940553) (lf 1116978477548388380) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651925142) (lf 1130534357481406472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354006221000) (lf 972859988789870612) (lf 136354006221000) (lf 136354006221000)) (lf 3326231)) (node (node (lf 981870491076804746) (lf 8486421102795223040044) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 112713432342661) (lf 137999447556128) (lf 112713432342661) (lf 112713432342661)) (node (lf 59930162520133) (lf 828753601236353050) (lf 59930162520133) (lf 59930162520133)) (lf 3424599)) (node (node (lf 15369281699) (lf 13690830906) (lf 15369281699) (lf 15369281699)) (node (lf 8043708269824413548682) (lf 1130534362850115672) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676941) (lf 909818391173873702) (lf 15906676941) (lf 15906676941)) (lf 94567328596012))) (node (node (node (lf 24740152582149) (lf 1035944469373550616) (lf 24740152582149) (lf 24740152582149)) (node (lf 16040468655) (lf 8634058128869695373398) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 101164465160204) (lf 1744981) (lf 1744981)) (lf 1941725)) (node (node (lf 46731190542357) (lf 8634031075386093895708) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124077) (lf 137998775795732) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029675210) (lf 909817289648668692) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162411)) (node (node (lf 1302559) (lf 126455380754476) (lf 1302559) (lf 1302559)) (node (lf 15503843529) (lf 1130517866820010022) (lf 15503843529) (lf 15503843529)) (node (lf 13208400242012188368994) (lf 747685506053357600) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3424613)) (node (node (lf 1035927981531652258) (lf 15301640250) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 121510062301387) (lf 909801896485748744) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040960177) (lf 972878686393663536) (lf 16040960177) (lf 16040960177)) (lf 1138746))))))
set_option maxRecDepth 524288 in
private def p31517 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29fa574c23b15d13d56314861d03320c4c170830e9ea71eb435a4e5b8c3619e472d87929ea31ef43474f4f8c663b0c3dec6791cb61ef27a6cf3517ad3d2e06c8f49809202427a3c7ad0e013d161d880609e6b10fc79a4f438302059c05280851e831afc3d586b29e7f01d402180909e7b018479dc67d1e73010c0bd4ef188623bc279bc6c301493bc603a866f0cda3bc279ac66f1d353cce76282831e63009c11b4f15850608da775cf1b16a13b7e337866d085a3a745d0469780ee3b7a005c29b00161a5c788471b80f610c405d46978e863b94143867d0cde19b416583131da20c3c0fb80af016e05fc0d3819f003a00ac0dd81c502f20f9c38d869716a22cec5778b6717122e9c5d0816709d208fc457469780a63c547758697047608f45744eeb80a63bac5b64f158cfa05e43378aed16ca2ce45a78b8f172a090c0b384e9115d1c6e0d180af1dca3c5458f400b850e002c0e2871b1e213cae79580a49e5f1e6c36c4f2d8db21e6c3614f2b8d8a3a540884f29959e084c5da4713814a1b1c14986a18d421c4a793ce6b0c113c967928b4503222c5a792c189031a2caa791c5ad164d3c7e037807116713c4631482b49de71eac36a400b80160a1c3148ef303ed3b760298f089db7029476e86a897370a1c38dc2cb03ed002e33d828700ea1c6c12d829b0cde19b400e802700563bfc5cd80a9016e05fc0d38199012a02441f383e902c6002c0d18eda8017009c77f81bb003a19ec143871b04b601c41388f1f00a6002c7758b3b174e2e84076842f09d216b41e98f1102953c863c586e69dd7083411d869700be2b5234bc27100e219bc336842d0b5a25ec11187010d2e1b0405280cd166213a45ae400b96ce2ccc5a58b6f16da03b4066800a97370a1c18782cb1dd6017c5b48b9b041a2b3a78fc67b050e1c6c12d8f15061e0b2c16b8b229e2b009c77f802b0cde19b405b81a703460f9c5908b1b162e2c9c595823b0b5a13a44bd4edb9db62c7a779c2cb05653bae06a83209db72d3c5c48b39172a2e3c066826b00de03b4005c42f09d2002a38dc66d1dd50a6e33d866d1db63c5403a871b05360a1c779825b1dd7073411b4ee387520dca020c1bd00e2103c2018bcb17aa0104192801685371c6c5b98f1505362e1c1018eea8e373c5476d82531756012414d871b1dc62e1a38dc287038a1c6c0fb4f1d8312044278dc16f1e193c660888f059e0a1b5278bc7ad0dc53c5676d8ef30e8719ec336825d04c201e41418f0285373b6c33d866d014e02ac14d874304ba3c4e1308f03838e08da3a1cedb05362eac76880d501a60c847818ade8d3b1eb4360400b82961b8c37386970d3a1b043a180a500160f3a76dcedb176d3c46373878b0e853c3e05d84231e113c363378f0b80ee0572784c0a51e0f1afc782c6930dda06ba781c2cb1e03081c5c34eff833e3b1277ec6db0f161be277dc6d50f561aa276dc2e71db53b8e02f820715bd3b6e76d8ee5173219f4768831306222d845d58ee3019a08ec11e8b7315fa01d40248091162a017c0b1817715be067c76281370066039c0d681031df31bbc77bc7ad0d993b6e76d8bb705ce0c3c055828704fa2e1c5d5820704022b7c5b98ef5808a017a76dc66f0cda069c0cf819917c63b6c76a4ef386222eda772c66d00f23b92778c40307c53a3603d8e8c9ddf1a8437d4eed89d23b52775cadf1dd3010c02f4ee7859a048276fc66f1dbd3b96141823287730ee40324ee382fe19bc0c0818316922cbc770c0771dbf03cc0b04edd8f561afa76dcb4916c23b6433e866f09d205dc4574ed982ca2c5276bc66f0cda10ac76ace9d17a93b4e7658b729da302a4767c0ab061d3b361438ecb838a07da764c1c503f13b1e0238e669d8b19bc726c07702c11e9e31d8e4c8e370b2c5db46a586b6147424646a38d4a1c6a0e8c1cf03a218c2330c4850eb6198435187a68d4f1e7435387bd1d8718ec3474ec1854e0ad275fc65105d219a275ec1cb00593aee323868e9d7311b428f848e8e2b1efc38a4eb78c66198275ac5190d013ace08582c29d6314843cbc5db0d011db63cb861a8eb31e8c3ac47258eda1de439247658f7e1d923aec7bf0eb93abe150829901753ab6085849a9d57189472e4ea9850608ba753c28104613a962b8867f09193a8e00d802906e13a8625784a901f53a7e06e805e9ceb0cd473a4e9d80f610e419a83e69d3712bc2994e99815a02dc0dc4e978716194c1c44e958f161b6a749c0b300591dfe33c877f0f461ed20e5c1c9039618c2748c65308720e2a747c43907113a3621d83e69d17193c2984e8981c60eec0304e87888602ea742c61f0c5612ca741c19b0a653a06212844c9cff036c73ec197037139ee06d805e8edf1eac3b74e7981ba018a73bc7ab0e9539d603d843907bd39ce56a84e915b539c60cd81b89cdf12cc3298e6c9ccb01ec1978e649cdb10cc1d48535865a0e2a298c535016e14c2735c19b086a14da734c43307620e2a733c0df076e0182732c3fd08620f7a731c43307620e22730c1e703be00b272fc6271cbb14843404e5b8f7e1eba72cc2850465395e319865f0aca39563cf877d8f661df2729c2471ca319e438687910f6d393e31782b49c9b197c725c68d1c931e74723c7bf0f793916319863f09821982721c6330c821982720c47108e600b271fc1cd050207fa32ec6330cb9) (ReplayFast.packedGroup 6 0x3f9c5cb50198f161cb25a5cb4f1fce2d2a80bc0c716bd0f1e0cf83c7057a402e1058bc2878f067c34b83c71fab081c80643c78d2e06547ea869720162b8c01881a1165640440cf8b2504e6065458c80c702fe014405a9013014a1b043d686950d7e1eac37686b3027e3f0c057866f03da0f1c80ac15f02c606b21e3c697032a2c6405b80af0cde19b401480e707ce005c57f8b27078e05b4042500b8d2e06845959011033e2c9413981951632031c0bf8051016a404c05286bf0f561bb457f813704062c6c8058fc8a02701c40368b1f1ffa2b8a808c66f0cda10ac74e8b26a01f10ac7ae8bbaa01b2e7415e8b20a017058c0ca869702fe06b458c45e984da06fc038866d0d8a1be405281f30af617a42fd8ed717c5402613e8f9ea00f03b40c4807105e60af40a48fdf1e5e1b92802c6c70442400e3ba87069e0719b45b38b8900f23c0a800c27f0bf53f9e0e38fe69fff0f9c5d0472f831601bc39747398f361ce27fec0750cda093c119472f8616052439787750dd13fee7a080a49ff31eb47fbc6c101493fd62138ff3814a39de2278e770d7d3fc613f86049f37031c05f8b4d1f362baa7f7c0eb01d22cd434b8b1c9fdb2e241798b9c9fd701e47e04fe982c6059c7e48af09fcf19b403c824d04693f4e0968fd2973707145cd4fe380a202fc7f14b0d825a2c327f2c0c7017e2d445a58fc915cd3f8e041805d1fc3243c35b4fdf81da04427eec2f304413f6e07081951d8a009c34b80770c52187418a8fdb05c908567da82150dfa1e927edc27b01763f640fc4fb58c663ed27ecc5f70cf610cc3024fd78cf619b4130825f04f208da7e0c66d1f811c7e3d9871e9e33014406381831e313e363c5870482bb01dc337815d0cfa05f403e86971f1a3f5657f8fd3826e2c627dbc61d0cda189c7db4fd18eaa1cc435e4fcf84463f360418fcb8e0e1dd435d4fc980ea035c1298f489f8f0c5459d4fc583ae0ada7e1cfbf0e313f060e68281046d3efe31482e705691a7e38380170eea1a7a7dec689165d3eee13d81f69f73197c33c879f0f661ec237ec7910df93ece02282b69f5f006c0218b0182fa057a38ccb010e3219b418489c48cc318cc23384c70a1619827c2c27b1d952c063368a028e333c4433687190c520adc5808fad161e3ebc4344b018c520adc336871910d23e1458047198e323eca7dac63b0cbd1c667888fb50cda1c647d68b0f1f5e225a7dbc4990a4a12cc54347199f6a191c18983111f0a1c62035c06b16ed1c66152867d0cda2c040bb8b3b107e0c0458282f900923dbc3908ac30f46081c38c82c09f6b18a415b47678f661d9a7d7cfb5025a01145684f858622067c7d7830e96032cfc5808313166204ac09b8b17158601147c24fb5825604b45aa8e7b15a13ece33689c48f431e8c3d04fb18d8e02927d7c28b1ead3eb659f869716493eae5918fa98d2e2cf23abc7b30ead3e9e11b8b8c9f4b1a245a24fa386222cf27d0cbbb085a2f127cec0770cda3e727cfc19f061d3e7611a8233004e02d47624f9b832a3c6a7ccc5911cad1a5e0ce86969f2b0a9418482f89f1b04c40968b031e362b82792c1e9056d1b3636687ad0d552ed659c85ad168121361468f25001621345bc820917693c96426828d1e4a2de4100820716d22b3c0228f8c9ce739cc5614f2585163e54187884d1dca19b416b858b0bf607e421184370886009c77f8f1f1e4a0c3c16b8b2300a62e2c5d8826501a21c4a7cbc67b1cd618327cac84d051a06641904f93886e02ea7c8c26504ce2dd27c4c4430a6d2136146884d00d63e247c84f6988563da27c8c28b1f1e0c4c7c882cb0b1607f27c8c67d02ee2c745a68b35160e04ac0b2882e9f1f068c166830e9f130a34035828b033e3e0a7b1c20d16c53cfe0698f3e960b2c147b18ae102ca2b927b1c16d02ce2c02582cb03166205ac573484d9f120c4c1468f8d003601147b18eff1dce21341008b0502562c6a426c20110993e3633d805f01be1832426c8450cde21340228f3b1666050c4174f899f123e34773c1a31dcd3e367c48eff0626081c5628ac115863e340958abe9f1b19f4337884d108a050c0bb882e9f1318a43138f8903463e2e0cf80fa9f133d9c1458f829f0f2d640c18b269f0b0b34768805e9f070b9c1874f599eb22c5c0c08b189f0305fc5a7818103062ce434b8b1e8bdb015436286f9014a17b40f94f67851a3d5a34ec0a50d3a1c0237fc7ab0dfd2ba67b38ae915d93dfe337866d1d3a2e3a7bec03101093dee3cd86f69ef32c7c5848acb1eef04b40884f758192030c55e4f738402081c5634f67848608f45b24f63808a08045a54f338de2243e3cd86ac8d2719bc3368e9d15a901ae14d800b00d6068c1668313061e02c405c828316ea048434b8b35169a19f4337866d00520f9c583817716fa05942d6890f09d214dc5c1406b801601ac7b1867b0cde2c74349818303223d9c5a6406b8cda01ac0378071166a2dd40cf8f329ec702f47b1469380162c74029829b1ed609ac05286bf0d261bb47b9831316993dce0d9812b160d3dc61d980649edf034c02f4f6d826206b27b5c66f0cda10b47b4ce9d16f93d9e7938b829ecb014c0528f2d02313d8e06480c315923ba45754f6181a2029238ec7bf0e393d7e05b830e9ebb19bc3368e9c9eb703340648ac49eb3060c0c48b309eaf19ec3034a7f8932)) (q (ReplayFast.packedGroup 6 0x2e3281dc19b034e2d525afcfff0bd2042405a820b17863d545af47958f661e5430d503984162f827ffc5e9169a066c5c18f69016a04247aa8b7b078e2cd4037817f015e01443368fff16ea08cc11c829d16ee032413487129fff02d408485e9169a3d545bd826f03362e0c7b481b51ffe2ddc819c31716f13ffe1e38b3500de05fc05480af00a203243898239047a08ec5758f4916c52c1e3448b7a8bd32c1c2f48fff06222de236ac6d50f561bb40d94fff960e17a47f4cb7716cb084c5c245e9834e031c1e3817f016e02bc028866f0cda17a45b28fe90de21bcc3cd878b0d321b14819820703de07b459d8ba700de03b4052801708560c8c7ff5033818e05fc0288001040e07bc5d380a5085640be7ae8ba09fd304c4063817f03653f561038fa384162ea25b2c1a706222ecc5b2820316d13c1e356879b0de206ca5b2c3c7167a01bc09880c702fe01447f38fe917163c1c13680a508563d745d745e9878e081c2f48af19f462cea2f4c17f040e04c4063805100de03b47ef8f190db6058c0b3878b0d8a1be410185e906222bc47e48b68960f04c406383c702fe01447ea8b07040e2d9459f8b9d01da3f7c78c86d502c6059c3d58f7d15e61aa402e8fc9006a2daa5b2c17f1faa2c1c09881ab016a02bc028866d04e6080c105902f046640cc0768fdf1e321b640b181670f361cac18f830b05e62bb47e48b64a0670f1c5a3502f835640a614e831e960f3f541e38131166a03b45838f18a02b0bcc1854fd5835604241e381a91faa2cd45bd9015160f05945835015a02a2bac1e38b35026205fc05a80af00a219b480982f316ea08dc7fe81c71ec62dda80ac3c7166a01bc09880c702fe02d405780510cda059c0d690130de60bcc3c58b750d7208cc11c80310105404e076806f205205227eac1ab02120f1c0d48131018e05fc028866f057a2cfc0768fd502c640540d64fd5857a04247be9013006200d45798b6b1f923f52809c3c7167e03b40d58109035204c4063817f00a219bc02e86a90f561b548094fa7816a02bc33681bb037e3e9a7bec1ab02120f1c0d4866f072640bc5de8f7d17720e745df84a30a6140be1d1902f09462efa7bec3c7167e03b403781ab021206a409880c702fe02dc05480512066044c36a87ab0d6640d423083e9081e3df4579503582ca2c3a819c66f1fdd405680a86f0a05f0e4c05b839917720cb41c450298cde1b9480ac79b0db2404e0898fef892e14c27e9cb6304222e12784c0311e113ef62bd85fa9e13059c0414b0397323f9c5b945e982fe02dc05a866d1e0606fc13680a503e63b7c2bd85fb17550f1e05a80af0cde19b40d08195078e3ef478485e917062d348178b75046e009c0af816302623c647f78b068bd302dc05a866d1fd640cc58190290bd12c0e03880731efd17a67f58195033e05fc0288fd3171a2d3c06385e9160602922f4cfeb016e02d433682770bd22e62581cfbd032a3fac5a78131018e3c240bf80af00a219bc361879b0db20444073815f02c62c0a7e9cfbd032a1a5c7e990131e123ef40cf817f016a02bc028866f202a057c01380e702221b6c3c586c5014a09bc13881f90b162f12809c19500ae031c7ad80bf20262d4280ac19500ae40d480a819f206a40dc0b1817f00a22c0c052503784de09945ce503582c6067c0bf80b7016a0144336903520262c0c052826f04e217a45e24b039e123ef40ca817f00a21afc36187ab0f361bb436c811101d206bc5815013827e3f0c0ca80c701962d6c5738ef120262d6281ac1950cfa01f40be50339fd63c247de81950342067c0bf805117822d745ca80c7026201c41379033014a1b0c3cd86d9022203a45895033834219bc336901da03a40c674e8bd0a03b02dc05a866d085a17a45f14f099e12068415d83c7170640745b7821117c13e6e2d68bd09e133ef41e3819502fe02dc05a80af0cde19b47848f9b169a04c4816902f16ea3e7411b8239004e00ac0e3815f07ce2d8c0b18b7d00e640c43d686b501062bac7fe820d16ed40c637781aca05f0f1c8168f691f7a06545a68131033e2dec7cd813f1f8605fc028807104de029435f87ab0d523d745be85ad170e2e1402e8213074a2ddc3008b7ea05b00cc583502b80a200dc1cf805c9ed319bc3368f689e1302dc05a866d1e1240a621785e91dad409e13b8b98a02716b43008b609e13404c78450259d3a2eea784cfeb05763ef40ca819f02fe02dc05a80af00a219bc33681f7004e00ac0af83e702c62d645dd8b8f018e04c4038826f1e11404e7f582bb027e3f0c80985ad203a408e5b28211172d407605a8ecaa0270aec8094ed3857602d47695013816a07dc0fe81c50b162dcc1088be49f7b1a5c0d08b2b033e2c941e38b1d1f7a404605b80b5163719b42f4c58b0bf50f1e0ca81a1033e1a5c0bf80b7016a014433683c70bd22c645928b2b018e09cc808901d20260294361879b0dee080c58d8fe7163e06fc0f9857b0bf63ef280ec6970bd2081c59045e9832a015c80e85e9202b031c7ad8b508bd340741e3813f1f8606540d0817f016e02d4028820704062d4478185e90f1640527e9cfd302622c0a810c42f1dad407605a81950406082c80b83c7027e3f0c0d0817f016e014480e85e90f16065480a8b5ea03f3a745ac50158de61b6c0bf80af00a219bc098811101ce405280ecb712037) (ReplayFast.packedGroup 6 0x5fc02880a5206a0c440d1829b078e05a47f58f1f02fe014405286c10f5a1d04396866f0cda416c74e8b23002603b41ea8b269647416c5a9866d0cde3a741e381691fd63c7c0bf8051014a1b0c3cd86d90d821eb43a086bf0f561aa43968b2320ba04c424b906307aa2eba831c0b700a20c8c00383890726017282dc16920a73fac5c550358d821eb43a086e31e3e05fc337866d206a05340a5801320760bcc5e28e9d07aa2eea81ad03b1db2414c81a8b54a0a719bc33682f313f63a747cdc6891f353b6676c8b60a077417c5c646c98d920292396c3c702d23fac78f817f016e02d4028866f0cda1cb40cb8199033641a480b9067203a0bcc05286c10f5a1b8c38087410bd23a7457f8b13207603b40a4503b95763c8e3448bd09577143c17985ad09d213ac822822504520f4455d86850606416a589cb2b09d22c9a57fcbe309d23b52396c16902fe02dc05a866f0cda2c4c0d381a515fe405c791903b1d3a2c6c7d082f320a2404c3965051965e10b4593501380a2404a81dcfeb16363fba80bd01704de09c458d8bc4a02f3fac5c68b1b204d3c8e57f8b13034a0f1c0b48feb1e3e05fc05b80b500a219bc33680a50d821eb437187011d3a2c6c81190170292004407682291e462cba80bcb1315fe408c361879b0db2069c292817f0cde051c179901716a9408e35f87ab0dda05a47f59051169d2bfe57f85e920461cb63968b60a047059476c842d1eba2c427f7cf7f085a2e6257fcb13034e05a47f585e915fe3c0e813906295ff2c4c0d385e90286058c1e381691fd63c7c0bf80a9015e0144337866d014a1b0436187ad0f361b8c38087410db23b7474e8aff16c240ec5ac90450b5a0f4411283e9010208e404b8ae695ff05040d2817f0cde05947f78afe9dbb0f1c0b48feb1e3e05fc02880a50d7e1eac3768b6f171a2e648298fc920452c4e1e381691fd63c7c0bf805120ce407478181a90bd20a6c13880a50d7e1eac3768b131dba2cac7b68b5c9dbb2c4c0b48feb20ce0f1c78181a90bd20a6c138901d1e3e05fc337866d09d23a745ac8b2702623b72589cb130cde19b42748e9d16b205945884f0382d240747f59067078e3c7c0bf80510cde19b40d1906905e609bc052906d0d821eb437187010bd20524008822920d63c0c5f1501d816e02d4337866d1636408480e506d834617a48368b1396ba0594589506da0d241ae27486891dab19bc3368ed4a0d319bc3368bc11d3a13a45dd50679efe13a45ca506581da2c7a831cb8d04e22f1280bd0171fdf3fbc82e5061816e02a4057867d0cde19ec3368091012e007c02583e7082d417e8218b98a0bb01440988112a0b7070c0e090598b9e396a82bc1691fd60f1c82acfc3176a2d221eac5ad07a941460b48feb02fe4142829c1691fd62d3c1e38b3902fe2bb40b38689172a41460d28f6d163d409e1379026a09f0aec0fb50138262404a826c26f1fe5412e1888bb2a093243c3a750478606396a822c26f05e6004c00a814f079a08a2820c689174d1cb6216872ca06319bc33690308e5b19bc336872d085e4102821c689172941060cd9030a07f04c478c501f82623f7a80bcbc1034a2c92808c6bf01493b5e7788bba96df19ec2f48606965b40dc1348b8c8bd340440b4ced71fd217a40cb8ed7169a031c1e38b3500de2dbc0bf8051165a2e0c7b480a50d7e1eac3a581690c022e145bf8fff874a113a7e9ce9d084a2f4276bced7165a40e2784c0c901962d443008b5a9daf3b5c1e382070406082c5a38ba90cda19bc5b88e9d1fce2f4c5cb84e91ddb0bcc4fa4ed78bd2068c8054b6f8bd2068c5b7827320152dbe2f481a316f609bc1348b7516ee3f9c7e941698bd2068c0b48b4b969609d413b8b7a96972e1c1398bc482d32d2c2f4819703462cb405a80af0cda05a45c38b61178a2f8c5b78b99046e071c1018b7296df0f1c5a4806f02fe014476b80a50d821eb4371866f0cda0bcc76c8eed029905a65a585e903462cb41e3866f0cda05a45c18bc1168a2dbc5ca82f31e123ef621690309e132dbc5ca81bf078e2d14037817f00a219bc33680a50d821eb438082291e0716b48184b6f816a02bc3368237160f071c1018b6e82d317a40d18f0902d22c1c05a820704063c0a0b4cf09078e05a47d3cb35040e2cea784c3c70cde19b47848fc3166a3e9c74e8bb49f4f0f1c7f3820316653c262f4819703463c243448b549e1310bc5a5817f00a201bc05281690d7e1eac35985e903461a2403780b5015e19b45c682331ffa08e47848af296d31a245c64169885e2d2c0bf805100de029436087ad0e821c0437185e9032e068c337866d1d3a01bc217817f0cde19b42f6868916f63e9c55c8bbb09d216b44fd822307a60f5417782f50d0605a22f6c66f0cda17b45aa4b5f8b5a27ea5a5c5e9032e068c59683c7016a19bc33680c7019202fc0658b3116aa2d745b08b5115ce2d6c7fe8ef1169e17b65ac82f30b5a13a44fd45e98bd217b20b4c5cf00260ca41958e5b02d2052a596c5e9034a17b658e820b165917a6314861d021217a47ff8b5f060a0b942f6472d8cde19b4216901e8bdb0f1c1058b470416080c10382bd04e605fc05b80b500a219b40378b6916a2405c5a581bf05e60c2c395872d0f361e2c37b85ed03e63ef45b04b698406081c15e80b513220bcc781831717163f9c5b4503d8b5a))) (q (q (ReplayFast.packedGroup 6 0x2e945908135022d3b663378ed7887e14da581cb9900f23f045c3820316053b4e020814697c309a41398b76941b19ec14281690c19051e3378f88828b03b415e8f64828319bc3368e9d028a051c5f1804117a2050405e80c7019202fc0658b5d174e2be45eb831500ea2f041e28b950b5a0bcc506827b157710cc05d4a0d97c62e0c506857d17c12836312861d0cda163c50643c584f23ff20a0c145028e2f440a08bc1078a2e0c825800a878b051c82583c4828305140a38be3085a01bc028818b04ee029436087ad0dc61c043a081411fd62e542d682f315761a561148011029105060a2814717c610b4037818b00a209dc05286c10f5a1c045c18141172a16b417981bf045105060a38b83028a2f8c216806f0316014413b80a502820f161038ba6828301e436087ad0d2a1afc3d586b3028e01bc028866d04f23ff4119823715f208e40dd8031175e020c1e28141002d01ae0358b78978b01ec5e243c788620f1a5e4c32f01ae10825e2c43101ca02ea0a3c66d0cde3a740a34bb385362f125d7c031010d051e2748147175e2eec143827d14412ebe2748145176517b606380c90bda2d620a3c14509d22f540a38b8f04e240840c6806f00a22ebc05280c701922d645d083151da52ebe0a284e9031a010402886c30f361b645d98bbb061e0aec5d78b7d1792002a0a3c4e9028d3b4e3448bba97930b5c18a8b13203e2d620a3c66d028d2ebe1038baf06222e825d9c68917a92c1e21e83c6828b0514583827f05122eca583c441160d2ece5d38b6f840e2e0a583c145163640e45c14a7f819202fc5774145828a0a2413f84e90cde19b474e8a2197421cb61038b7c828b13a40208145086e18041e38ba104262f4a0a2c441028a010434f87ff1d5d1a7e33d860c8bdb0c545d043c78cde19b434f41698cf619b403c8233046e02ec0e385ec828f01e47e08237038e05a20a2c143028e29fc0a283c705162c1c5e043c7965601045838bc1061e0aec81f8b5d06262eca0a2c143028a01bc02883c7144211145b7826304fe0a2c142872d171a403c5ce80bf006208f47fd808296df288421b80410cde19b45b7869f80f61a7c1f14b6f944210dc1e384e914fe051c0a1804116262eec18782bb207e2d6458d8f5494430f1c510828b20d1288633d866d16de01ec337843d07c619f41f3832f144210825dfc23b10992dbe1e384e914fe051c0a1804116262eec145830f057640fc5ac8313175d29fe53f8b0717820a2c7c78bb2960f19b41798b9500f23f041428237160e2e0a5abc57b088217ea53fc0410cde19b427483c720d20a2c18782d71d3a2f4c1058b7c9443010405d89db81ae183234fc45d01750f1e274866d05e6419c03c8fc1050a08dc0e383c702d117b606c8260878f01e43368285046e00ac337843d07cd05a65be820316d901061e38041019202fc065816916762b945a18ef10c02415a0b4c169016e02d4337866d0bda06640cd8f5d0d3e2c6c4ed8a2117822f445f182f316bd288634f866f13ea276c05a80b702d22c6c34f8f5d0bda066c0cc81970cde1874336862705e62c945e28bbb0b5a28842598a7f177d28862f68199016a02dc0b4804101962c6c4ed82f3178a02fc7ae8bbb0b5a2bcc5de869f015219bc33683af144211842078bb9073e2f0a4edc0b5016e05a458d85ed033606647f5903a8d3f02dc7ae85ed033606640b480b520d22c6c57f8f230bda066c05a80b702d2010405f80cb16362bfc7f59067033241a417981970d3e19b427485ad13b62f7409a886893b70104065819b17ae02fc57c80b7015219b41d789db08c2103c5e4839f17c12c8e7918bd48e5b2f045de8af309d23b5a34fcb1315c63bc459445ed808203240638b510bda0c445a945ed8082031c05f8ae701962d6c7788b5902d23fac5a7872d16c216b4337866d16aa17b4179832513f62d5c1e2840f13c917b602080c7017e2b9c0658b5b1de22d640b48feb169e1cb45b085ad019202741e38f1f0cfa2d542f682f316ba069458c80ed0d3e05dc7f2469f80a200d40de869f04511cb602080c71e1101060b480b7016a19bc33680411d3a2c6c82b4041878e05a47f58f1f02fe02dc05a80510e5a01040cb81990336405c80e80a50d821eb437187010e822c6c591814b1da64192591c66d0cde3a7481d85e9171603b40a7830105e60bd455c8bc1177616b41ea83d3002a0ca419585150d06416411145e9965e2f1407682f3029d010639683c702d23fac78f817f016e02d4028866f0cda2c8c0d381a5202e17a40208e9d16de3b4c37187ad0d8202948288fa105e627ec80985eb16c13b4e0a5814d01da0bcc5924b6f816a02dc0b481a7202e0f1c7f58f1f02fe01447f79023014901062f48b23034a069c39683c702d23fac78f817f00a219bc336816316de3b6474e90511f4203b417989fb029e17ac3728b611daa1e6c0b38131084a0f0c34c86d915fa3f7c5ed89dd00823b4a76cc16316de17a405a80b702d22c8c0d39017034a1cb41e38feb1e3e05fc028866f0cda029435f86c10f561eb435486e30e021d0476c8e9d171603b40a782f316aa2eec7be813107aa001c02e4b8b964a2c9c82283d496df17a405a80b702d22c8c0d390171fd63fbc76e4b2382d23fac59185e9016a02dc80b829b04e22dbc1888b8a964717a40b48b6f203a1cb41e38feb1e3e) (ReplayFast.packedGroup 6 0xca418a830f05760b5c4068b1b05362ae413880a50d861e6c36c868301ca2f1405d8075103605e42d687d116b2059c57a4ab980822e445a78b1f01ca04c407680bb1e3201d40b38aec901b01bc02885e90fc209c405286c30f361b64219868380a22d6c80f8b2886530bbc0e1827b1fd6050402085af163620343418329157120365de8bb301ca2f1440680ba865319bc1944ab996d22e622d7c43f08821f842d78ab38d120fb23f0c44108662f6a2f4c43317210ca617987fd0d1202ec0728bda85df070c13d80410cde17a4177818b03123d6418a85a71d362c92177c2ef065201042f481410cde19b417a8eaf053a206c10e87e085df17a40e1804105de3e3c3418ed91781203673b8bba8d073fac0a080410cde14dc1f643ef892e014425784a3163e2e4c076813502250fb6337866d172a2f8c74e82f316be2f42177c06f00a217a40e1827b202e029436087ad0e823fac0a0866f0cda0fbc1f68ab9171a2ecc74e82ef17750fbe2f48ab303850fb6344906486570fc4406432983860c4482942f58cde27d2177c5ad17ba27ec1e9832906560bd4177868307da0fbc72d45e98882111480945a7831606345e041c3808218a430e81c304fa0c3c18882e10bd22ec47788f350b4d3bc613e829b204210b47a68bc51e6a2f425d8c4231de22bea2f4c5e90082050433788191d5d2c0e31987a68bd317a40e1831108662ec22f4c1c300820c545818ed90bd12c0e0e1844105360c445bc8b0316a70c4418a8b52960701bc0288275014a1afc3d5874b0dda06cc02d844e8bd306340c08b5c838719bc33685e903862ef458186011d3a3e82581c5e903862ef4037804100a219bc5818bc120a210d40c086010a762d2c24b80a50d863cd43cd8b250db2415a581c5e903862ef40728ab916f60504037804100a219bc336818d160618045a58bb3014a1b043d686e30e021d0474e8bbb1cee02ec13c8b8d037e16b41ea89fb04460f4c009832906560bd417786830b9e052c28a8e5a9cef19bc3368079207a206a581c5e9038616be2198bbc838717a4020866f0386108c29b866f0cda169c8108fbd17c5169e337866d1d3a18045eb842b1799070e73b85e9038641b42f485a703862d2c0a0866f0cda3a742d78b0305e63e6c4fd4b0380821a1e3448bd7172a03945ef45af831601bc02880a50d821eb43a087010dc605043378bdb16063b5407282f3037e41141e787fd029a08841f4808102c608e404b8afc838718040e18b7e8b4f17a4220843317ae1a245ed40f1837e41144fd814d029e0884077c3cf0b4e16bc343851501e203bc8234e7780823b625c2c7ad0e8117a62f480410cde2e1429b4bdf80f209e405d4bcb80f60f8a5c2c43f0bd32bec2f48b71a0162dea57dc66f0cda109c7e945e997962bec5a5906d0cda19bc74e806f0316014405286c10f5a1d040a08e7707462e145b8906f031601bc0a086c10f5a1b8c179814f01ce01042f48bdf209b129c0914b85872601bc0c58051014a1b0c3cd86f70d821eb437181410646004c00a838b20b6053a5b8c6c10f5a1d040a0806f20d62c0a57dc18b00de0104028866f0cda09fc74e907116e22e140c5814100de0104028866f04e6029436087ad0e823fcc1d28bd3172e0f3c1f882f315f61ff406b80ba9fe701447f94b71831601bc0288b71170b2e141d2904d16e941c6336807904660a7e14f80baa03703840dc4b71831601bc0288273014a1b0410582030f5a2f4c5b886e30e02411480d4bcb828201bc028866f0cda02cc05c842317962f0455c818d1d3a11045dd8b4b1766029435f86c10f561eb435986e30e021d045ee800700260054194832b029e052c1809071171a0bd42d6822307a61a0c2e783ed1cb541c633683c504662bcc11c83f1010d2f761ea83cf171a0fc41e28af29797108c0a0806f00a219bc336818b08822d2c05286c10f5a1d0474e8bcb17ba41ac837c3d51e4541ae3448bd1172a0f3c1e283f115f12f7602881410882108c037818b169602945e580410d821eb4371906d20d60e8c1c986c30f361bdc1918013002a053c1798bdd092e0e3482dc57b061207ca5eec423017202cc33681450d122cac5ca8bdd046e129c82d4bcb8d821eb438086e3031601bc76a8b03208a2f2a836cb830d122e1a5e5c6c10f5a1d04371818b084602b4059814100de3b5458183cf05e60fa41f583f1029a2f2c57e81630096024a835c6bf0f561d2c211844ea0cb05043378eed1605418e57983c51719416e0138122a0b30fc4521505781da417280ec0a51e5a044a0a0c1410cde010480e8536a0a319bc5de8e6b16a93d6609f81811eb22d54825c2d7061d40e63378e6b062a2ef281ac66f0cda408e03d83e6a03b05042218435202719ec302500f857a16b44cb500d84f602ea5a8c66f16a239ac5d14ae78cde3ff47358b4f078a2b9a7fecaf7078a2e427f7cb99078a2bf20e0c6e30e021d040e04fe5873211227c7c28916352f663378041084614da559c27b16352ac67a68b28828b062c0378144838718041058bd883830bcc137818b00de19b427584e7208a16b41e88229100608941f485cf002206f40e181c104721a140a481630606020472d8ab11566012404c4f7d886a110c5ed4f0980823bc6337853697030104028866f1e6a10fc58e853b01da125c2518113026a2e0276ec051201a)) (q (ReplayFast.packedGroup 6 0x19bc03b804102c2039c34b80151f860144039842d0b5a2dd45848b1f025a0af408886db0f161b1405280c7017e2d3c78d8aec8fa30054078866f00ee01040b080e70d2e01445cc8be315ce01c481086db0f161b143e880a4957300540208b491db23e923e8c0c7017e1f42343c67d0d0d1f8600a90548bd300547e1866f0cda2ae45728feb0fc217a42d68e9d08662f32583cb1f207e2d3a57bc0151f8601045a18b49178a2ed2572c01515722bdc07880b901660ca4020866f0cda2d2c583869702c2009c07382371d3a2b942198682960f10cc5a14af7817202cc00a8fc3008219bc33684351efa10ec5a18bcd02c216b4013823717212ae61948015087e03c457b8feb204e2ae434b8feb204e005407880cb08463f0c028905f00e2029435f87ab0d522c1c2d68b158d1240c2583c0cb00a22cbc58a8be5006604b41d2805c95ef005421f80f106522d2c06580b901660104337866d15721a5c0b0802701ce08dc74e8ae5884600547e1805115ca01c405286c30f361b6457385ad16fa2c9c4318b1095cf01445978b1510c62e1a572c423017202cc028805703862dd458f8073057a02947968f789573032c21180b9016600547e180510cde19b45a48e9d176a2d047f383c5046601cc5998ae50472029401a83f11e82021a55bc18f165e2c9c447c5ad163d218e15e8f768fa32d8478d8afc8653180413f8015008219f422087d10652180400a880d08820104757480d8cfa19bc33d807700ea01ec572841d06562d021f7c27316e90ca613f8015008219f41948b3f00ee3c3422083ee8653180413f8015008219f422083290fa32d0c343c0771e1a0fbe1f780ba865319b433786010d063a74194826f00e2005402080511db203c457d80a50d7e1eac3a5868717a60e947f946878c021a0c00a8fc307923a02341c0150082031c05f80cb16b62bdc78d8b428653180400a80410cfa0ca47f58b3900ee3c34220900d07df035c070817c83270054020866f0cda2cfc5c6807703250ca6194827f002a010422090711efe2e445ba8b9700e6109413983a51db203c47f94329817e032c7fe41c3802a0104337866d16822e3c0c9cf3102c103c60c7819316561a5c5a2406b971e3f9c5b640158082005405e80c9019601ac0788a7f174601d458d814185163e4a078c06b002a031c5a9406b802a032c06480c700d60fbc0a08015065201ac0788bb301960104341827b019202fc0e18bc5177616b4337866d00b2223a341cb7101e303c4194c0150192032c03580c706520fbe5a8880c8653005405f9063002a02fc06380cb15ce01ac7f780410d0e01040a08015019202fc065806b0866070e337866d17462ef45ed8ffd05e61a244fd8bd70b5a2f3421d832880d7070c21b8601002a032402080cb00d603c45ce41c3802a032c05f80c917462ef47fe80f185e600540a0866f00b2218a00ac1c3002a03c41f7829b001605a41038f6a87df03c400a81c30082015c337828b061e1a0c58387d105960c847358f2907dd1f462118f0907de081c7b48b8287df2e842158ba681e300540e181410cde19b407887d120420fbc55b82f313f617ac5068be2956f00543e8902117b22f023e8c01508463e3c34181c30cde283455b8b6f0fa12ade00a87d1040e3da2559c23d12791f460e187d117460054337902f08562e9c506ce6b063d03c600a81c301e240840b485af085a2f6481845af973201e47e08f0087df005481087d117b22f5a0b4cedf175503c600a81c3008203c47bf842b1da62e52078c423141901ae5d18b89050a05a200ac1c301e200541f7800b00d50fbe00a80f10082015c145830f07de0b2c79443ef81e22ae45b2401581e21f440e1814100de0104028866f0cda2d8c55b8feb165a029436087ad0dc61c043a08b5f07de16bc5de8bb31d3a2eec73b85ad07aa0f4c009801507d2052c1118163047208f457980d9012d16be5b1806f05e6053c07580ed1eba2c545c586891e6a0fb21f7cb5f0fa22d8c037805101e2070c55b8feb165a0294361879b0db20504020866f17322e342d783ef0a762aca1f7cb9902820fbc5594b5f956e070c34f84371f1d2ade0788bb10fa22d8c0378051156e2d2c05286c30f361b6455c8b8717022da255cc20701e12ade3e88b6301e2070c55c9037156e2d7c5d8c20716f52d7e0378051014a1b043d687010dc603c40a0866f05e61ff40a7814d0022058c1108239047a08ec1038b5e9573110407881c315722ea61038b7496c7062c0c090510b4d2d7e5758f4b16c52ade07887d1040e2dfa078c1c301e22adc58dc00b1f462dda55bc0f10fa2070c5d1843705162ea458d820b16ed03c60e180f10fa22e8c40684351e1103c60e187d1174610dc7c787d103862e8c21b8b9d03162adc0a0806f00820144337866d17c22ddc05286c10d861eb43cd86e30e021d0436c902f141a2d7c5c48fed01e22e9a5c9c2f3057a263a035c20700d52da63448b8296bf0104337853b095e125c2518edc95730104506480d973a41045d547d1888a1a0e0e1869e85df3e441368b7683870504020866f0cda070c7f5827b05de108c5d88b1b20421a0c5d9832901ca02ec2f5881a8d0740840a08bd907d90ca6337853717ad0bbe0e1827b00820bbc194818b1eb20c5481c85a686530bbc0e1827b1fd60504037813f0082014433e866f0cda) (ReplayFast.packedGroup 6 0x37405d8075083a0f8c5dd9069177a0cac57943e38cde19b417987e90ffa200c3fd8b1307920af45be43298c521874172800b0cde2b245608ad11ce62e4a177c60104fe18a430e82e5001619f4337867b0cda2b2c5c68b8f16ea2c7c06e82bd088202ec03a87f90fde070e20e83c90fd905760ae82ef20aa0f8c194815d05de415479a83e30082070c5dd85e9a0d22ecc2d685af8cde19b454a41c39e6a415478f85af162a0bcc79a81090cde19b421685ad100227ec27481c116ba1eb436080a50182033c57c8ab10762070a2d7cf3515fe086a1f7c16715f90ca6314861d06510f9e21983e7084601041f78bc117062f8c5ae8bd707da01540678ff903810fbe337866d09d2086c5d985ad15290f9e5918bba87c7002c337866d15a22b5456f82f30b5a27ec79a8e7286530c5c16e80ef81de04820a6cf3b1cf503be00d8e7a802b1d0438086e309d2002c5648ad1155e06fc1799045045200540a780ef02990bbe300827f001619f433d82ef1f862d045618b4301ba110405d8075101a10741e4880e85df05742208f3504fe002c1778e7320d2037417987ff01750bbe13f800b0cde0bd41798ad101ba206405d42d7979a033c5ac421f89d2086e3378eec8327002c56280cf15ad05760ae81928387010c73c41939e6a40ea034c04700d105760058acb01ba19b413f84410bf602ec00c802100c20e0409140f180863dba020c04104de09b45bd404187de2e3200ac221002206fc0a78b7d09d22e0a005c0f100160104143830f05963c42005c66d0cde3a7407880410cde19b4194807702c2009c78a832900821a5c0c980f1002a3f0c0ae829b1572002c78d8743109a070c2d6823d15e9070e0c983e282d31e2c368400b801600547e18f810b5a3e1a0aec0f100821a5c145830f1eaa0aec769866f00ee01040b080e71e1a058c34b800b02ba40fc0c88b5c82bb2c640c38b2a80173d7407880151f86010433782ef1fd60a1c18782bb05ae002c34185ed0b5e01dc786816107ce058c07383150c022c1c2d6829a801703c41778041050e0c3c16b82cb1fd605a40e180771e1a05740058321036e050434f415d8cde070c03b804102c2039c786816301e20c3c15d80151f860c540ae8b07043e086c14e88448387010400a8fc30fc22ce4132821f04362cec2208eaf053a1f7a0b4c0f105de0104143830f0596014433785e900ee3c340b080e702d20c840db80bb08461a1c052807100e6070a343c0f100820a1c18782cb05760144361879b0db21a1c58681108d0f03c40208287061e0b2c00a8faa82d319bc03b804102c2039c0138f0d02c603c4143830f05ae0aec7f58051062a1a1c0ae8b07015a108c0388f0f014a05a458c45e981e20bbc0208287061e0b2c00a8b3c85df03c4314861d05de16bc34b83e720120c4417045af8192031c07880151f8e2cc2177c0f1008219bc314861d0cda16bc131830f057617a403b86971e1a05847aa82e102c6009c0738311046e0bbc58345e981e2005459a826715e116be2d780f1002a3f0c2f485eb053517a62d78423065201dc0208f0d01e2064c14585e88b5f00547e1819301e20ca42d7828305162ae414d83e30b5a1cb22d7c66f00ee01040b080e7004e3c340b1869701e20144336830f1eaa08dc15d815d160e01c405286bf0d861eac3cd86ed0db206b40888b1886531be40c9c0f1002a0104314861d04fa0c3c1888fa905c103c6337866d01e2409400a80f11f5a2cfc337807700820584587812d01ce009c0c983e71f8601cc3e88b7b1fd62e3419485ad17660a242d788630322060c5e08f9716a9218e0288169014916be2118f8e82d30144361879b0db2413c08840f18cda19bc74e80151f8629fc0788feb0fc21a5c55b8a7f01e23fac3f0866f00ee01040b080e70052009c0c983e70d2e00547e1902700a205a476a8b2716222e3c019812d00e216bc2f580a48b5f014435f86c30f561e6c35486d900ba044c0888393092e0aec2d7416994fe03c47f587e10cde01dc020816101ce00a4013819307ce1a5c00a8fc31572409c028807302d20294215842d084a2f8c5068bda82d300547e18feb111e014402b86bf0d861eac3cd86a90db205a42d68b091ef200cc09682bb00ba044c1c984970b5f07dc05c838882d3084c5f240f194fe064c00a866f0cf61be434b8169031e06140788f27163105a60c98a2114fe2d2c0c986f915ca08644318169085a16ba431cf9d047201cc3378077008205840738f0d02c60f9c34b8051014a1afc36187ab0f361acc36c8863040e40b40418aeb04a23d8a431c05116422c2c4318b7695cb2b945734af7831e03c479a8b16911f223c5974ab997422e242d68baa94ff11047c781931fd21f460c98fd48bd319ec05d860d0cfa17a237cc0151f4d17a607180d902f90f9e02080c701923bac53f43e397522e22194d037165a2e220c9c0151f8619bc336832907c62ecc0c985ad2049064e1f1819304f22e321f1c329008219f4337867b0cda17a437c8feb04f61a1c57b87e1088a01ec1f183e71792403237cc66f0cda3a741948b4b0bd200547e1804100a219bc55c80770d2e058434380e704f21f4429d849715ce2c6c2d68b7d164e2c440df82bd025a045436d878b0df207cc2be8bd296371a5c5c78b1f031e2b92573cb8704162f923e8c279002a03c43e88b1515cb)))) (q (q (q (ReplayFast.packedGroup 6 0x2f840c5806f0cde19ec336825d07de0f1411e80c3127a1f744a284e907962e0c05281bf20090fbe005866f1ce62acc55e43ed85e6038c3378e6b001619ec3138acd174e13a43fe82d704b62d9c49e823f15de010c04a80611cce3a243528b0b173e2e9424089e6829b002c56580e3029a06e20a3c6c5014901fe020807f043e051c1e643e3884a3d821e6c2f50657010c73d42f58cfa19bc33d825d083a0bd417983c506562e8c5eb823d09d224f21e2c67b04ba19bc5778af909d20bc449e432b8cde0fc449b89dd047a13a45d342f58cf609743378b8915da2e545c884e907e22564178cae905af011473d421f80820c7a03fc00b15960bcc3378f890d3501060208b47166a002c5618205023e2cca020c07f0082002c56880a902bb18a47d9805e823f011474f406b80863a7a020c6290c3a010408f8b7d02ba0b9459382bd043e01ac5e9421f97aa189430e866d05e6265c2f3858f13290576020811f17aa139c03f411f80822d2c03f80b5015e19f431486250c3a19b408f82e502ba066c16b8fe7078a08dc0bc802b05e2087c037800b0cde19b45648ac115be2b145638abd00aa0af4216803b02ce03044648f430792230a178c04120250b5e03f815d033618a430e811f05ca010405483e320260ec419582d685db015480342d78c521874172867d0cda05e416b82f305da16b458288dc85db2e1c5b08afd165e0af40b388ba85af19bc3368b99156a2dd45768b1f169e0af40b388c311760bb4464415d8c52187408f82e5008201fc05a80af0c4a19b40d4815d046e00ac80985a3043f163c734415da0be0bcc275815c823f010403f80a9016a02bc3368197034a047c2d183b11e7a087c00e8043046e086a10fc0a900c5086e337905f05e6086c1f6868911aa0fbc5b0421b8cda13a457f8b5d15f216b40b388dc82bb19bc3368997131e16b457f411f80fe06940cb8041169605fc05a80af0cda168c08f85a700de19b42f682f3043e2f8c1f68b5d17ae10b42d681c1019e1eb436088010149047e05b80a9023e189430e805f003e163c1c8404180de01fc0bf80b7016a19b430085fb0af601045be8bd300aa09cc0ae8b27057a1a14035c20500d505765e6817f016e065c0d282d715f6029435f87ab0e96113c1c9839707422f1c5e7832d094e0e22020c07f0cda02d40578041053a08ca020c6290c3a0574172807f0c0201bc0bf80a9015e002c33e867b0082086c0cd82f5079a0bcc3438b1d15922dfc5a6805301da010c21280cf014a1b043d686e30292058c17880928d0f066c054800b0d0e0af47748ac08d0f06fc02a80b5016e19b42fd857b0c0205fc33e866f0cf61a1c4cb898f03e6105c1e586fb00961dd436380a503260eb473c43cd8152002c7748aca85eb19f433d841d02f20bd41798687079a0af45bf8b4d0da22baa1e6cb1916521b4457142f597222d3c5ba8aed163e0fc40b382bd117d086e314861d02ba0b94300807f0352086c30081b5053a418210dc67d0cf60f3420e821b05e61a1c15e9032843719bc5c88b7515da419c1f882bd134d057603f866d016a180405480af032e069410d8fe7078a08dc00e805f00de002c5648abd15b62b5c5628193158e0154139842b07e2057210dc07f034a086c17a85ed05e61a6c0548ee88bdb19bc83389bb061227d217ac1a50c0219f40cb867b083a05e42f682f305ea2be45ae8bd70da3059c1f888ce8d37002c3378e7313e91a1e337866d132e263c1e4898c8437010403f81a50c0219f405a80b70cda17ec2bd817f015219ec15d821b1dd2107434385ed043e2e0a17ac4e905e9086e0058e7304362b2a343c0550cfa19ec20e85ed0d0b06fc0f986f70f361cac80a45ed8cde2e44576906720b1139e0d28f2287c7002c56582f309cd057601d8f4280ff01fc00585ed158501fe03f800b0bda2b4203fc06f07c601fc336807904f208cc11c83c51fce062c34185ed0016057456a468381ca2aea2f6c07f00f219b413c85a78b4e08da0aec00b15be10b4564805502b916be07285a9886a02ea2d3c0dd0385168e0058adf07cf1a2456d43e380fe110413c9070879b19ec33e841d0cde2c4c5948ae307e2277418489a68387007402f415d80162b2456b8ac7157a09cc01d83f1018a3fec043407f80fe057457b8b3e82bb062c0c485a71e6a2c9203fcf1f0cde05740e1905507c601fc5dd8bb30b5a2eb418b83cd0a6e41a42d743cd887e0f9a03fc6290c3a0b94020866f0cda0bcc03f8b7d164e2f5402a81bf01da0af44cb86890bce2f440f9843f0a761bec24b87750dba046203fc2f30c52187417280410cde19b427380dd00fe168c1e689fb111e16b415e8b86879b0bcc27380dd00fe19bc29b83cc8b4710fc1f384eb879a0fb43448317176d0f362748b13057a2e0a03fc2f30cde19b43f387e9131e265c1e584e9111e16b41e680ed170e2f8c21f81bf0a76125c0a281190db61b643c5879b0d361c14372801704420524017807f0472058c0488afc89cf002c3368ac91582403c56f43e383862e345cc8ed920850cae021806285e3105c177c3ad00c50bb617882ed09d6139c34285a90b46396a0e1c6290c3a0574172800b0cfa19ec13f860105de3f0c59f8b4115862cd458b8b4301ba0af422080bb00ea070c40642ef82ba0bbc2208ed90c0209fc314861d05ca19f4337867b0652) (ReplayFast.packedGroup 6 0x3c427585a71aca34ec65d80c30402367402282d71b02059c2f681331ee237ca2f6c18b1e0a0fba2d3c26900e206fc2d38d251926062c17980c3047a08a438387750d761ba42f68d2b02ce1a160418003029117b616b82011a61169e0df807104d2169c65080c3047a088c38087ad0e220a4a2f4ccad02d633e22d3c2bd031e06fc038826905e6168a275c2691b7a358469a8cb700e2062c17980ed047a089438387750dd20524223c16b1a0d0fbe0c58055057a3f7a052c0a5088d0fb6356879b0de206ba1e5c74b089902961f783cb1b8236f46198d611a6a01c4179818b01da0fb40a78149014a13ac6be40a582c601c413480d50a5602947388ddc814b1c043d686c1014914ae0388075045208940de82391e9236521f6c0ed03160324179807104d21b9437186e70f361eb43c586cf0dde1c141148225000a06f411c8d9507da35f409881ad09d7059468343ed809201d406a80911a0e058c096810287970f2c1f6827300de062c2d384e71bc90fbe22383ef079637046de8c331ac232dc134807105e6032411e82250e021eb4388826905250296064805104d214ac05243ef87de111c037818b0bd237046de8cb704d20bcc11e84eb044917a60c5806f00aa09cc2f48c411bca34fc65f82f3037e03b405f803104521c0c380879b0f5a1a6436c86f70d82005c08c81f3014a0c8c24b857b08460e422f4c273031601bc27385a785e606fc2d1c22909d71c043d687292029139e1038c38888f375c20ece03082f081c62843ef9ac20fb660a82071acd0f9e1e6822887c7175c12e43cd9f1a1b9a1e5c2bd1a7e081c60643c59bfa081c6244329857a350216fc2df1e210b96398874485bf0c4400a416188b2105a0a6c7ab0dc100560a6801500ee002c33782df032a058400d8e7b15aa2b4403981951e1a058c78d8697001619bc5668ac11eea2af455f826900a6063c01c82e501061ad43d686c107c6029456b842b1cd62b6a172c00b047208f47ce8aca85bf053418f417981d204ac088414d82f2005403b866f029a06540b080271fb63eea0a6c31d02f2005409f82e70e323eec00e80271d8a02a402f81791fd6002c56a8acb029a16b456f417982f20a463148317056907060058ace82f300540bc800b03822b42119c0770cfa19bc7d74179802a1a5c314861d05ca05e40e0c0dd00ee19f4337805f1dd2006c580419380a6015458e4179827e1c6434b8077001619b45648ad5158a2b041398185057a05e456f85ad159609e411b80271d8a06841f3417980e60154005866d04fe180456b8193084a0294361879b0dee05e40f981bb037e08dc565417984fe19b45ab4015802a3fac0bc814d20a905e6119801502f207045ce800b15a2036c7f58b8d177619f433d82d700be2dac12d80431e76011c11d8b0f15e60b7c5dc41c180160704568423382f208cc31482d7056d08ce1488179002a0534005866f0cf62b7c793823285bf107c0b583f311510a460bc801505220704005866f15be08cc735901283830c5c070827b0c5218740e0801d00323eec0fc82df1fb2086e0cb80ba8383038402f4179802a05e40a68f5682f3002c0bc81c104362b420e0c1790016070410d8ad4838300547f58f1f02f20a440e0821b843610d406e867d0cf60ec40318043008e107c230421b8522404a0e0c18b1fd63c0c13d800b0cde189433d866d15be2b2c21685ad05e627ec40081c10f5a1b043c480a5032617bc56e857b03f239b40e28ad30ae22b1c2b08a0882f300547f5817917762e340a685e882f300547f58179171e0bcc0058ad501ba017c0218f3b160a235a0bcc0150522168c7f5867d00d605e410d41c3838607e217ac69d04510a4600a814d88823e3a020c0791cb100560208015166a2cec1048b46802b0054020814d16f5088614285fa843f01140314061803a01820a6cb9d04122f0a00ac041002a087c0a6867b0cde3c9a0a6c21f0082002c0a68ad516fa2e8416b8290829b010410f801505ea053419480790cf619b411080ab04660b5c13081c3046908ce00583e6829b05340058adf05ae08ca0a6c079001619b456680db05ae053400e80431fae08d217ac015043e0bd4194c32b0b450bd6020821f05ea00541e2903a85eb002c5668b8907da0f32119cb8704022dca110c0790cf619b47898232802b0bd433d80410cda005403c8285046608dc0e38261043e0354015801d0c3a189c0cb819b044201fc3068e890966398a17ac67b008219b400a8079050a08cc11b81c704c2087c06a82f1888202ea148c20116d9088600e814d801619ec0a68acc80ff002c7b98ac8802b010400a8b7d174208245e94015802a02a4020867b043e065c0cd829100fe0884194429180820a441e2832907da0bd2148c67b04ba18a430e82e5001619bc5658b8916ea2e5458f84e9057a0bc44944221808605367a2860c80ff2e245ba8209172d00560208be1031601bc005801515aa2df45c78055037e0bcc18f832b171e2e840058ad50cfa19bc33d825d15ea08f4061893d04421c043d686c1014a14ac5e88e6b179a107449b844707ea24d41d68bc6802b0104337807f043e39ac0a683ed078a0cac3378e6b00822f840c5806f00162b241948e7315b601540df842b002a1eb43608729014a0bcc0c5806f202a0aec09080e7029e1b9c3c58705052208821e2c2f30082)) (q (ReplayFast.packedGroup 6 0x40a3dfc0d9081e02523ddc3b31bb51c4601d81bd0d33020c7e582228b4f041425b811289cf038c0dc433186660cc431844158092096420a8094882f063439f42259b960c4c052c225082e02946b38de5197e380c0df8d0f05c705ac17140a5844a1ab42d3822504ce105c0df84e71e8e1c440528d531942030411e8292814b089405282bb037e099c20b84e704121c1480c85a70f7638b4061823d0bd21a623ddc7d1198d139e11184e7047a32822d3c2250b4e1ee610082071b3a0b5c61c47b78da2048a3d9c0e308c11e260b58d0c8b4f089420b80a50576169c10082071ab60b5c60a45a7837e099c27387052032081c3e885a718a1139e114822305e608f46634417844a029420b84e68e5304c43c444e78576380c2738d668d8703ac36144e79bca0bcc13781bf0e51105e078822509ce089407880a5082e06fc13382bb040e305417987298fa208a47a387288da3195c16e452b81d62ffa171c0eb07cd0b6e16d862305c508966b08dd71b7a3704179826f031608946b08dd71b7a09bc1798dc1014a0aec0788c33019214ac6be86d11a0d14ae6838d6105e6062c3d980d504de14ac382901906151ece6b080eb04de0bcc0b1872e8da30604368469984de1a623d8c0c11e851eb625a8fb68f573a4425943e784de0f9a3d1c0711fb91e6e0658fe48f23109c22743d580e60f520a2c27302891e3e0368fe282f3060c0bc478d830641723c5c06d175d0176028805c8acf18d42b3414980de0522043c06d010d089e0388226844701c4111414b80de052a0a7c06f029d020e036808287a301cc1e841f380aa07ca08cc0530231044e0298112822b014c08a411780a6045a088c05302210f3e03983ce87a701cc1e9408580da0212243c637090d121631b8484845301c4114465f8c66197a331c6330cc5120e31b84828ad318d42b445638c6a158a2b2c6350ac91db63d1876c8ebf1e8c3af47798f661ec23a3c7b30e8d1c2e3d9870a8d9f1e6c367473f8f56404200bc7ab002d1cce3d5873e8e4f1ccc393470f8e661c3a3adc7790eb51e1e3c887868f0b1e443c247498f221d22348c7bf0d211cc6398878e8eef1cc43bb47558e621d5239ec7310e791dd63ba878c8ee71e2c3b947638f161d8a379c78b0de51cde3d687368cf31eec33c47b58f7219e23d8c7b10cf11ebe3d786788f331edc33c47938f6a19e230dc7990c351a463c9861a802f1a4400b47d185e6062c137830a8f1303b40298f1c8dcf0604373474580f23a9a349c0791d510f7e03d83de813301d404c409580ea02521f0c07b07c10f9603d83e48b7b19b42de423780f208da117c079045d08c603c8230846b01e411a45018cde14022e0c66d0b81140e33785028a0b19bc28244ff8cde13fa049c0750125024603a8090812f01d404b45bf8cda16fa2ddc66d0b75056e03b815a82b301dc0ac415f80ee057a283c66f0a0d0b7e1df82de8017002c34947418c9a1992396c3351d1d1cae0228e788e1b002c56d470780162b62380c00b15a91bee0058ad28def002c56646e980162b2a371c00b15911b1e0058ac68d83002c562468780162b02342c00b157d13ae0058abc883b002c56140ef80162b72052c0a51bae380c6b78ded04ce01bc0df80ef1b12033420e8cc7047a059c11187070eea1aec041802f006200f43438c50883b380c078841681df37b40df8d6f00de380c1338d1701de331c061823d007205ac7e740ef86561072052c0a501de1b042758d671b82379465f806f031609cc17981bf04521c1c3ba86e90d0a1ad437b469d827a06ba275c6e30d8e13ac27381bf040e1a7237cc4a719a11a761348c1f0d3a2fb2275c06f04d236f46198d7d196e0bcc0648167006208f427546e38dc21b8c363c6c71ac11b8e0cb826903160bcc112812104d206fc07383e7040e2ffc0b58bec844b01c465b8d07047a03ac0b58225079a0522360c0a50d82359c6e08de500de062c1798273037e08a438387750dd21b8c37bcd831a1e1b9e03780eb02ca0522371c1970242039c36146c181de1b04370c4e71b791b6e2aa802c8db31e4438646c181de1b0436c86c70db609a40df80eb07ce05941038c1e8db7081c5ff46d984d230cc6b08d7d0192062c1798d070da304dc0b286958d2a06b2360c0ef014a1b040df819704d2048407386c30d8f081c60a46c58d02177c0f446c381aa0f9c0b181b88d8303bc35fcc330426377a077c0a501de359c6e08de500de062c1798273037e08a438387750dd203c465f86850d6a360c0b383e701d6343a35ac19702411a1603780e7029205ac68740ef814a1a1407786ad841237da34dc427076237c2269c4d30c9e1992077c0ef01e21a6c1048d728d3b030c11e81670d311a6e13481bf0d36080409080a900be17a402283e701d633fa34dc0e707ce17a62f4816702ca321234cc07105e608a438387750d760f9c001808287cf01c40c582f307ce0522342c2691b7a3584038818b05e603bc6be80cd01e232dc11e8167044a1c1c3ba86bb0dd21a1234ac0710de61bbc3c587ad0e0a1b8c34a40ef832e03ba275cfcd0449029605284eb1bae380c6b78ded04ce01bc0df85a71b1203340788cc7047a059c11187070eea1aec041802f007a1a1e71585ed875a01922d3c2010b470b5c6d744eb89d6359c6e08de51a7e01bc0c582f304e606fc15e85a289d7) (ReplayFast.packedGroup 6 0x3f240b187f895cf3f2402487ef15cb05cc3404ae388660e2a1f7c149014a0fbc60a80bd00d632840628d710f930ec403343ef829202943e483ee8fdf095c3f747c98f920c4418a8adc95bf2b7c06080cf199d2b7e65680c51b152b7666280c11b0d1f260788a2087df111c0df8149014a1f2429583ef00d62b5656a80eb07ce331c0608d8895ab33e40608c8487df111c05287c907de0c5c05247c98f9217a40358ab08f931f2418b8cc5065631220a4c149088e2b541058df695b70a9c1594ad5814a052461c844715aa2b661028df695ab047c6ce42958ba216fa0a4c447014a0a5456a814895af10fc1c84ad584160c447124ad3884e1cfa568c1a30175052614a8149088e2b3e1058d72959b00c41cc83f500ba2b2e7f0808482930a54223820b0292062c7164ac987462b1e02e8abf8d621d542274149852a111c1058e2d014a111c14a820304162afc13681bf05e608a43828f210de62b1c2f4814901d606bc67c4ac7888e06fc05282950406082c55f8ac5862e1a52560ccb105c633fa55fce2d04da06fc17982290e0a3c845608abe958706940904ac182c63f246d94abf829203ac68d4abd82ce06ba55dc5d50b812ae670b81bf0d2b33141718d12852b111c05282950d2a0c446b446958d2a28861888c488d2b288434a46998ba21a6255acee70036017a510c31504da0c44510871115692ade2a48570956b047c6d54a2182ce361a34ac0f10622331214ac44704da029414a80dd01ae038460a8c51183e2fb455b82f302ce1a5214ac44704da029414a8c150b4621a66a9806b194221a40b68cea90d31c4408f8d5a8b470c5c6b44295888e09b405282950b462adc55a8a2104da1c44434811f1b5d21a6136871110d12ad603e85e88b4706fc3e485a318a20b8c5ff45a384da1c442d18869837e0b8c08f8cfe8f9305ac18b8d12852b111c136829510d22adc3e48a2198a2307c17986948f93111c0df8a210f9121a614a8447037e21a4295cc510a560f9a434c295088e06fc19587c9998e0f9c0758c8487df385c0df83e701d6344a14ac0a5088e09b40df807100aa0a543e48ab710d231445f682f300ea08a43818f471e5e3fdc1f78423181a02ec0d28c61084e10bc62e860118c921a603585e88f930a54223826d037e01c402a87c918a22fb4179818b00ea08a43818f471e5e3fdc1f78423043630323e4c44704da06fc03880550656331c179818b04521c0c7a38f2f1fee0fbc2118c93032e1f2405d429582c6029413f8295157231445f682f3156a095c4344ab98bd2058c14b8f3e956f062c0c08d88956b058c79f8ab1983e05945ff4295814a0a5418b8cc51e7e3122557c3ed00b9111e05284470622372a4d3c6030d011f461388f36888f2abc6198dbd1bae269c65b844700621f446b044479ac2269c2238cb6934f2abc6198b7d014a035c55a8d951f9201244d347d19a0e03ac55887d090d316fc4344ab58422377a559c51d0d012ac6179826f029a1bfc0a4801104510526179818b02912abe6b080a5144229fc6be8dcb196e03040b38dbd155e0c446eb4aaf84de1c4408f8d9494ff0c5c6e54a2180d60292506c62d056927ee13e81a70b5d269e1298eb10129265e0d386ac931b133c23686a4818717cc05d40a5814a030c6fe4141834605023f3c57b07151b860d780851ea61bba061c0a5018637a235dc2d905a618c2356c28b1d0d1a662a485c08bdb1b3c35b42258ba21702061c0a51ad208940df82670d5a08f405280c302ce269c34c802f007a31242f68e1c8d5b029435d8cc4859b10fc1c440a5814a26343568dc11bca0c4c16686e08a4f05340a542cd997e37041368d671b06059c06087111b4a01146878039059a04e403283b31c110b366e0826d030203ac6d2804500de01543e88ef3029a1cfc0a582cd0a4e044c69f81a31d9e017a293c4e30846125c2938e0b034e14ea166c2bb059a044469f4711847e1c423dcc7e70205169e48786cf1e5e169c02e4699806202fc34c46ad931a029411287b90d5a099c6b28ca1037e33ac066816d0072265a356c2070d591be609b8d0c8d5b1be435649e787ea021237cc9fb0df200bc4f38a0d0072082468d4a0d941a04e464246f9837e099c4d38a2119260b340d18127190a04e437c4a2184ce06fc4d3812b190928367b88cd093f706fc0c080cd04ce0824669823d02ce088c38286f3035d279e5f6803917fd269e0668167132f08f434c47b9814a1ee41898d528f73089406187b91b0108966b082251b79263607886bb1b821b863708c40925310cc1c448cf881e232621984608dc3082c70646bb81e21aec370425984b21a02447c71d0f5d20361968370900300ac1b946bb8d7603c4103820918c51fa60e581e88fcf3bcc36546bb844a35821e2c4810209030e11281bf04ca02941e287e7195a08f4061822320061aec3f447e7837e09941898cc51a2608f4061816b00721a621e2c2070fce0c4c19583c48ffb125c2bd83908ff305241e682288a6b110429a43cb8e7e0f2a3f7c41301291fb62eb825a8fd332b42f48cf90072020a3f3c0f1183d1f8622c860c8fbf1dfc2b347dd86ba1eee2ef86bf9d5615c2112c2251afa1eec35f47d18d96040a3ddc0cd04ca03c465b823d02ce1c446ca80450fa2019468381390f751f4607880cd196e08f40b38d0701d600e404186b70d9e))) (q (q (ReplayFast.packedGroup 6 0x166c0ec8d5c966f2ddc11f8b371ab12dde6488c99057a327a408cb5f16ce02c405788111711206e43487928f8f2d7c3e38b67102302bc05381b88f8f2d7c5b38b870f8e20445b787d290232c2411c821d1022206a281c0b3015e01ec03b8b610a72140a40dc07b00ee206c282882b8c5e0ada408c07b003201e4011882a8f8f1f1c10e8810905707a434c8822902308e403a8019004601dc34085db0ba2176440887d703d22ddc41547c780f201dc690807900ee353c5b78ce702561f1a5c6c21d111d2e2e2a0856497130c3c18f4b6f80f22dbc5c4816702d633ca5c4cb6f00ea01e463d816519512e1e05880af00f60c3c00a4b778102076464b481b90361f5a5b3cb67101e14845b94b678162008c0fb823900ea01dc5b9867f0a3605d41898b6716ed2e0e3c987a1159d2dde03d80790fe620645bb882296cf01ec00c807900462d9a5c0c3c909d92dfe233848496eb01ec03b851716e92df63258eb296f7119425d848496ef08741e48ded1a760af46de4b7588de14125b9c07500ee05ea59bcd57057a347a447c07900ee0bec59b888e96e3177412e47238f0e1c8a5b7c07500f201dc64d8d4f02da339a5b6c1e304bd2dae18487ce96d30b0c3d4865e8f7b1ef43464b5185fe2d4240dc14310352d9e34c85c103d22d9631682b696c719041618eb70f531a8c3d44b6180f601dc23a850496bf0084057812096bb05ac6574b5b850207340fc4b59a0562d5e77d811096ab09ec7644b53809602525a8c5c9043a1ebc38e82f683ab074c0ea8630969f0f848118519161d2d361098dd296970b4c090424f81ae093c04a4b49833e05625a3c0e1168b066405d4b4381c22d060cd80ba967f11041c7424d84f2093459ec1c7045d2cee32985510b1d2ce672a865e966b0fc41f58c828c2b322409a8c70858f038c06a8c86857f0afc30a82c6966700c41f880849663162c0ff4b2f8196109459143c5807e0f12596c079050602ea595c5d50b792ca614381f68d9b0e7424086cd00b92c9e07480ed18e51b363668104964b104c2ee80949647014c80e4b21809a00b258fc5510caa18c258ec265037a08ec1114061817202b403081f89637067407981289633128c21f838e960f10e4583425784ae2c5e06b80948d1f0c247218e490d1d2c56290808f02f92c4e13e830e962314fc2b24b0f88ea1402586c29d06412c2e23786a4961317443404b07866a0e2a582c5dd0d010de62ec860c86df0dbc00f83789603036404a4aff8096101c57ec32f06e12bee316857695f3145c237848e95ef1d5c3be85630c2e120a57ac5d90d012bce237849295e3078c15b4aef83c615ca576c36115d711b42484ae988da123a573c5250a011d663ac872095bf15242dd4add8a320f7427f4ad986c23a9256ac54d00592b3e31d8eb6958b0d9c2494ac18a9a152c0164ab988de13fa14fc297053d2ad6284868095630a743064a2189aa1992118c1c7046121a63d08eb68f930a9418482fc8f1301cc216873e8df301d406a80ba8d671464282469b865a0eac1c445ff8096024a2d4c19b01c616a20bcc03900a6030429581790bd33bcc359452b82da020a223c54f0b750fbe021809287cf067407981588777178c20f432981f20562185c19d02410b360c782bd022105260f482a90569029619684af05990166062803d07ea021a017c0a5029201646de802f18720c2c37c8d8086170c5c6f4406b8bfe1a02017c02f1b020374686806702720ecc6f9402f80d637c401780c5159d01ae06e87c8805f35946f880dd00de01541958e7b19760c5400c802f008e1e240338ded1bde09cc0c583f5010a1acc39f84230d3610a46fa8df903360ca202cc1490616016418580a5156a0eec60a8d53018201ac65043bb956a0c2c1f78149014a0f9c0df852b0bd221a41dd844690d302f4031804315b917a603585e906222b521f3cab50616029456f83e700d6033c62e45a38776019a1f3cc1f00d62b7a185c30b07ce0fbc2d181488db7155c36d46c389c614c234ac5830b0e18c22d1c5a3026e082c6c645a38416346a194c27f01750c2e05285a3014a0fbc18a83171c2e06fc34a81bf04da0bcc11487052032062c18583291a26065c36143e787de06fc0528ab507ce14ac60a47118a3e1a02295cab1144214aa223cd131b0e04e471143e7814a0fbc1368869023e09b40df83e701e217a438843e7823e01ac2f483e70622111a55ac3ef014a2ad418b8c48956b168c18b8ab48e2333143888daa956b03c418a8ab8888f331c3888dae87cf0f9c56080eb0e2232121f7c14907de30cc2238d7d026e341a53fc339066e18c2223ca7f01490bd6038826f05e60bd21f7c0a50292047c6ca81bd01ba358468380eb07de35f409581651b9634d41f38ab51bad0fbe052811f1b2a341c6b081bd065632dc17183151bad05260528447029202f41f78ac51872031c06580bf1b0237c465d8b8f04062b9c6ce4ac587de05240528ac51b020304567c06b19752b1622383ef05ae2b646ce47f9882205cc04943ef888e0fbc567814907de02fc0638447014a1fe46568ac5062a331a562c1bf15891fe60a483ef018e111c05287f904160c546c647f982920fbc0638447037e026c04e80a515d2362467c82f301d61fe40b18fc9040635da574c3ef088e06fc0a4809b013a029410183171c2e344c6d582f301d6) (ReplayFast.packedGroup 6 0xcd421c83e08eff10f42fd45658efe1592685c52909d9341e32285291ea10da628e8369092533fe06f806288b7116c05d4cc7867a0cbc2b847c3998e1f0a67cc4c3144d33de1ae881699e70cfc2b84ceb833a03cc0ad4ce99c2238543448e0499cf11e43184cdd8a522a12669c0ff0cc1334622a8ccf887a1822353c6a71d6d33261af8420998f1e847da4cc5832a02ea661c29d0c1132fe3bc879f1f6932e62a0863b1cad32de3cf865c98c30734140823687f714541fd468f8c8e1a3a17ac18b05e9041e01f810697d7032c63045638b22158a5d2c0c117d52e3e5d28b8e8d3b031c34e47ad82121eb224ec63f09391ab603a86ac96db06345b643438b8a0d0a592c0d91649279e06289e6968f09f45a3452b807214aa3f0c5db0fc12b360628acc8f4709bc3d14791819e1e421eac42d07a91e3e018878e8593073c1644c458342311260ac1a118292fd601c8bf4978f14845e34cb1832e048a5c6c1a317192e660798b9896630a24598430b81e60c2a3f7c0d90fdd1fe606a87f88f1702fc3c54adf8ba62b7a656c443050a02ea654c43f09461a6a651c4cf091932862c981d90b9a2c4264fc27b03f9041e240810685930b240fd4c93838a07ea648c5490ba615ca632c0d9012d318e22181a70a6d2bf60df8afc91db142c476449d8972119424e48ed8a2614444764c0d907220d4261884096bb30345ae8d548d5b034c3564c618746113a1f7c0d307dd31760e381e898a311bc28045538aa600b2624c32d12511d160e68744988b10ec5e44c4181e63b9a61cc4bb098229ca2b1c63d0a7e158c32f4c338b96395a60fc50b08ce120a60cc3110c191a2e3458e491d6d2fae01c8bea982b13ec0ad4c13830603345914c0d82da05946514c0b87fa39945ffcaf906e12fd60b680c101092fb636786e497d705b437045ed807203042f64be98ae218ac2494be59cbe14842494be38bb2205a5f0c52d0eee1b7a5eec6a71f692f6e099818303652efe5df86e885bf0b7c3804bd98a162dfa5ebc65d0d221e725eac5410b8a15925e9c5470ae52ea65d48c368f6301bc3d84bd18a3a2ba22f6c16d0bd92f3e236851d15892f3631d868a979313ec29b4bc78bc6023c2104bc38a3e124a5e0c5170d012ef65de8bf717ce059c5fa4bbd977a2fac0b58c12977b05b40b28be88bdb02142f68104977717642b840b38b9a02ca174c65105d2199a5d6c64f17592ee62328482976f08041018c42976b1cdc1a44bb38256302a5d8cbb1026204dc66e4bb199ee04b46944baf83e63bf408c4bad85d6199a5d5c5db08c12ea61008c44974f30641048c1a974b082c1098d789747146c3404ba19a222fec1058d00973f081c1018da2973b00740fb4b99833a4132421c04310850ee602383b8972b007c012802b172739042484b9188820e2a5c7cd85040e35fa5c6c28720952e1e05680ab0bf52dee2038b77865e0f7a5b9c0eb02d6052a5b7c1d103ed2db6274814e96bf13ec73a4afd84da07ca447c18f0231210e06980629063088c38487310bdd1e1e21e85b5067a0f823b5c7870ed5008e0fc80230175209e42180811061158e3cf877d0ac5208e32b86308d4b135435243438686207e2a085629033066459643fb86060fea40bc5470ae11d262b98571009a2bf21fdc5cf01021e643a483fa902b0aac15b480f8bc6023c12e47f386a60d9401647e3809602623e9c5e70b011f366dc8dcb0b5a375230dc811015f02bc3ff453d8a2603fc5bd42418ae618b415940af848202bc41340b383b215a2057c7c7015e199c32788168163193433340af892e1fcc3e380b3016202bc29e8533061e186c1848e1a8c3714a440c453d892e1f1c33380b3015e01ec03b86210a72141a120c7f316be1f1c3f1861b0a7a2dd43e988190c6602c403a8079004601dc2878143054a0bfc6b18c9d1a46090433c872705f20af40fb8d5e8a7b1f8c3e3861b0fa614f440a821d0b920a9417f807500f2144c4478cb902d6342a29ec7e3170e1f1c30d853d0fa6208c3e6880f0baa1a023e6c81500f601e44118699103e01d4012801907d202043e6453d8f8e1f8c30d85090cfe0a9432082ff0c6601ec03c87d3102a2db428c881908ce050c5b788230d32170440f853d0b9a396a5b7c2a505fe17245c64b6d8f8e1f4c4078081102a01ec03a8025003201e465c821d10461a6440f87cd86ee0d14661461b8fae20543f982a50c8218cc03d80790f9a131c5b9867f0a12148428d880f1032119c30d8823043a0f246f4461b80f601e434c85c1103e14f41a2861b0eb6120a5b5c7790f3e198a5b3ccf719d2059c63f47c78f8e20443f14b378cf21c9c7ca482980ea01e42f08b6c902301d403c829d16e11fde33f825c8f8f1f1c3ff47d780ea01dc28f817a8fab12e440d47cf99de059c63b47c785d6209c5af8b670f8e20443ea807b00f21a6405780a703722dbc3e787d716d60a94284863316a11f564088b5f05d6209c5b387f70472008c00c81e9105207643ea80af014e06e45b7482980f236823d3c63306121e9a3fbc239004600640f480b103ee02bc18788290b360c243fb482980f2366c1028dba90231f1c33f8b5f05d6209c011823900f601d400c8079043a204418888230d3216fc0f485f1166e0bcc5bb85950b3620a25bbccc9047e36c259bc239004600640f480b103ee01d403b8b370fee)) (q (ReplayFast.packedGroup 6 0xc8414c81751d823e7a345c51b03ce148433e82b105ce05d4270830b183222642ec863b159e1e74723868b060a0c440cf868d061e179405580b9110b1184304468b863e0a8414c8e5f1d66179434584410bf62f8c751837106623934329819d18322212759c5d91192181272fc5d90a921d2472c4e05833e39326eec32f0059337e2ec8b64983334b467d8c010262337a4edc1f114dd2186089800d0e7d1bee07481128d8f0a7413046858d0a176428f86810c4e18a42498dbb056e0d9c0f180951602276a342c8430bb21b1c02481e30d0a06dc0da817309c2025434087071cbe19b430e86290cde3efc6c382b51bba0c4c18b86b5002a00a466790228d0b077c0f180490bb23814340866d0d8208d437484e10e0e362c4238881043a17643408c190d0a1bec09c848110c1381603a8521012a02ac05480ad01ae38147c1831e8d8f1b1c2ec8521056e18b42bb804b101934b67568c0f026e34b2756c12b025a3082755cdd918b2081c7034bbf853a096c18f8aff850608da363c5d910861a0431281c10d8e15dc57f801506220c4c37b817715fe00543368eff1d4e3a8c0478235177d3aa62d6822298332bfc2ec868103c6070400a87bf18313a9e01580270cde393477f80b71d4b40d400a4e9f86760f7a74dc2e105ba068c0914dff989a37fc1038dce9d270a2c2fd4e91887e0e2a747cb870c153a260d280fa96d718cc5b54ab78bb22ada72cc5490bb22b7c2e081c71cb11ede17f8f9485b71edc16d4e878bb2078c2bc4d578a3611f40aa8d571c1b0d2c2824d578a36341c28083e102aa3a4a535ce0d1aae29aa740c1530a0139e66678bca9c97183472586069cef395415a4e739cb60e22738c853071139ae32a82ad0c612f4e2ec81e317a52e7e1968e54840308046148b9f1b25399e17080f70c61396e32b8ce69cb317042fa822e96cb2d942b94e5585520aac0164e2d86b23872156c2ad1c591efe02587be987f11d46834847908e362a100c201187d392e21b84609c5b0abc0164e2b886a1182712c28903f136366c68a169baf18ec6eb4e239bf638bc1798d748d1718ec34546138c26120a6c5cd8b14e5387640a82b7055200b2100c20d040230c2700cc4f1c02081c6e9415182a205d270dc51f1c82123a442c88b0a52221261fcdbf173e30fa708c63b1c2125964b28dbf041630fa1ddc5210775341e28d84fe95df15242eb8aee85eb06fc17a4cf983e22a9a531c50d1a0d25be23e850092cb08241098c308f871f0c5e648898dfe1bb2424c96f0972131c44448479092130c26388469093252c2648848910333e450d84c91101212e4b284b9098e212a4b2c965098221224b7ca6309822202200c4010d01214e329858e8ebf25bc4ba84bb10a5192e3258469079214342948e150ebe13b2246c6210919385e196838c8f0310f43c04e158a5211a475644c5898a1eba708c6450c8e26e2706c46708d22992705c89309822a0a704c9af0a1626ea702ceaf0641380e2868a508aa7194c31885518aa2154a0b0c5db06b605826fec4c110f537e63208d409bef0d542494df588da2ba424984cf1be701341b98df1805607a26f7c5c503b237ba6a0c5410b8a3502353c63b0d4d35062cd8d4097173f44224466383b22e2c3314def8b3637ba4b6c5cd0b8a25b26f7c65d171739545c54ded898e12e44424de98efa3f145c54de5828e1dcc296478180f602ea3b5c33f0acd1c3e387878088b707c42c0445388a6116a2d8c76b0b61347e198837292bb257468f4ddf94fe0e426eeced7096512de25b8a1d097621ca6edc0ad0a71375e7258eb69b8302dc2304dbd81ee049269cc1f11a7113163b284ee896f12dc26288849b77079c15b4db38cce19ac32784d89b63368c025817a9b5f0cfc60f434b88760f8200bc0170e6a0d2a2bac5470ae91cbe13b872e8fab18fc3ea4dab8bb22f4a6d2c5d90af136866988da0947328e42e785c712d928e651c85c912a9368e0bb817b01aa02526d0ca330a1a299a6cdcd9b0b8e36762e4895a9b3729442e789809b17362c44c4d958986363626388729b1713145144d898a162a5a6c3cd8b1b12361a6c5ca5f14e612f450b4d898972130c50e4d87945212dc544481b8c66206a5f4c51f0bb22fa26c2cd850982132450e4d8590e612f44424b2f80e62cba6c1c1051df206ba6c0c32f07c135fe2c78d7d88820e2267bc5df19ed35e619e85708ed30cbc1f2475f8ebe1da26bbc4b5092135ce2f28606923b24742e688b69ae314a45444d6f8a522a0a6b4c33f0925359e72a865c970718cc5c14d658ca618c26b1c5c50b9222ca6b0c9190a2a294a6aeca4d0a2a244a6adc51708de01342494cc38bba330a59cca670a1e23e240fc5c51672207a6acc5cd0ef1355e2328a809aa7144c6a94d558a162a526a9c50b1211353e1a28af69a83076472b4d3f88b22f1a698c50b0a22290a3bfcd310efd34ee21e86049a6b14fc31e8f9895ab15e42b9836b15a9348e2f28d229a633fc43064d2ba00218321a1c599068534a622c86049a1f18f46874d2580920262691c28d0c15348625c8a8292bb17144ae4d1f9a3e17342e589609a3f261c2e78a5692bb17242e3895c9a37346c47c85151465346e288851311dd28ee02480929203240428a8a3a9a2f171c2e28a589a2703640494ccf8862333a688c43107c1343e2c8865e9a1b) (q (ReplayFast.packedGroup 6 0x107a401c46701fe12121e4c07b00ea01e403b80811976326c1e4814310052d765ae8ce4883f14741b3841e8b632f1c30d44ed8792171c2d884ec9a53176c6944d018416084c6804cef85d602c2671c5e31cb91f3e3e78ce2994b32946a5816b19dd3646105821304223642402c21d10092dc603a807916e1329e0b58ca69f4f31dc2b08c829f4b01ec03c82249f4711d42834ad58bbe2b523b5c6230565185e23186170ed62f0a7d0c5df0ae13e762e385150ef11ace014847b0d66290427f45998b320d0a7cdc9f50a1e235a701c51511ad2a567018a948d3301e403d86988e1f245c2878a948acf1734125870f0acd3e6608f83209f2f03a40c881129d0713ec7414f8f9ea62fd27c6c40f0bfd3e260c786fa9f0f032c77649d38612274a44ac4c711293e0e38a87ae9f03117c3064ee98bf23ba27bfc5f90c0d3df625984cf17213de62a785bc88b7192422d41fd83fa327c3034f7789461cb219dc33b09f2408a400c01d10013c3e15482b29dbf17842b94ed781b606e26e2c3991c0d36a62218ede9b330c2432085951ace1ea47da4d83888610ec2234d6783e23c3a5d4cd67175230b26b3cd67040e080c6d44d679b3208346e24bc18cde2f026a8c0e90306360a580c0431dad130e0248b0086870d0c2618d66993b0c2415282f6970311a45c04b398a9e2ce253dca7b1aa232727bac5df0af1328e2368ca2993317c42234a8d80f20a147744a7b82da3272450c16d02ca326225dca8d114212ec53d4f73850a08da7b8c433071d33ee28e8494995732ac63c4cf1925233b600f806299cb3224676816719f532ae672816719e132766558165193935460b58d5085c706fc1714f6f806a0172012c02506e53dae01880829ed303b40894f63887613ec5bb4d8188762dda199c33306e531261d48c4899b700c402e4c09886236025fdc01b1ec50be615282f8948306840ac49ad834a049a43cccdb18122fea295c8791482042c4d64227837a08fc1138fcb0a553d8e01483728dab060c7b186d502213d8e0958c7e9ec31cf435e45a381be168a7acc5e10ae13d5e06781ae9eab23140f889149e9b073414081f6908f03cc4234f4b88720cd41c84f198ba63c627a4c05300aa0b127a2c5dd04b53d0e1ee86b283fb0a240fe4f418346049a282c42508950cf631585010a0a0cf41a54f3f88760f7a79ec62f0c4612ca425c84f098e259a3afc84b0ebd3cee296814b1e2e1dc279ac9ff06122702798c51d08413cb62a7858e999f333c2f985ba9e5717946614f2985060c3a5e3c2e71d812b6e1808778901f18cc1808515197d0d7e1738ada853f11642ed829f101e2f1c047835f04c2071c0164eb58cde3ad2780c04d19651c9639284ee9da712e47808ace9bbf13a46af4a5d955a172c52e42d1806603ac0b280c702963b4c02e42c985920e446ef802b05a207ea793c19109321bea791c3a901493c7e075818102953c760c3869c8d9b00cc3664f1b89020d2266dc1370262336a78cc5490b79314628b8c509e2b1abc02e446b81d211ac24d4f138b720f82787c2a505813c361b08bba9e1304b40958c229e07177414e86069e031e7c3ab8bb89dff1764778c361102d38960ea82369bd7162c7124d5382563bc2673c51b1bd52ce62e88ce68777023c1dd41618a3a05824b7cd5316711ab60d386ac8a570304295468b8a3625ba0eec5e103b90a6e337866d05361a2a2d3c12f0b4d106e0298f2a8833106c33f84189de3060c37d4eed873200dc02e4ebd808a3af26acc6351ab13bae15582b49dd3038c7c94ee583ae15a276fc27f168534ae6958604883f01d403d841e9dbb3a4425942e1823a0b8276cc5f90c153b5e06980949dab152c1ac8570981304dc0958c089da73c5c3554ec5942e14445074eb388621182716c36d1c5907762a681dd0ae53186630858f1d4717c42fc82369cbf06547264e53855e393260ecd71152d2ff60cc8174976736dc63682031bc52a3e5a88a8e9763079c73b4781976230745d98bfc89d71bdc3c084ea9c3311cc7304de786b2377623884929b3f27d428689de93cb173c2e489e499cf17c42de4cc18ca6339a65eca730a22294a659c07b1bb9208e3378822847708ec6f38cc1047e369a11dccb30476090c65e4cb3996608f46cf4823855a208a6f5c15502f53706429872c92df05544b7482388ea208a6b5c27904fe16f268ac279045d2e1e2ec884c958b011c03249e781523702426ce4b170e181a423c19d02451a162ca8a24878f17642b942918d0a1764148851f0d0219b433783c7053a1d0c34543c78bb2147c340866f0cda189c0be81b7036a019c27583c70dee1e0400a8ac51cf11e06772884d047a1ba21e3c5d905320c5400a8781078e1812176c03d13cd0a4634285d919be0bb434081e30cda05f4270829105ae1c1c37b84eb108e08f43748885838e08d2345ce9d00290bb6290868b036e0bb42ec829d1c950bb634581b70a420bb42ec8e4a85db1a2c2708cdf05ae05c40da85210a12058c1268317062a221415a8ec105560bb2442c8471b16365472989e885db3e140908c4d1ad6373c6f58d151c32350c09682ec8d17337c0f185210a12337c34285d90d16362c4238d9513d2394c190831f05ce05d40cf830f015602e414588849ca70bfc31981d7051a397c4408a39043a394a345ccdf0d0a079c032868b063a) (ReplayFast.packedGroup 6 0x99c63c805508a6051c01081c3084602ec2c68c8b190e16bc06f8c7d0dab081c5f3458d884e321c0728fed18f9114e01081c3017a218c05d8437190d08a601081c3191e08a405e88630176321c21a8d948453323c1148fad1b2a00a456b4229838608a43298655024d08a664780f318e6062c1338c7900aa01bc07b80f503ea039c014802715c218c42a7823718f606fc179858d045216b46428453028e3c840a784e31d1a3652229c0f501e600a401081c3084610bc21483e11916321c2298ea11251163603781f501ce1c147a38f211fee053c21684e31d3a3212133cfc704cd16162c2858d0c6116d601480271662162c2da82af1cb62eba133c02703ed07d61338263004e07dc13386d5191e09dc0fa46d584ce098c01382d98b1607e2133cc7904da31ec1338c7d04e6320413a8c8f013a098c073802703862b841878315046e0aec1578c75062216dc73382d90daa31c25aac43d0b6a2d3a55fcbe707463fa463e8c8d10c62afc7b78c7704162d5463c4abf884e218c55f4fd5884e2b2275ec1c3024535ae2148445190a346428285ad064a35aa5e2c1871fe91e1e214842d190e2f146424117831e014c43181311d7a3f54354890f1de6045c0888497001a1e1c6d68c8e9fab218c7e7cff100b93af60c7805310c600040018035022231dc7978b550b16323c3c3c42904ee3cda256c393095a1e4464544ad866a0e4c25a8863088a2b841de8fcd08a210a41f48c8f0f0e39d47e784f918ee01142568baf1caa1a52256cae1095a3af415586308a0b218c2228c851a3214127c9c441038609fc2d88fe29d5309fc7c94ced818e21b609e805c843f09c47544205991a081419a832d1906087c64384191a320e5c436421f840a037c6764205887e073c63a8e910712125c25184af191231c41028c790b16323c64685b11faa3fcc10f8c869fe710a47fc4fd58386098c1358ff2843f32342d881c301be087c8068fd49ff3060c0298863074221842274ff39fc631f2102cc8d040a082463b872b18f93fc61d28c8c9fdf04cc6444faf8eaa1e420e1c1c30e8331e43a08e699cd22f9a431c0cb019e218a73dcc791cd3082c6464deb841631e2593c67f0c19218e63a81cf17cd07d67e18c808387070c63880a9016a07d45f3805f003a3f1c0fb41f5838631c405a8c7f1ce60b3c76541c383ea070c5f388631cd2323c73981c51bd507d605480b503ee00740e2805f1ce62f9a0e1c1c3015207d40848c8d164e31f41078ef518ed070e05480b50385218e6468be7016a08441098c7718fe31f476582cf059631c4431831718e939ce63b8211191939a6734813118e2068c64081a51b2939a663a81991902066c6ca486397ce218c64782111cd231da431cbe7018e32044318c7303423652734c0b50b163b22431cbe710c60714734486381da39ec5f38863085210b46438c851cd20cd40bf80b7016a16c45f38ae11d960aec5ac8c83009a39b41d48cb3055a1614739486381da01bc0bf80b510c539ee5f3827104d631ec63e824d1cd3084463b4baf88820e425cec26904ee31f464780e5086e4032593c0dd04f607e402f8c71191a01140238fa70aea073c06e8067076631d4644813311251cc6070821a87a3109419283d0839f1d0406d81cf1916066c2d8843f01760a2480680670762182a0e7c1cf0e6122061d88ced1cd1073e3a081cf1bd51cc664787410e621a24640474198f232347db8faf18f91cc663f828705962e7473d453b803e35f2140c28118f601c413d8c7d0512323c0298263017202d406884290d923fdc3988f170bde16b43448c85191614ec27184fb18e62c9c179814e801f00340078bae8bd7323c217842d191632142518c891672128c1c08d0d17a21d042f5888115513fb664380df1fd32f9c7f3c21319193f9606e8c7d191a08241078c7918fe2e6c63b48618e9e1d2c79788609fc7037405d4fe182c605627efc18504d21cfa7eec07104de3cda7dec425084e10a46428c8b191e01ec7a58da91f7a31f27edc3351cc52c8663f82cf18f10cc61988b209faf10a464741cf838a073c15b4fd598ee3f4e1078c7c9fa3037463e8fcf841e32327e6c0d1089d3f1e1678c7e9f8b0e4c396483184e220c27e1c2cb18fd3f061d6806898130ff46044fbf89f63a727dec58b18f23ede1048c8c9f6732347d7c205023e31da7d6c4af1b2b1a246454d8b9b1636366c68d95099221ea7d5c8510b9e21da7bec46d1ef92d9e2638a6c94f729ec5b34fa9894a127c3184f6d9bae210266cc135027604f466c4f2d818e3db2425c84b13053a0625886309c03146c7404d199c0234641f98c869c030fd41f58c84822f04c408b4dad888237ac2c5802b0721364600f838a86ef01341bb4d8187d635942d68d6b8e9a2e141e84d6587d61412564c0cb159134262018d0c9a0317c47964c2f985236b46e98203189d30a6617820b040a30a2617cd93042230c25d3c9651c0113ce0d084f31e152e3e5c78ba71845309e2e78778984b03642088e2a97f31ecc5c44ba197422fe460182071a112fe6680820917f12ea65d48c2f1b2230945d48c2f1b22309a50cc561143130be5d4820f042208146174c25841230926a5c5d11ad617d43034ce58b96252265dc0dd00d113c63a4836e880b10142788d80946f144c28a8a36993711b46b2448588ca12e4242441f8bbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70c13f82f080c332340308c8f1f2631f408b811d191a01846478f9318fa018c0558ec901ed04766468061191e3e4c63e858b01ed018e0308c8f1f2631f42208c8d0b62070c05d828901ed018664685b1000a04742bd857d18f22d6c63d81cf190e218c214806318ee01140e28ec9005a02ac191832d066a01846418c8507263602031cfd1191a04742bd81cf190e15f463c8b5b18f616c40e1806107260eb46418d6b087240347e9406180c601846c841cf81be220208ecc8d023a02b42198439190e32140f98c7d039e0dfc39580691906106459a85751f4e0e5c50841cf823a10cc0f981cf087207d433f85dd0bb2176c2e8817d12fe2a7c5278aa5122a0c0c0ec85411a32159a0fac5e50c0907ce08e84331a45047664685b1000a2b8408e8c7d0412083c63c8c7718fe01140e2802d066e0ce415885850c6207ec32b82c8823b16c40e180dd201a3ecc63c4119800a3af208bc20f18ed008e0e1843f08a609ec0118115993e038463a80e5190e044663f82bb059e0b2c6388117190100d601a8ced18ea08340708c7c813f15242bb405581ca3aa2010c43b1d05003e27d8532800b01546388005004231e463f82bd1902003c1888c7c801f003c36a4021801e2f9c00282bb004e3eec229400f801e15ec00282bb00aa31c401381cf18ea060c0108c81057a31e404f81f707020ec41408c868043027c007802103860dfc7f28c8d017609f41438c7d01ef082463c409f80360192007c05518e2039c014800f07220e2c24b8111190e0ebc1d88be70c2a03dc051809f02263bec19d40f78052003c1c58111190e0ec45f38055191a31c401081c3022a322c0c880f7017a032405d8c7d04f637aa08ac111190e003c002805518e200840e1811518fa27ec0728c81201a0af463c41158052003c1c58111190e0ec47f44111801e01546388021022a04440c1818f18ea32045a38fe918f90446014800f0722044464584a300aa04545f3861510c6125c63881f501ce03dc5978c8505b239ea08ac029001e0e440888c8b094632241c58393092e015463881f501ce00840e783ad059a31d46468c8303063fcc0898c8f0dbe3e4c3aa8c7d095a1412088c8630052003c1c583930722125c02a8c7100a607d40c8842701ee2f9c0e782cd18ea21843c840f78052003c1c583930722125c02a8c7103ea039c07b811316463a540008f1481ef00a4007838b000a0aec02a811101ee31e2088c02703f5003e00282bb00aa31c40fa80e70036009c05c80ad084610fc21c843303fe322c6428c8718f206440398863057a320463f800f164603dc031831317ce04c463a40f798e20b34734400f8866321c431805518e2014c211843f191606440fa8439190a01cc39f86a9000a00a424b810b09320e3464483ab0766320c7768be6800b0154638805303ea039c0148005084610fc21c843319163214643819100e6218c3648f650eaa125c24c8c89001e0e341c983ab1aca320a007c005087e322c02a8c71084606442198c8710c607d421c8c8500e6014c3648755015a006c1bf806317ce3ffc6464005803604440028c87001e33fc5f3400f88a60014643802902220e2c1c48021038603dc0728ea917be17aa002c02902220e2c2bd838900aa31c40fa8863001e322c2518c8902322f9c7f381150c2a0e8c63e86dd1d2a047477786af18f2017400281f28233073c102813318e9003e431802902220e2c2bd838908f2125c02a8c7103ea039c5708191084e3d94037800f18e631e407c8584822304445f3811918f20474229cfe718f90cee1d783a90c2a32348158c8285b301540138ae10852109c6478c8b166216d41578fbf067603ea08ec027038603dc13d811c823339a4088c1110dbe1d541c98021039e0ec41d683b318ea321c6418c890a0a12b463e80f71f263f5a088c05518e204440c88183191631d40e78be70232045602a8c7101ce125c2518615022904660e185388223114c640805518e2039c01480210232044424b82cd07222f9c30a8131075e31d46468b4705b1114e02a8c7101ce00a40c7888f0222125c1c882cd17ce185409883af18ea321c6468fbd01ee0b661058c790b16182a166c1cf07663fbc63a40f780aa31c402981f501ce00a416c827f04f609f413c8c8f18f2320463d818f00e203dc79b8863190e114c1d78c8d0afa2bf477783b10dba2f9c30a82cc88a70e241c584970af6223c77e8afc85b3015463881f501ce00840e180bb0d063f8c05e80e1190e2f9c63a81310306044420d8e9500021abc7e7411d8f0e0b6464740f79e5e3dec08c87fd15f9015602a80f718fa09ec63c8fb31cd103de02a80b901ee03d4014802715c23edc63c8585072204740fd4267840e31e2114cc7908a6323202ac0551902099c63c8fb718fa0c4463f40558452110411480f701ea2b8434a805488a7070c104820b18fa3f8c5f34055805208a42d7822908a603cc639826718f200a407a80f70e0a163479080e7004e2b846458055190a2db41798c7b046e16dc31884b1175d0156639805505eb408c1f085190a01015602a85a10b720bd463d470595c216bc645842b190a2ebc5aa8e808b5f12bc5d7458d8452114c0798c730316099c63c805500de03dc07a81f50042070c5708147084602ec2c68c8b0b5e109464284af0d2a3d2a2d7c22901e631cc0c5806f03ea) (ReplayFast.packedGroup 6 0x1e5417e82190b563c6444b41f393fe07d444941d1821e0434329865503a229b45488d210a5207be79a86a683a32f4c08781cd03a207bc4bb85290d1e24fa0f7c653039a0744140810f0c9a07bc0f98d3083df2b3c319861f1da60cfc2b885c30faa0bfc0fc89f483a3043c0e6865309720a02087c65313e204343298a83039a193431c8309021e1e7c3e08eb70d1a361c2f28be30bb20ea4302410f8ca60734184810d1506297c38f8ded1bae17945e9897105fe327410c821d1e322a1a086c639021a1e7c2cd865e821b07340b186330ca618e438f875703de0b2c0e882a506120a7c25c846503ea2b3c5b186a71bae1e543ce810f021a14a42a085430e2a0b0413a82cf0cee1214769834702061b2c37f814d0446052c17e42cf993a3e5411183cd02950a7e0e681d10ca607bc165865312e207341848ded1bae179478141d18ca607340f782cb0eae0b3c4f88267127e119428d85030ca637b4567879d0eba073431c862113be219404781d10216280c24d85990a4a339c4eb84ff1c020f5c1ec829e859f194c4f886531bda2b3c0e682cf0a5227d2167c4650f3a1d7431c849b059b042c43242cb94be0b264f4887b03eb0c24152810b09822d8a0f7c71f039a194c0f781f514660a040e88a71058f27a4144c21d054a0c2417f82f68503297c5338dfd0c722b3c3ce875d1c2a21ea0fac1ef0e3e073431081f509720a246ac85090502277c1648d30850307d40f782891ab2142425c871f039a18e430f8621058e074414082c98f6e0c2409f8ae70d4d0b1e28589f5193a0c2410c821d1bae35542f28b2a851312e456781cd05fe07e44ef863913ea0744140cdef140507e63ce875d0c72385443241f583de07343298a3d03ea0bfc4f841f58e3e194c6ac850b14fa074454389f1043a32720f7c59b0b9a194c0f78a5f0a220d146f68af683df3ed43ce85cd0eae073431c826710f6076472b86190e2a18e408582c3061227a20e6c6530caa26d40fa8fb50f3e1df43ab81ef1382073449585cd04be26bc0fc82678972073a12fc6230c422f0c114c2b7067e3b920fcc655135207bc4e081f5039a24ac7da879d0eba391c3cf8653136a058c31c8623045207440fc4229935e119425c87670eae26ec704852916fe35642778bcd1d8611ac17f872e83f324ac2e68de91389073632a81ef138207d47da879f0ece1d5c32989b50c7208a44d784b9039e26a40e689c50686207c4d0833f1a7d073632a89af0bae07340fc8daf137507e62eb86550ca626d44d78465039a07e41dd42298c4208a419f8bc2845319540f789c103ea18e440f89c50c3a175c38841ef8c9a07bc148420f843a37ea102c4df091d07be0fa8fb50f3e1d5c32a8653136a187c3108cf7135207bc4d78361178507d632a864d0c3e07d42cd89c11e1a0a420fac6550ca626d430f89af09722b3c3cf875703de26a40fa81ff8b3627020fcc9bb1c120efc68541f58c9a07ce67b829083df119425c86330a22120c19f8345138215c42e185e10faa24ac17f899083a317540e6c6530c423d0c56e81530399073e23283450a22120a0e6cd830a71070e763811f0c19047600d8da282330f7455d411583c20ada088cd8914e503de316861f05b9018e1458b4480c3035c02480951cba3f22003c427018a0fc4274814b0dd63c8417286b9079e001c0424035833e2ff2011c0cf15a500362ea8446800b018c05680ab014e08a40118c75000a018c053806117ce070c0068c8104d22e7463e8c87022203da011c06301c2047463e4005800a018c05680ab014e08a4031806117ce045463b803500c22f9c21384291916323c2c58022822b071403180ab00c22f9c0fc845300c602ac0e187870b16323a002c00503ea31e4006cfc300c22f9c7668e72800b01845f38e7b001a31f400280f780c22f9c7c28e72801b00140308be7041a081c0068c77038a31e2006c063015601845f3820703ee31e2002cc8100c601845f3800503ea31e408a807100e631ec64281cd001a320c7808c7701ee00d664380e5006903de002807118f607340398c851e0231dc0308be701ee00d61068c7c801b04540068001057600d4638818f00c602f40308be7023a31f407280e1190e31d41cc813116ae017208ac2bb006a31c40c78063017a01845f380510e7e3cdc3768f2f022a03dc2294115806a31c40c7806300c22f9c00281c3058e31d43948c731fc23cb207bc06300c22f9c07080f6806b018c0308be70232073c0708c75006a04f40f940358e823f1c0e7811900c601845f3803518f2045432981d0806b018c0e780e118ea04642578c8b030e03946438427094e32240308be7074600d405e805103fe08141c089a1101607ba102c9c3104207be0f7873e83ff018c0e780e5190e04642538c89095e322c030857b157d0746031811901562b842558b6e806b018c0e7811900c22f9c57081f518f204543298035191212840e88fbb03ea2c8201ac11900c601845f381cf03ea31e408a86530d52038463a80e5190e02f4053800515c20e8c09e80351dda31dc6418f85038a0b5419841f580c239a20f9c4a71911073e0308be718fa099c00281c31f8e0482031c063023b01847f4406398fa018c64641179e9a3e1412f40f7822231d2031c5b100c22f9c0e180630416084463c8c7718fe40345cd8c81191e10fc6ca40638b62)) (q (ReplayFast.packedGroup 6 0x2cda606cf4d1b81285647184c71819214e4e884c710bd0b3e1678a1511c5191e32387791ea21c5c3e0852505820b0c34681eb021217944294a158a26143c50a41d583aa08d263fc04d1c8128ae2ca8a2a98fb0bf463dc8e70a2a283a239c493187211cc23881e103b600b263cc197024d095e0be804b04ad21a628f8af9091e11cc3d1c7a302f518fe31f84b910d1254e2e68ce491c3144c28888e0929b254c4a48267129931de28988e6929f2ae44a74c1f8b6a32da167c50b059d1d660a186b30eb20be22afc57d0abe307a3b6c2a50c821db263ac2ff16ad027e04c87e30092027a639c6db0c611e8e72f817c807700ec11f81bd01063f2c3d14c3998720ada638c2b70c5e2f0a631c2b70c5e123a589cb130639303e60782bd18a519ae175866a95e7145c5794c6189c6052a61cc62f0925305604a81749557061c0d74a2f9c9e2f0a106c20d186928b617f83011171165e2cb8aab0b3a28ba2cbc5970b2628b25fec04d0291248617f8301114d0a0e1418ad69177248418188ba95b3147c24a44d58c3e188426a8ad897e707140fd454d9b3224aa0e2c54d038a15ca5e6c3f10f151f3e5e687ce97cf2424294890297c301dc6624bcd994a05b40b28c9689f313e421d8e9e94f318d431b8a78977f03140678cae973b196c14f42c99c82124a14fc2c9053d10061ff8400971b141c291434d890200fc1a64b8182c6305223ec66f0c6211ee23e847b00592b863158ae096ff0b2441d4b7d8852113a5b6c23704b909b60df826d0445155e2eb8557045a16f25abc6331f712d5621e8f12969b11f407d48539d0a214a5a2c0791959105e0378416833f067c19449019202144c28888f696830c0c49c4b3583462cbe0cb831c96573f2415c4b2182ea05f428d8e0487b3200c28c83d91ca917866c28a2883cb17840f281dd0fe52966311862d0b1d258e4b18a590b9e26224b1c5cd0b96258a584c5cd0b96256a57ec1a11e150096473850f143d006600c802495f718f42ca865e95ef10f41ef4aed82662fca0f2c1e50ae12b9e10c8b3883cb2b040f285788e4b1c9417c4ae181f6154256eccfd1e1234ba139c4c7146509be139826f1b712b5e31186290c5e3892569c62d0c4618a431781d518c1200e07c815e8f0f0c2475d461583021e1a2dac5cb0c29038e07185b48d67142c40145ab8c8616aa168c18105a111ae01b846a87b30f643594abf8a1a2e02430c5d1199d009e0138860957b081c5a647e9875e1fa21e8c3eb07a12ae62f18eb4956314746fb44eb8e8613aa508c0bf19b5271614e8f44936b04bc793497982ca3c7a4a3c4cf15d91b1e2ee86c691cb145c55c48958ba23262447c19d1dc11eb606c8f8c8537189430e867b0c0a0ec42c78fd90cda19bc6948bcb002a2e341c085310e1a002c14d8feb0dd216b41d787070f5a1a1a440c5dd177d169e07485a690c70abc73348618036355a322c6451c29207e0978eac9017176c66847fd865a37723f4c4330f651f565f086fa8fa703542ff4795875223223c3c0c115791d9e0c48f6880c3094c0304741847a3daa397c1c70d251ca60cf8b2c8e470a142dc82308e0b0ebc46446eb865a3b8a268c64f09a2199236ec5dd0e211a96352862114411b563158bc28d9b19246b346b988161a02353c2a10bb23e0231cc363092118661528b7c898b143c0a184c48c2b14446a745eb8c6632fa22dc53f08b516d621b80628b670c0c3c9436786ce2f8a2d7c66f08de356c3f442db85b604822d5c5450fa5092e18180810a2a394412545998a920a442c6c35d177512de25b8a1710f612fc52f42c583e2042c162458b9af634cc0988c308b1336e41798dc68b0b0bac15986230cd1027e2e9809e8afb0a943ca4577807a0d247b08084823304643158f4281ef03dc2c745759d5e0c7a2a1c54302f9159e0c181ae8a87146c631453382723d5a282c13907890b4609b82d08a071fcc5dd44ef86ba3dd2258c3030602251a256c15902be068427f44ab94fe0e22250c0d5012d127621085192046106224dc42b0a5911ae1ce8f1d1e6633b2229c1391eae3be41e2444781d61b321eec04902f50bde2d9872305ed0f5e2ee8bc0879b2b047ac43bb8cfe38b457d82b6872311f423d8e60871b39547528630868f173c2e589788687009c00d81e88677011403243238602206a17ec51d0f2d0bc62e88e7519310b763368b0885b3177455840c38bea030a16ac5f11a510b3e28988e4859330e416484c714bd0b3644a8a6e859701ec21d8b40859330e454442bf832a3b5a14fc8991bda21ea140c29d063509d66358c6f0d12314a0fcc36d1c3907ce1b084910c562eea0e8c5e10aed07362f28f18821b0434329864d0c42073428f8621091e0eac5e141cd8a3e0812087c6cf020904360e6810f05920734087863909721194567879d1c8e1d740868ebb09360c24166410d821e12e4567879d0eba188432a8653039a074432685250d163804094810d061207cc2c481f9057a12720fcc4db10ca042c69b41f38a4a043434481cd0612194c0e8868b0caa18847008129021e12e432684db10ca042c6a4410d83a2146c3108501027e13fc08784b9159e1e7438a81cd021a07cc30f8dd70bca07e413a81eb059a0afa13acdc106f60dfc67b89df07c214442e98cf31da507e625c8dd70bca2b3c3cf871f08ca18cc31c82a503ea) (ReplayFast.packedGroup 6 0x272a084c1090db2042431c87790f821954320881b096a18cc3d782a506120be47a7864717cd1f0608486390ef21b64320881b0f3320ec26388f88ef3358c48e46d98caa0bfc2cd88b28c732f1c2cd88c68213266c08442478b3625f2084c109048e00bc4ce842112ba07fc3208bc70c661de440d87c1096a1b641a182b115f21e6418f8e990d6a2f2c00a84b515f218cc2d8815f0c72326c42f885309822cdc4324799860a1a342f2860b0aba117c3ca84948213091c18d832103322f1c0844247805e267421081ff048e1b664ae8923005d092e4f884c110c9091e14681d712ba18cc3d787990db2091c4c582f9166e25da123c6330496091c4ef821d0b36295a4cec94b13370c0c180898b8b3625024a5c02f1296257469485e5129225424b6c2a9056d25466eb8bc70b363cd24a5c1ff0c8200bc40d894987021c220ffcbc703fd248e2d882b70c5e0dec31d8e5510360d8c6bb4921978e166c4c944218bb611643f08d29156614741ad8161054217dc81a8421003e0242460c55d063618340718320917b25b44b485c914ed1a1634289a50a2a2302342c5130a2222fa31fcbc70b3624b22cfc16116163a721dec3bd0702136a017c59f005e1a122bec5cf0b8e262a23ec6331d6e2ae43cf4367943a096a017cbc70cb6167c1b38bd3005d0fee06a825c86db147c6f38c631c32123a1b3c47d0afa2f8c1b685b11b56077c72085d91daa39542cf8367117a075c19f865b0522151c5e383fb18f61904491881b124218fa491c4b50bc2194c43143fb8cb60a4431983fa917b22f44a485c712a122f62e485cf14250fee4d18923117a266c2e4824b07f60a3450b40d981b2097249ac0d9147513ae275831e919b242c28688f08dd3143c522463f926a248418188cc8b67177c75a447d8afa36ac5f185d9178e18cc2cf85b308fa26744ec894b1436274444282a5061208745a886e9156916ce5e9857c88fb36345e3857d0bb236ac0ef863f0b3e2f8c19f865b052211f45b1861d0d0214244cf85e50b663b4c4e98dd68b67268c49185c90b65267e624860488fb2f1c2be85d91b56077c31f8be313b201342a385b10ca60e141c38c7708fa398481184790c621b8c16f82090ded18fe7c28f7f03ed16ce319899d1246267c45e85130c7e16ca63bc5b1070a3952244c56d09112ebe4b3850b12ed0d5e1ab8fa096c7151c1968d7e9677341c1f34ae1949e14445374ab98ef23e746ce45718b621fcc5608570950717cc5bb4a61945214442ca8a4e94572ebc3024a298b2a29ba513cc19144b2d7441d4a2385be0de250fc0911f923a3a479c8b50b9e23ca244c4890c61287651d825c942f11141bc4a15860a0c446b98dd68eff1dfc3024a0f893a34ec20c49d99d8e1cac1bc49d7961a221e2d88f0305b2038c140487f88ba115405d447788ee2a0a43bc83d10ee020442844b989722984260887e8973131c25c888693ab144447949cf8056007c0f449a18a2a28d24a6c59b1299254e6b78a90929f1444536494d8b2a2a7a0a9c1b50a36054c0bb48eb8b2a0b32474c59b0b3e28aa186c30d05ce0a02473c2a10c19238e2d88eaf1efe02ea470c0a91bb5229e2e885f10c0921f60db817690c718c433e848e90bf166c54147218b1e18ac39048538b362a423b6c59b1ab918e6315863915c11c861d783a909211c6622b845f01751c26384859b14d91c262cd8d208d6709d41098ce88cab166c46c46178b3627fa2bec59f0b36288a2aec67f0c0d12ae21984aa88ef130425c887c87a718ac2c740f78caa09f413f80f685cb17946eb42cf90c63a6a136c4770aa506fe0958d50823300bc514410d8332042676781b8805f043431989a1005e04244eb8301144606fc33783d705f2046463e87ae837f287c180863302862cdc2e585c5141e1c6417e41198b863ad44a94109821a239a017c9a1021a00bc50a88531446361c0df8a17054a0c2425a86410c66046450f826d0e2e1e7c3e082c30582343c75d868d021207ac51285250bca3a141c38b3b1ce109b66408adb129e172c5074119860218cc2338143166e3e5439087a10eda15747da402f934219040868acf0f3e1e7438f871502320b3c18482a50d1e0c046eb82c11f2a327409f8143144600bc0dfcc77142d00be0df821903d610bc32083231902172c2e2826d10621c242bd82e507a62c1c01742cf821a268408c8acf0f3e1d5c4ec89d10a26121c1678934890f0c0c6ac42cf8a26217c07f86b3090e27541a28ab9139d0466567879f11d223341848dd70bca3c0c471871f1242229c7ca8c9d043a356409f821911d60b3c08c88e08abf119c2af44638cda2c12086c10d08c612d44d089d70a3e2ba450e44638a3e0b744d089d714460a94567879d0e2a18ec18482c103d6375c2f2879f0efa18cc51385410bce15f451285c50c2e075c52c82b6821b362c4d089d70612375c2f282a516c604243478525159e1e7c2708a2308c619fc28d8521187e3a1473a85bb0219118e27083091bae0a945b181090d1e1494567879f129a0b74086c6410c66289c2a085e70afa2894231810d0965253661f866f1299287643981f5143925363ab8b050d02176c7628c81129a252a640c2ff1ab130fe50f852914391eae23a8b0f187e138418587ab070a2c1a38ec66f1d610be61848e470e3a3aec29282f9027e314259bc1430a1e))) (q (q (ReplayFast.packedGroup 6 0x23be287850d11dd2546462850f1375253e538851114a1157e3ab855e929b210c61845a58f4e169464e494b94da142c548494993d2307c4ef49458b8e24da0fccde703f230e24a1c51112b524c61ab8e6111c51c2638482b4925f11bc7068c509247240c2878a7c822b078c1b081148a07172c528402b805600a42a585028cc7172433149218a8e326a45bca2f0fae0d6445b491d83e216aa48bc2b917fa28ba47dc1d9126d23ce56b82b691d717242e3892491d3033c0df43cd824e2c6c0548197182907464f28944822b20541e681d10c5a0452384c62f0e1103de13d80f68b2f23a42cb48e781a22df23a0c0bf0e8106c606781b091c70d5c56a48a191422fa21bdc7d706f50db63eb836c91b7147c63140278052009a1abc54b06ad23463198a78919b11c455848c7884a3602414c18d1e75169e01985a68937061c24d44478276111a276c0cd1fbd008e0c38022800f063400344bb8a1a13b225cc4b9097506c60c381b0879b20a41e648b797620ae2455c8ab06022d02455c8d105fe22aa459c8b306060bfc46e48b58602228a459c945060222da450c7d71c59224e41984c111a51db6317876c90cf0a7c714485f822a347a429c7d7104f31c412382b68aa704b46a344758cde2d8423a85528eff075c6b485688edb2ac438447219aaa29c2384c3691ca91ba610e89e88db30c2430c46d5922e145452846b3805e17aa2bec02f16d5131616b8f9888bf117c46c83031281117e17f830111650dfe42882ff10cd0d8e0ef896c84a7094c58b4351824e3d04597429b88d214a426241f3919a145437441dd83e628dc4ea41c393561454463411786022cda017c02f0b6204240ee81170a3e11cc1b183511c3a076c70d83b505b1045e08482d9005e042408b845f08ae070a14bc4cf15d5045e08482d903ba042401785b1022e147c1d48472822f0424017845f08b207742ee8bc706fe0a5c30083810536123408a8093022e1c841d7899f0c421242246c62f0c462dbc52c437f88be11642ee83671e9a2b4c08a809304c2076c75187210ca615741bf861f0e410dfe1d7858f189212320f2c45905b1077608482d903ba042401784571e0608844e281e312990776017837f02120b640848bd303ba1774017845f053a275c4a4882683bb00bc0ee845f05b204220eec109005e077422b82d883bb042401781dd0afa04243848f030bca25420eec5b103ca006c0ee85dd053a3c0c16c8459012618fe7b9825c8afb04242be8bd3038515f6429894c838716c40e18f028ae3117c47344ff995622846538d4c893b0c6c18e81b51d5d07fe2ec845909de0d742c687e11f92152c24e41618db207fa084c02f02c213fc08481519e1a0d8436a410989fe0584084863b005e16c42be85f71b7623ac53086a7012a366c40d863f02a217942ca8dd7061228020a8c5b10bb217dc6dd8b6503be15c40148bb10c0a181c22b831702a23aba31fcbc70b2a265417f892e8c2f216426389ae8bf7337454945f78c5a0aa415585028afb13fc0b087dd005d14e64a78a4c83ff268447d41f3946e23f20e1c5fb1d2602d429c4161838604240178161096a07cc4a6416189fe00bc0e18f0d0c4a042431d816115ea14240ff85950a5f14bc45a8301128514be18182ff11b505862ed84590efe05820ffcb830b2a07fa23ec97d0b922a82220c049143d0e465b388928387070c08488ea8387042427f85d9038618142208d2a83ff23cc2be847d14b5070e017845703fe13fc2ec81090bee070c34085230d4e346c2d88a150a720e4419f8c09076a14bc5148ed30b2a2a12297c4750a5e141c1f38e6e8a7306e42ba43918b6236945dd81e70562152c5608d110721070e2ec8625078e2eec1a981c30a7117de2ec824103ce077c77585708a731894337870717760f941da8a2289ff04244a642338056007c79241ff821200bc2ed84590fc2181469585e5087a2544277835d1f921062084cbc7005e042411985b103fe12d42cf877907a72b645a9886886f728bc15a824786c60d4472a41ff8c761db401782331dfe25741bd8247103607fc6cf4247848e0bfc30b437b95f2099e1d58af283ff07fc3208eb70f3e1c7c3ce82f9193a2a5410e8246846708cc6d5802f17c60d4c0848cf704ce16c46d080271cc108ce1198949005d0a1e4d48511135d08ce017837f0cb62f1c01781090466099c42984db0b621de46d081530a123abc05d85390bf2182c1e9828706f6398c35943d39a1a0f4a119c5b1178e04243bc82670a1200bc32d85db1a521f842fb8eaf036a1a041c084db0e0e017c1198f3884cf1db4084802f178e16c43bc82670bb20dfc5f18dab11c60d4c5a981b502a305447304267805e25241238853129618fc3208eb70f3e1d5c3b682ff13be27c44f4826713fd0f4e27f862107a5214e1c0802e904f238c50a87c1836a0c7a31fc63f05fe24823bcc0ab015202b40db830f0ae91db62ed8109005e34a43f085f71cba1db4188837b1d491db631482b3023e0702210c8c50a2a26a2084c02f02121de477f84210ed91de608486558caa346a36cc5130a2223c232ac5db1d6a25ba084c109005e3bfc67b85b11b562f8c1b2835306fe0f842ec86a711c6077c1c08e550ae2196c02f839109b60a7c29187070d010e461c881571d12141a323c82710a918e631c892d0b8a24c231cc5c90b9a) (ReplayFast.packedGroup 6 0xbf41aa8709162a3a9c0f489a2841f19ac10742758a3e14841b7420f8082056c107829104ea236c3b4848e84eb056c14880411b0e0dbc3838796841f01040ad851f0a420a441b741d58aba0c84071831a808301040ad84df05d628bc26c4041978e0a9c0ad866b008228bc6c387070d02275c14880af023226542ed820e8083056c153866b05220b9c0208ad91b0e1c1c58289cf0232191c4948d7d0712139c2c3843f073e0c4413a404185ce056c153866b05220b746388d870e0e1a045828119056e18bc31182a903aa0b7c6c3804109563eec30542df8bb63dc446485fd01561232020c0411b5a12aa153c15b0a3e13640ad82a70cd60a42153c2a713ae0b7c33f89cf09b90a9e33582df02b6147c25b85210a3619f433f87c705620a9c26e87f9066e1a5216fc2b90b0a056c28f84b70a42146c3e382a70f9e0adc39687f91b5a0aa444a8ea30b3a12aa153c597142e12fa107c7791191056e10782a705d6056c26f899c82b70a9c17584df0a7621dc026820f02b6123c313847105fa2bd41b9415b854e21dc1078af90a760bac173867f0a3a056c1ac84dc82b70b7c5fd8df3024a3c0c16c85e5086e1eb44f387b302b630648148b5d060a3db243bc20f054e0bac26f882b10ee123a0fbc1f7046d21de29d867f065a137241bcf09182114ee15382eb041e137c5ca853b09291fe633f855d0c0a0a644f386828f9f14c426f8c3f097e36d41088c6a8f5317c444a8c0d16711da63138471009a0bf41b947438ed200543a18ed114751e065ae88408ed70c0c2f546479c6a20dc63642038f9e080c27f45e198220af461b42a793420a9a2c3cd7d0c150a9e15c820f061e137c16f870705fa275c153804d1be60d6473b8bc7015d0a9e107830f09be0a9a29dc67f09bb24a46be8604861f0c3c33342df85be178225fc5e1187e14c471d433b932a046216fcd85097d0a9e7278490848331645f783f518cd04d66e781351a65083e10782338676019c1af80ab01520a8406d8b88841f083c16e82330a761572119c241054e083c648835f0ba20a741198605114e2cfa119c96d1f76361c26e82328483083c16e85d10482157430685f11ee10906107829d05320b7c17382eb0562090476585d10c0a361c26e8b3d1e3208ca16fc20f05be14ee2f88b3e85bf083c2e8824d141a16f2120c2df167d08ee142822e841f083c12088430d8e25b41af89a100ce0bac15b80a90542036c26e8d87065208d418f8b5d04760c1441788b9114622b445281090c8219743d486188483083c1af896d0a7607dc5d4820f06be25b429d859d03ee0c5c2c385d9048107de50981f68b3b27147b98f028a77083c1af896d046e0a9c6c384dd110208d42ce853a8b0f083c153835f0b0d167610785d91b56385c2bc458792da08d46c384dd0a7712ac08c44e79c6a38c41d28c5884671c1c30089a7146e10cc1c78a59046512ae5d9859d0212282c5568989113e087402d8c3a854f0bac3b58666846f3eec594831e841b08345db8c2b040e369a106cdc3041a365a107c33b041e08dc15382b1062e161c107823709b219ac6c38707054e12ac1588233925210cc1c78be3046512ae026837515ea139c20589e6854f083c11b82a70bb20ad415481e9003e12aa153c2a7046e181429d8d7d167e0cb45f1453b856a0aa429d81e8854f083c26c866b09ce02d40cc831b0c02361c38382b5054e12347b84237841e0a7416c81db03c2221c17584dd1b0e1c1c11b8b0489573a641c442378ff2284c11b87f6861f188c15a420f841e0bac15884dd1b0e12ac323830f0b0f0de430582331af90c3e7b884ab063e083c17584dd1b0e191c38382b1178e0c3c57a8780861f13746c387070aba0a2c18780a90b0e1e0611989288c8f0c7c38382d903b607842ee8b0515fe09742088d128c072bfc187825d0822279a255c20f05d6361c26e8bc7053a0c447e484ab0036007c02681e7024a046460c872d1afa24a41c48419016e10fc13a815913962d7443b8647108220fc6fc882e8957083c1758d8709ba2f1c2558c19024a049c01480b7071112ae255820f053a0bac26e8d87178e180c52b85d9167e1812301c4ab041e0ac430185d905be1812301c20f053a3f241758d8709ba0ac41198343071202dc0ac8a248957083c14e82eb09ba361c38382b10c02180c255899f1252187c5dd823285073714707420f93b22c343c08321063a0ad47e48283033e188c33384dd1b0e2d74420883f106620bc084820e94af0dd42cb8a170231161e2ec8be306f22bd42058e4a85bf1cb46be858705be29fa514ca29186928de205836e945337641cc8de09447364c65a823f1b71287e1ff8d1086eb37c41ba4a1d9f0a3b3418d4a179c6a31b41cc8f711c7120e62d68e3c906f0e644948e38906b0c8c181884486832d74755883510720d0441b4a13815602d40dc49d99d820d424eacc3b18de16b462f49d3818e06ca4e8c04d0571272e4e58399074a33324e5ccd5073e332a3e3c2e70f8d26564ca89cb074a0e5c62349cb989e0e647104529951614a454e470986aa1c2225fc899097e2a224d1c2e70f8e38724d0c33b0571267619d8ac5056e18bc248499b8216271a05cc0b91ebd1d661808758932b389c625839f1c3d262e0858d329213143428a890892df25bc28a850d115d25be454850f12b123664f0851511b1)) (q (ReplayFast.packedGroup 6 0xc5c6c5805b1e7a0c2c01d405b81b201045e882eb1b1600343e382b705ce18bc3118b9f00960cb404c827b0232013c7488a59056e0aa4188831700d613cc01d404f881a1ae2006c0d9013200341ab85b3156e3dd47d08fc90a8e3a745718418801b026414e800d01b20bac171400d85d60b9c1418041009e2bac04c82e71f0a3f2406c8311062e0bac200800d0616093408c86011b1605145ae805a801b026406c84010082013c57589cf06860b9c7c28fc906220c5c175843315c63a5c032800d01b2026418b82eb0bb634040848eb51b16057c60c8780801b2bac3008d8b001a30646a38e2f1bc6059c15e885a80cb09e411885f10019013e06c809906220c5c3e382eb05ce010457582b712da18bc15581191a2a07e421984010352013c03283d90b2e18046c58d1d19ae36dc6c78e231bf6059c11341a9882605e6208868082cf38dc41c8dfa82b72bc40f1862d1dbd03660ad816701b20bac0bc856f0d02122c270417999be03620b3c0d902b61f1c02082df0562079c0ef826d094a3ea453f856b15c62e4430240d982b602640d4836f09161a0406c82551be5036604c829d0132056c0d4836f056e188c1888041094e200468a87e30c5a0b9c18b8237091611b45fd84b505d60b740358d0d0b1e12b42cb80d902ce20f4417883f0cc6210206cc0d9026230b40bc823f187906a604c829d01320b9c16f8f85056201040ad82410f8e0d0c4e784a5093e129c2518fa9039606a45c885590ba218120d4c311062e34041c386951a1a3abc30281a90cfe12b216fc099053a0b7a13dc27b16dd0b7e120815b01320a8404b8041093e0b7c58382eb0f8e138415b804f092618b41548d151caa19fc11283831a550b7e04c83110f8e01041c38815009e0192120c0990f8e269c30087f882b71f1c020815b04820b7c19882b103ce077c2b7833384da14d4302433199be056a16fc24102b602643e38041134e19fc5b282b103ce077c1368e6c8483090402087c702b6369415881df03ce09b42ec8bbb0c0a152c5c8415b8132056c16f829d1be5056e04c8311062e1f1c17582e7056e0aa408c8237040e0dbc5cf8af90096200c198815b00772d7414e8d150076016e02d883a82b7059c0ad433181ca1e52103c119040e07e216fc24105ce0bac141c1f90231090604c820781ca2322101c8f111ea22a447b8df9117d059e1018bbc8077305c6298c6717de30ec6158c21177e059c01d4145977a05140adc83b099224620a2c9d505050266173815b013203bc0a28313001700541df800a828b1bdc18f8ecd04121b8a04cc09902b61f1c1758041048205140f381df03c62f3c3628a1309c20de443f840b0b52065c7428fa0828b0904189809902b61f1c17582e70082125c2ed860d0d020bf45098e9908ba102c1ff84e11b163b2c2d48e7d17c204640a28331073e381c1038dd8828b31b47098e2f1bc638dc71d8d471aea03242158144848302640ad82b10f8e010412085df126211e416f43319886082461a42df85be0c7a120c241063d04c60988adc82f331546088c0317e2308c2f08178826304dc0988ce084830264175824105c70bf4270424182b6026415887c70082090423c83430bc60b7e306860708ba115414581411f1602ea120c2eb013201045e88d8b0bb618343408eb508220902141cc01182e30d461d8bef05c6314a120cee702be289a0fcc2df041e0e9c1cd83a118ad03660028f09192902660ad82eb05ce026406c8e990f660de474c87b31426362c27082d904810366175809909c2362c06c815b05ce07e46498b8706e507e6175809909c2362c383815b05621f1c02081f903ce077c136c54704d907e6175809909c2362c38380d902b60b9c0fc831f03b60b6478185dd160a17e430141f99a4a0d0c1b78d8b09c20c7c7668ee718322d241a0409981323a643d9837903f2056c04c8e990f66036402082d91bea19fc69541f982b6026474c87b300820ac416c846d1d320c4c1c28ea512421ecc6f981f88133056c02082b10506078c0f3809909d6248406c8b86850703640ad804105060cc42ee884c866337d433f884c8507010423680d902b60ac43e382e70ca60ccc1418bfb1be62004026848b066211d43a14283808211b417384930cfe0c7c7688e4a84830dbc76583130686128435a8241023228a4103828286671244431804d0665090661a82411802303c45f885501fe269206cc2eb01b2362c270815b05ce0eec0f3880d156d0eee1ac8c9306e7165c6f18c6d040e384a1acc54f0f5109b6660826d00590366020815b05620d6406c85d31daa2c1c5c88ade81b30b9c0ad804105620d6433687c706e6187c1dd885f08e6175c2ae8e4b0c1a16dc06c43bb8aaa187c1a18df50b5e19fc2ae8e4b0c1a10dc05481210a6e3df21b9c15b05ce0dcc2eb8d4b10c2392c30680a917f10dce6f989cf15e6352c43083df167a08921acc66d0a9e326a16fc20f05be0e741ca8c6885bf316c1d18e3283f32c9c24941f7877607e20adc2b705ce0aa40fb8ba880cb194c1c2855107190106020815b00ca019c421801b036e0374590831e803309d41b780191002236c63f848e841f139c1078397073231b2107cc67073e38e2020c15b041e137c1758041116e36ca020c04102b6083c26f84d904ea0bac3eb82b90e120ad46f9862916090a9e28f81770fae) (q (ReplayFast.packedGroup 6 0x86459c895e82c33ed43ce863b08be05845ab895d039e070c49685cf1355070e18481d082c307cc46c816105f2070a0e8cfb50f3a1c543cf871f16062f74217863b0b4236641528c9d058208640f68b391062173c52a41cf93c2173c4a0416786623664297411983a227944a240d982ce0f740f782b7021223444b189010f6a1d6c101862d054618bc08488d112c624043da875b0cf21c9c3518e1101b20c6c18b8309193a3e547a887bd058607e410c813f0a4a17942958501053e19fc0e785bd0231080e46f89ef13e614f443541ef87ba059c4b1810903de18d455141ef9ac21ebc50280d905f2271a0b3c2b707ba07bc0b382370c760a0414d82030ebe350442442038406346c40d42038b3622ac60f820285bf0a6c0174237853625720b3c2a302ce0a0416f81dd0d0a34d46cc81d9046d0b7e31d82df11560c8419842df90362d5c2c884b88503117c0b084771705059e31d8167053e2c2414042c59b322492140c9c11f563adc3ce87150ce60b7c07f82c483df0adc1ee800d0c5e091c31d8c3909222bcc28484b503de0ffc198845f1d6e1e743ae83d91d6e0a043cf43ff8a122d5c40d859b1c1507be2e18bc11612382c584895303dd0f7615b85f700190f6e0c887d4864314bc2b18d351b320d1447d431b9106299436c89b08537153c59c8d4b063509e670189de81b30c8406c891f1222232c48388f70c6a0c2453140d99c22036431a87af0e2a09e44dc829b137d09e61528309166e09e416140d981b2273454e85290c1e0c240a1872487b30f644498303108a130449d43d98cee0f6441a8303127a191449d43d99066234c32288d486d719b463943558a3e0adc1aa8343037305543d1804903710da64c085c512f90aae155898282ab0f746d1411d8a36055408e42058a3e08141b487a306d602a4726887c86d702545a9836a8777261417f8a0684a7012412943879942212a1c2c37313810e0e5378c1f149d0dd6320894886e726bc60f89a886d701246384369868620521b1c88f0261081600688a10a3e0db4267820486ab228445b836d17d20ac424443419a2e2972119c23316ad0cee2638864866719041528b68866322ec17f88b4864707c44fc43218642244428688f6864314542878a4a8407080c1818301126d0c766ff82b104190c6e1178b3d12d90a066408280862f26e4465853d10b90bf60fd8c931e1d0bd617a883a858b246c48282c510790bd6260890285c71c6466142df9d6e1e7c3ab848505be25cc4ab859b0b690b7e2e685cf147d0af62e98bf28557213c2608970854f14643cb42a19d5e157214ccab7005d0a0e54384c1112d0a0649f8323116108160ef81e7059239041b0820484f7146c1c087aa84f32a04085889082af055c5a642758c6a1f7a136c5bd0b7e15541ef425790f233d460d812d1a4d095626d88668483030c2de423f8c22043211bc8a50a2624e2119c63d0c82270a118c51113d1089e31984c708ce2f5a076c0ed1051083e1a38a44840f176c22c835b1e6107e6505889f139a18645454131826220dc60141e382ae03ea0dcc7a3012a02a472641a98cde2e8a0b3c1670b9617344aa416792d2173c51a4145900a1f9208cc9f3151e25d208bc5010a0e19fc50f8d3b05e9043631a856480cb18b472a806387b62aea02dca0905fe261a020c8fd060625aa00cc4c1147900361198bc7001a3c4400c800d00822c1414e8b0d050205cc3fb81b51e51013e15c81e11ced010600c800d0082013c0328290809f02bc00c800d009e0c6c19081b70172018c3038bab0c15013e00682b5001a0064057804f139e3954024810d016e188c317834300b60104090838700ca138476e410d9d5e00d424e405b8032003448b404f801a0ae200cc00d038200340208065178e006400685db0f2e013c02d88c0821328b425888de81b3247c54e8a0b022e273202dcb71015d013e00c800d053a02bc0278b0705720ad47e4805b08322b8c1ab89ce809f0a74057829901b200340208653070e3abc59a82b5009e18bc18e84e1168612ca06cc2fd003102666ea8dc70d12374200cc019001a0104032c64f0ccd00665e38018809f069c2708f3c80330064006804f053a02bc15a862d00b62eec006833a80b727445cf404f80320a844f381b90032279c0068b1280332f1c006831b021a0c8200ac1810306107434b8686801b013c00c800d05d6010402d84e10c4e2f0c1aa83690c4a18743e382eb05220a9c1898317002a202c1c6405b9d72362c383404f80320b9c337866d1d3a005405c8ed108c20c4434f4019801a3ac400682eb0522006418b800d009e09d412b8680809f0104006804f05d6138400c82e7040d00ee68e855318d90066006801905d60a4200cc00d007609d41b78bfb008200643e382e7160a0b746d8805b063e397c2518d0d11c9016e189817d0ef22d4a01dc00d00760bac02084e1009f11b45e1403b801a0bac17380411d7200ec6c5820f023100ee464800d0f8e0b9c3bc400d81320c440068f5d002900363e3804101b20034027803b1262177c1b5836305560cca01dc0d905d600ec02d85e31566138202dc0d9001a016c02682fd06e9016e01d80d90f8e0bac270876d056d00ee06c800d009e0b6400680d9008200ec0268bd106e900ee00687c7056e01041738b9f00960bac08c82a901b22f4404c804f0622) (ReplayFast.packedGroup 6 0x9360e3822f049a22142fa82af8ba2181a12ec35d0521095e2ee829d04ba271466185bf080624d2109c42507d61e6a092c125024e006c054805e8413306466c8209103e04e4602420999b22bb45fb413181520ca2095c25702622e845c78213041204ac603425f8c42097a0a2c14510590aa61fd83668503195c14042a78122006c02488e283ff0d743ee8ab706fa07fa13ac33f04e90a8e2e880c30c090a0615782e084bf18ac31782ce84b3250c4b34241921223bc52142058ba209020e1c0c305c50236290808d199103662cd800d0082196c06c84b503861f5c28f885315f205742478869040a189c12c41c381b2070c03e81d70502172c69a82a28387003413c861703f21e9a06cc00d008203641bd851f10a60b740eb863b0cba1e7c3be8bd502ba140c0eb82b10a3e1f5c2b4877f04be0cfc313846f08e60d520aec5db06b62f9206cc04102ba01f40eb80d905ba146c178863b0cba1e7c3be82a70386172c51986350552157c1ba42a9948e36644ee42a796220e0a06cc04102ba01f40eb863b0cba1e7c3be875717aa0364538415d8a421e5c30d877902ba03ba06cc0d914a10a8e32d800d053e0e04166428986b62b62140c27310e909e619d89e8847f31040bb41c38c760dca020c59b038601040f2c1e50019086679587a68387070c7da879f0e3e010431a855b03de086413c823f15b6121c1b442799f6a1e7c7cd8487127d086602081ef03863ed43cf871f0c76086411f8c81116108fe38782790512254210cc8dd1a8222920fcc5e51a51070e0068041047e3ed43d2878508b20b540e18cc30bca0a0418081f904310a0631d89150a7e3d542c041c3847e010433685d51566003416a8fb505020c0c15181c312cd0a8e7da804103de08fc00682d505020c0c142c30112790a063cf877d1162328448a427992ee143c458423f8cda3ed43d287850f3e01040f78797001a142428e84591ab20b5411f8cc30bca09e43d381f983f2280213cc617135e3ed43cf875713762f6446280ff10b108fe02081ef0cda1e5c28e896712ee070e31d88b119a6213a020c1c300fa0a040e18237008108ce5c58058808301044d48a4f1b32277a0e1c59b008208fc03e81d70ab6257413c8233038509e603e81d719721b5211fc29b00822c2403e81d71a6a293a020c59b008208fc13c4281853a17740ed82d91e0624d431f4279853a177403e81db0b96075c31d8d351866150455282d91e0624d42fc8b6c847f08dc2e5807d03ae34d448a880f140108de2f88f028083010403e85cb03ae18ec61985410daa22cc2f5404185ba14242e8807d03ae172c7da85eb1a6a1e7c3be8569068a01045e082f10a5d010614d8040846701f40eb863b0466395c181854112c108ce31d88f51a8222a210cc8c5060226420fcc59308b507d628b892e83df19bc15340638aaa018a0e8c4d51441073e0678bc481670c94463407d839e166c0e780b300fa3c0c4e2828511e501f6059829d0bba0d7c0f7807d0c0e17944ef87a7135101f61af866d0dba074441583d7001a1b1c16e829d0bba3ed43d287850f3e1d1c31d85cb00fa17942f887c30922133c2fd853f0afd07be14e85dd0c0e1b1c4e2822b05ba17942f985b90f862c0c2928305205203545f082b70c5e05cc5c6407d8a1201f4304844507f20adc1df862d0b75073e0598cdf03ea00340e78853072207bc01741cf978e073c05941f586be337c526800d03ea214c0598cdf138a08647da89ff03f2203c48941f98f3e1c7c33a89c1193a27fa0fac0b3039e02cc66f839103de0adc36385dd0c520aa4572888083df1774363866d15ca0ae450a9028839f1b1c1f789c51e9a0a745d441c3847e2d5a06cc511068a184c60f40b386be036416f800d03f202ca076c5d117820bc2059c0af01b2070c0e780ed14663ed43cf877d039e02cc2e6863b1a82076438581ef0cee253c1fb8ae7049107be7da879f039e18ec6a081ef190227b42e881a905e107be0ec800d1a36121c3cc88ff114e0ebc6db40ed9f6a1e7c3be80b30e3e0d140f78163046608dc143850b10ea277c3d3868f03ea1edc1848333085e03b211bcfb50f3e32044ef4233898e21d20e7c9670cb6212c31d8c1f12b5070e0e78cdf0a7208cc4d581c30bd60bfc4f0423399be173c11b85ea839f337c4be41c38cea25740e181ce83f302bc41381ee81b307e432d800d015e209c06c41f983f200bc33685d10d02142466f859b0b2a261452a8a751136173c26383bb170507e67da879f0efa337c32d81f907220e1c16641f99f6a1e7c0fc82330efa09e44b589eb15c2320213ccca1124e366449c42339f6a1e7c2da877d04662b844af8c8113c508ce65082c5126d07e666f85390c7607e411983bb040608de17f89fe840724b46cc894083f33ed43ce871519be3cd40e783850d9a2a7a0f7c65b01b107b62e785ea83bb15242e985c115063c620e8c29d0d8e271411585ff0fa602a45c441619b4a0d7c057800d06ca0d4c70e40d981b20f740b0859b0b2a00340b3c381153d0586006816103a207741c0816683bb3ed43cf877d001a0e042978ca1127d07460b08fb50f3e1c7c31d81d116ae09e4210863b16ae14247da879f0e3e1df41848f95193a36645ee813f09ca08642928b0f11da25bc6a080b3067e328c0ee8b3914d107464ae85cb0b9a24dc4928c9d1b32))))) (q (q (q (ReplayFast.packedGroup 6 0x8f46c98db9039208ba000c0df1b9a125c0008dc901ba04cc6188f870d523bcc25184af1b9e34cc0018dc71f12340a099c0dd092e02f406980db196a35ec2578d3303060c6c68140dd81ba036c6bd84a3095e373c0998d3281bb30c425184af0269000624b80df1b9a000405184251b9632a42578dcf1a6604f406e8c31026a06da06ec0dd01b60c620dbc0ad0156029c0db8d7b16862e9a0dbcc31033e1aa43578ef30de61e343b3869d01ce2e046af419f98620c845088cb501ae2e9a09ec4af1a6632a46e780bd036e30c409a819f000635ec79786f117b5000600084a31b9d000600081b7186208c409e41b78046029c023832d055a3b4209ec001004630c409e8d3305a63b4209ec0df1b9a000c19986de8007067c6bd8183092e0c8405e878d000604f20cfc49700460c8405680a901561be465a8a110d523bcc17b8d330ece357c0db819e85ef008c16980f51585000605680ab014e371c0008cb505ee35ec06d8b431b7e09a42518dcf06a6063c19d4353986201440368321017a1cfc354823114210bde6e381ab05ee30c406e8318867712bc69942f7830a000465a8321017a00c4251813d1b9d054e1f38d3280030c8406f8dcd017a034c06b80d5186236fc6bd81850946373c09e800102a504f609e8f0719d9008e0118cb501ae0bda0a9c05109da054a199c75517d508c609d8d028047008c05380ad015608c46bd8b4305ef36fc1a982f684630d4c61880310666373c011832101be3734676813d0d561abc7a986f30c2a357c1aa8dc904620fa41f8833a86ab0d4c61883331b9e00c41908ced0d563d4c06f8dcd07ea08c21a9c0d301b632d46bd835302da340a1a9c0d3196a037c6e683531b920fd419080bd05da1af43aa845086a7037401180df015a2de419683ad1d220e2425486950c150d166af833b9ec6372a199c02309462384011428f9abe138c4478d32839f09940e7408b892e211a011cdd100460cec6e58335026e32d406980d71b7e09ac1328dd51b722d540458723040104de6e880df1b9a109c09b86bd0eaa0cca09bcdd100460cec6e58335026e30c406e80db1b7e35ec13582651baa36e45aa83e9046104de19d8dcb01420c8405e828f1b7e03846bd8d03026e05b41f68a10851f0cd413582651baa36e45aa83e9051e1e2a19dc0df1b9a109c19d874d1ea60d146df80d701c232d46bd83f104610d1606f8dcd04d209946e38345196a0fc455e8c3101b608c46bd43459b72034c6188dd30422364c128872e86770c8406f8dcd017a11241f88cb501ae3f346df402381be37346e88427024a32d406980d5066630c40288d7b01be37342138321017a1d2c0118417027a162c6af8b991b9d008e028874f0e96243c011800100b90cce19080df1b9a02f4227412581be37346e88427064202f4056806d024a34cc02981910e7e1b243a5877708920fa41fa83f11b92372c73a84e30a5a0ca624b84990d36373a092c0ad0156029c0928d7b01b61cc417c412580da037c6e68dd1084e0ca424b8333004601446188bc702490cce19080df1b9a02f405686a90e9611241fa83f11b92372c34d872d1b9e0eb4618803110d90ca66e8818700da037c6e68427064202f4199873f1bca1d2c271844907d20fc419443338642014461888090766373c3e581391a050c8606f8dcd0642373c198c3a11ba50c861c980df1b9a02b40538b791ba60e941cb8c311b92037406980db008e0cb434d8ca91b7e32d46bd838b092e129c24f8dd1030e34cc029833104d637542c18e6b06410cc606f8dcd084e01b405e83cb1bca0fa41f884e3065339d46e5432184d23b446e3431b82da3c146a943178d12371a072cac51b91037e07280df05f336fc17bcabd18610b8e1cf8dd285c30e9c6e942b39e463722143cc451abd096627d888e84632fd468141e5826e340a0e2c1c51661054e3a58bea822308c40a981110cde142457a853902c32f1c06c41538222054c0f78cbc82a70584088866f0a1208c457a82eb01622b845d686550222079411c811d02a6048c338853905d214fc650828705fa1dec152864903e21a4412c851108ca28f212cc87b1316297a118c6550e3a04420b0c1110cde195475882308223079411c850904b20d7c17082b3022203640b0894a85670bac340862905650b862ed8da084b336842ed8259129619546d0800d06ba1afa12cc50904b204441758681098a070212cc1e50a1218ec6a082dd0e41079617081e504b214246d0866f160908c611889de85c319545d7871d04b10b7e15686d0802b005436041dd8b32077455b42cf89f63cfa162c62b0c5a03ea15ac0710fa10a8e4cb80750a85078e2ba81b70175072e12683c6823700bc5814117834e2cb207cc30905ed01ae03d85d901f2331c03583e507be02b405b82a280d703e41bc85d90cde01ac27b868080d7176408b857300d6045e2ec8cc70c5615241a5811680d7176466380f900f62eec02681cb087a0f8403588a70bb2208c515406b80f6176466380f90cde2eec02681cb178210f41f0806b09ea229c3a48eaf1cc217dc1c6811b05d60ad208dc6590236078a161c30904f228120e5c5d90c0a03e607c85d9058a0b3a07cc5d9059e2adc19784310cda15246488b7709e211bc1618c511d2e18c40e580f91e010b3e6888c091af10b161d48ab685872adc202866d15e9) (ReplayFast.packedGroup 6 0x39d416784e30262357a033cdcd00ce04dc0628d030072001c1d984a3094e3744699812f01d21b5c7a98ef705da02140828dc907d211fc023880c826f019c6e680c51a0600e41d9872d1b960fc421280850d7a1d5422640679b9a340c01c800718622b346e48067024a0fc46e580e181c20eac39640679b9a019c618412f9a06001c24b84a71f2e34ca027c001080e01ec197804f16a503861d584971a06001c0348f77094e374469981910df63a543578a11077230c2034c393000201a40f2813680d30e4c0008dd1025e01a4070412f87260cbc21c872d0002084c73a84e309ee04bc2308dcc825f125c6818007088a109c09783db1a6504be1c984a7025e2ba4023837084270e4c3968497087200041f483fd080e373465a80c5084e08046998069025d08060368d03000e0004074819116461bec13186d717c23d4c5fa8d7a81c330c40f283930e5a125c6818033000e357c10083e907fa101c6e6812f196a0314699816b01c20212100cb07065e10e43968b4f0a9e39d46288b0f06de19fc3a441e5872600047bb8dcf074637341fe8e2a8263340c0b580eb0d521aac0a68f530262052a0eacd031abe05ac61880bf000e00046e48acd088e37343828dce8263340c0b58001031a062c6e88dc7087620645a38130836f340c074816d0072001c3dc8d528363340c0b280eb000e373c0d883c5186206dc6e441d39a060fa42018bf51969073e000871b0862340c37286e7039e36fc5ef827d0b11073e0c0800702f50726003827f02f636fa0dbc32f008e0edc60541b19a0606042998dcd033e031c78e8447056637420cfc1811a0603ac699819f1862031c2d384470dca37240a584e31cc9067e6998d0301d6001c7638dc9078a1b2c7798767092e3f6a0bdc0cd035905c62748b7280970fa41f88371009632d209ecd03000e06940cd81a11a6635ec6af81650acd03de07b8ba682773e1c8248212801f10fc007410798623e1c3558ef7020d04e61cd8dd2806f00dc676413780d230c2030c00116f20eb46e9806112c904d67638c3082673f046184031817e001c50880310d5e37443798aaa826336e43a08dbe825f373461883a3026904b67638dc8824b284405f8aca824730c40038a11174e30bc7e48cb48063033c003803114221aac3578f530de60214599861507d20d12090c79101eb061c00387510de6274a070c5e90ecd0186617841500c1037e8158dd281b70fa446440d7892e12641c4843f1ba10356003887281433e1c1f58325176a1aaa01ec3b11861001e003803c811718046df4007800e37342d18d031b9e001c6e68ec71b92022c6bd812f090234cc0cb8e7f15b20354290851b02e2357c0508dcb00f610c475781d48143373c0508cb507e628c413984e914a63744745866881ab001c6e68ec7011635ec6e7812f1a6639fc56c80a102f60c2c75f83b11b1502ae1d88842800f001c050c0f1007b00f46184059968e182a01ec08b1af6340c096813b1a66373c0cb84a7178e049a00dc0011f81001e0038d330036373c0978d028037001c699803d1b920ee4618812d1a05001e0458d7b0036340c65a88471abe05ac0cb812301ce00f46e4800707560eb40558dce800f02943968dd1000e372a00dc08b1af6065c01e8dc900020164090801b1a06129c6e7813b05de30c202cc059011635ec18a85b1007a37246818281011635ec0cb82db065a028416f8dcf008e02ae09d8c3080cf0e946e940599ba6000401e8dc91f822592022c0c500b100f6000803d07260e640338c30807b32d41fa833f088a022c6bd803d008a035418a80aa81ab022c6bd80ad07ea031406a8239046503560458d7b015a0fd406280d502c604f206ac08b1af602b41fa80c508961d540458d7b062a371c618805100da406c0bf86c904de093461740ab9b8e01dc03c807b1abe36e420c82f30ff5011617c803d996a02ac0228d931a06374c2b0800307ea00f406a873907660d3c2408dce81ab022c6bd86b705da034e0b1816b057e357a05eccb11a6502b621484271baa36a46e840ab8002017a054c3f50aed022e0f28c311a0604e46e780878766000a011c0f11969000e0338001811632d40698c3101ae36fc0008dd1000635ec06f8dcd0642021c6dc802304a20802043c05100e2073a011c0230156021a045c001026d01665c580848007008c05680a901561be40708cb51b7e000c02c408783a608ba02cc0d50d6e02a405580ad0df232d406d8c310062022c06f8dcd017a01645e680871b92372c1f48b7681ab340c05480ab015a1be465a80db1862008c190890f142204b409d8d330142373a045c4e3011603d46af80d5196a05ac68140d589c603d46af808b01aa35ec0b28d0281eb008c04581630261028607a84a71961022e0458cb5000204cc0508124826702f406f8dcd064200046e88427011632d40998d7b036e067c6e480230a5a125c0d88d3301ea32c20dbc7730ea2113a0d8c0011ba202b4194419f87ea04f65c582ec826700046e880df1b9a04cc0d84135894e373a099c0011ba2037c6e683211f5e1bd2045c0df1b9a00046e88427004602f405480d301ae03546188dbf1af601440c38133026a371c13481b10dda1dbc20b852d0116357a09ac0f5169504ce06a8d7b01a602f4699858b0ace1bc4487819e81bb0b446af400180022382001c2390486)) (q (ReplayFast.packedGroup 6 0x1ff405884d6801f340c01380211af6003c65a816d00260ebc0118f771ba1008e0108d7b001e32d4681816d002610c40138001075e013c09786d71ea602a2007c023080637340108d7b001e374421380cf07d2011c6e4800700b200c4354874b1f0e112403dcc3100cf0e4c42140598046100c6e680211af6003c6e88427019e0fa40138fc50e5a11241d980f51861003e0108d7b004e340c7bb84a3001e0e4c1d98d5f18621b0c168400f894606840074023804e008c2518023004235ec0138d031f8a39d43968b5f09c60ecc6af82d11861008e0108d7b0046373406780471b92001c6e8818700b206bc0b183ef18620e640904059808e372401380070de21bb448780311f0e30c41d9872c8047009c21883351a120ebc5838e971a0100860138021196a008c20187e88047011c6e4807b000e00046e68067004630c402880cb1f0e1aa40a6806908720cd47a58dd3010a34cc02c80bb05962f840bf81991ba2357c5ac8dc7084e105c13b826f060e37542dc814f09c6408a02cc001000e01ec6e68067004610e47a580851a66011c6e48c311f0e243c05a8dcd1862032c028800100b2371c0c78ed9015a2f7c7ee8db880b30a2c02c4085832e049c07b821a80d3340c07380e90179019e0238dc9000e00c43548f87004630c2018c0271de6128c0978dd08047008c010c0271a0600842d180d30025008601080471b92009c0038c31017e128c6e8812f1d2a1abc06f40219f8a009c0238d030042357c0b580130b4630c46e4803f000e04941f481d4804300846e88031009f0efc033872c8063009c0188d33004237440c8805300da00046e68013018a058c21384390e5a2f841c983b304c63b6c0914047804e013c0708cb4806303cc6584027810a32d40238043004e372420383ad0061009e04d8163066a10e402380691abe009c6e8818d1a0603ac0428cb51b9e001c1e286cb029a052c27183df0806373422980948137021465a80470086009c6e880691abe373c68180070002024c201840719f637346e483950902026c26584cd092e126432d8d3316fe39fc0b28d7a8137340c07580070ec23bdc1e281650129011e0138dd1077e011a04ac32b1af5009e4eb8d031b9e021465a8027080e3724240803f080637341ca83e900d2357c0758007000202540488163078a1b4c39e834f0ab6052415c40959a06373c0038043020d009e21d8d0300d2357c0758085196a373c003800101a237240138097012a2c040b1801f18620f1422383df0d96026c2718526804f340c0688dc9007e10ec0348d5f010a32d46e78007000208e4013801f008601241ef834b1862364c27185a1073a0b446bd82cb04c608ac6dc81bd04461c0c4878f8700ba03246e6402781a2372427c843b1a0601a46af80eb010a32d46e7800700022de40498163078a1b2c0a680dd1af605cc2318bcb004e0cf4271814b0312062c6998dc70d761ad206ecd031b9e01a46af80eb000e0f14367818108a6373408781a5033d0346042804f196901a60348dd109f6068409880dd1b9a373c0428cb500d2374421d84fb16f637246818481007e03446998afd02de23a46bd40d180d209646e8406981ba37340428cb51b9e001c068813302de35ec0c380cf035e1bd43aa81371b9201a43c84137819e001c0c381af0dea1d541ca8790826703440428cb5077e011c6e78d0307de101c6e48cfb090223e2068c085196a0efc06e8dcd008e373c2138d0302c60fbc1f484071b920e5406884490e9e3cbc4da815281a303746e68085196a058c0688b2b1b7d03760428cb5077e100c06e8dd10266058c1f78046826704cc27e8085196a03746e884031b9e04dc700819507de1eb46bd8c3108d6372209bc13309ee2de40008085196a100c38d8137160a319209bc133010a32d406e8dd1080610c403d83bf02de1a2c6bd8187066a0f8402385a104c6010c580802d047208ac0dd85571b72088c44481c88267021465a84031ce903762018b5e810b02146bd80dd1ba20a1c0428d7b01ba3744681816d0026373c0758181033e069408786cf0a0a06c46e486ef1cca3c5c630410f8de2073a042c3bf021e011c6e88c311b9e0214143413182c63c2a042c335017e340c0b58447010a01a46e4410f821e000e1d88002821f006c6e484391b9e340c6e6801307ea058c0b58d5f032a39fc699810f17923742087c0c5084e126410040dd877e011c6818039000e0004060818702da1b8400983e907623aca064c001080603741d88dd3186203246df8253185103762018eb28153074c2304067875e0ec4023cdcf1b96340c6188033000e011c7ea8dcc809b340c0cb819d01ba35ea023c001008e1e546e78d03000e37242408e7515f221ea023cb790801011600981350026340c01c8007024a28443c783e90d563bdc0228dbf009a1804375856d07520cb42198e711cd9011611c804d1a0600e4003823d1b7231740e3856f0ada040c11d823501ce32cc2dd4031865e2ffc73a40139b9a03146818039000e019c6e780311b920e5424082ed01521adc009810e8063019c6e78dcd1a0600e40188dcb07e21094198804480630cb40338dcf1b9a340c01c800700d200c46e88427008a2b241f48c311cea011c1d68bfe806301a46e68001026235ec0188132826301a419680010266021603d8d030072001c508812507d2) (ReplayFast.packedGroup 6 0xf60078dcb00e600446e480090856061c0118037007900e60078dcb00e600446e480090856061c0118dcf006e30c41d88dcf1a06003c6e58009002237240148d5f00e610ac0c38023006e30c41928001006200e424d8771170a036c1e74039833a14940078b79092e2c6c2198929071e0cdc58f8b3b1ca500a6075816509d214145f68978804700040148497004630c41d88cf08047098c004802300720e4c6818001075e10cc6e789b50b6234cc02180ba8073004402b80390052125c00084331252118446684d88087003c6e5819d1bbe013201ccc311b92001c6e7839d10e500a60148d33007236fc0218db904e218046ea4043805234cc01c8dbf04c601e43008dd504ee371c0d1868280730004134826504d6371c6dc8dd500f20502014cd031aa6008c61881b7015632d2011ce950d5e02740088dc9000e037a008c009030e340c0038011005234cc01c8d531e5e1bc4011809d0359008e00480291a6600e468180e900460e4c0078dcb0856061c03980071646304c0638dbf197630c201cc497189100a60118ec71862374c1d38dcf094e3122011c011026a00240c38d03000e00cc0638aae8023340c0b1816d0f5a32d2004c00f1b96340c6e880231b9e00242128dcd002200a4618803319da1aa477980391b920ea4052832d1a66035c6a940399ba2008c0078dcb001210946e6842d1baa00446e78d03005230c40198ced0d5e1bcc35587370d521bfc051842300021204192834907d20fcc1e183c1196a0b4403a8d5f03422d1405d80551b7207246df8163163a28ec6c940299ba2008c0078dcb001210946e683b11d8e372401881a5095e24a40148bc7025100c66818dcf0902003c6e580071a6603a44218045196900466e782e118623b1c09c8dc88013008c6e7800905c230c4008801300ce32d2008c0231b9e00241708c31025a008c6e78139001300446ea80311b8e06140118dcf1ba2003c6e580731a0600040048c310066031c67680510d5e09bc379813d168900260088dd50062371c0118dcf1ba2003c6e58d030002010c004803904d209bc6df8b45023e06846c98d5f01d605940238ec71ba637242b083250a0a0d3439e86d2808f340c6e880111baa00040188dc70086002401c826f168a06846af816501d606140118dcf1b9a004c2298077196900260118dcf1ba2003c6e58d0300a60024699807b1b9a004c65a80591b9212041f5804680f7014c69984af1b9e340c79183b1125237245ca8481100d010e06780cd00f500e66e880111baa110c0188dc7030a003c6e580731a0600047d8873f0d421bb401c8cb500ea010c041816302ca02446af8239034202ec13f82931b7d020e0c2800f1b9601cc39f86ed000e05ec7ab807b9b7e18046e64039830a340c003816d002605ec04540118062371c0c280231b9e003c6e580731a0609dc0088dc900f632d401c80c10026020c09a805180a20212041cd0300f632d40b680c1002237240188dc704ee06140118dcf1ba2003c6e580730726020c61880511e6e169c0528d3281070e4c00880e480f700446e480231b9e020c03d8001074637342078794810700c46e38277030a008c6e7800f1b9601cc68180831862014401980c7010b3b6c6764083802201de6e48059875a210a008c0311b8e09dc0c280231b9e003c6e580731a06001c19f8481006e30c40088053001234cc0228cb500ce011c1f483eb07de373456c83b1100d011e0078dcb064a340c01f800706921cd439d873302d20f3c08284e302c605946758d5e808b0fcc2f64011801e372c03980231b9e00c46e3818504ee00dc6188d030022019c65a80c107e63e3c7fb4011801e372c03980231b9e00c46e3818504ee00dc6188d0309020cfc6e88011019e03040668dcd196a36fc02187ef1ba60ec43958c251b2615e424a8a188023003c6e58073030a09dc01b8c31064a340c240803f000e3cdc7fb87890d9e1ce47a386ed06920fa41f98cb500860fbc5808163047205ec1e28dbf0022093c10f8db8806f01441ce80c71db600da018c0231b9e37440078dcb1a0600040d38031086a2cb46dc80451b9200fc2408325008e30c4028839d018e00dc35486ab121e1ccc39b834907e632d403a89971baa0ad41ea818103060a3a023cd030046373c0228dc9090237440078dcb000e00040238dd50d5a265c65a807707e617b4027c0eb1abd011e68180451b9200fc6e881a7000200c421a8b2d1b72008c0d5800f1b9609c402389fb00ee01d46af817514f632d43e283f30f61011e6dc800f1b9616b42f28d031b9e37242408dd307360ec42ae8495052a286a022c031026a008c6e782e1018e340c0198dd1034e00040188435165a008c6e78ced0d563d4c0238cb502da020c0228a22808f1aac77b86a90dfe340c01981a7000210d45968db9001e372c00380750f7e1eb44cb823902c6375410f8011020500c60118dcf1a06001c6e68031186200cc56440319b9a37440098cb500ce033c0008075132e37540d3800f1b9610fc01880bb165a098c13e8db91b7e239c3a980b30eea37242f7832d075a1f9a018c00f00021ab40d38b2d0f99008e0118dd08027340c0b680128047003c6e58007000232a46e480211b9a033c0118393076630c47c380278d621d546b24023963202c425184de8043128c21f83af08c20e2458c85310a32))) (q (q (ReplayFast.packedGroup 6 0x1e603d830100f2020c4fb407b80f2242c03d891101072f1c020407b85d2019c67788c303e2243203cc15b00f20a14457407985fe0c0c46a407783e2019a00fc5a1005e0bfc00f40739522168406c863b005e197c3cf877d17aa075c1af4071841e0d1c2e6895880df3d347bc404790a2172444e401d86ce3dcc00e8093008d014e17389d6802f014c00b406d80a61c4a034c05915e9019e1758cef00210186271804f183a138c0278531028635b4180850f009e0b9c54489c708d20c243924009822a05440048b75083e1f943ec8699103a204c0a283c880130d844a381f703be079c1648b930cfe3bc41d7800880bb19bc28d8b0480af11640ff8cf706ba002202ac35905aa0bc2029c05300aa3ed457d802f104208dc14d405580ae1e7c38f801b00a62f1c06c80550fe901662a480230b1a148a02bc79f178e056c38f870b0036003466f81d700ae01543ed405780de01b403882ff05f6092412282a50b9e0a343f087ea80ab01bc03887c880a720941758cef05d20bf4410800f0fe101463e081e2809f0b641d48296809b16f457b85c0808b03641c8402581e23bd41304019803212d4017865b173a00941418e0b06da056c17a82ab0b921daa012c2830b8a2e7425a802f1b0a00947da879f0efa0112012c5c5003200bc2f582f50602092a00cc019004a12d457c81108033044425a8af91b0a044425a804d098229f4286828900310136088888b0a1a0a2443a4025896a248c25e80250482167c088404b925a0364499404783b60982022c85306f62b64158822880873e94102403f814e1de2001c2ff000500f667c89c68073324c71f89c4806f17442a481cb0352077200dc037140a006c0b089fe80372f1c01b8a0519be077c006803914020e044f88cf713be26440f3815b127e18cc3ff886504963914085879d0f421d7432289f50036235c0a883cd023a136c3f982991a8d006e181801a807300dc502899119be077c0eb815b001a1ffc2bd8afb0b2a07c40fd87a5042a1bf43c2828d042e247443280571406176435387e1055e008c55b8e590c1a2e8413c806b076a05040718d2c806f33bc1758a0105d2264417e800e80671c543bd403193e621ac08589988053266c54440278e1a1e5a011c361156d008663c8f41063d007e2e485ea803714542e78792802700bc077400f83e20002004c5d917760ce45154007801226bc00789db000e0bac008c2fd0001003e677800680130ba4003c007001e29b2003c00702b6259a001c5450bce000a003c00914da001c007c16114e5001e0048a6d19de0bac0068a6f0cce164c3288007001e26ba004c5d900220ba44d78cef13b607f40044011978e0044539863b047204440068cf714660a6c2e7802f16ae0bfc4f4401194e626bc5378d9913d1003e32689db001319ac1758012800f19340fe89af03d617442ee8a7112ce001c3268a6f0b561e0c38f82c6800f176c51985d10bba1d144b38a710cfe26bc2698a5f0cca12d443d864b0216299c00386e91a79001e18589ad1b7a1402001c5c9043a0a9407c40018002372400d83a91b9a003c6e58007000630c41c98d030066032c02e86b10eaa109422740018026373c00d83931a06000c6188033001235ec0078dcb000e2de424080a11b9a374c1088d9300021aac5088123196a2e9c02480108003340c0098dcf0902001c0018c31001e372c192801b00660e4c6e982111b2600246bd80010e6e3bdc1a483e907e632d451d816302de013c1e2401380360e4c0018c31001e372c00383af075637340098dc88037000c618801b1b920b8c06a401b865a006c24b8389087e37446248dcd1afa000c61880091af6003c6e5800716f201a400f884718f2097c6af850709d2374c1d28870803f10fc6e880031862125c6248dcd01963754211800f1b9601cc0038d330322007c6df826b0d12106c6e382bb0171007e6ea843f1ba200246bd8315062d006e0018c31001235ec0078dcb1a0600046e9801b1b9a10cc624801f1a66233c65a80bf00460e9c6e780210fd237441f4842b032204bc10086d71abe3c5c0b840239a0603a42d880031862001c50886a91de6044c7c481911b8e37444fd8ba6803f16c400180091af6065c052801f013201545d3401f886616c400180091af62d1c5d3401b9ba6340c0018c310066003c6e58007084a032c1d28ac68007006c0438dcf000637340078dcb1a06001c6e4803f064a0e541f5848106921cd439d87330ec60f442d08dd3005e1332009cf870196009a008c7ef15c9002600480111b9a033c0098cb500463724000802907d217fc0b1801f0a4a06ac0078dcb1a060cb4025847f0a3e23940bb888f1a6606fc019894c805300440048dcd019e003c6e5842b030e001c22687510de606ca011c01f0022004c65a8dcd001e372c003813b1299007e00480111b9a033c0078dcb0856340c0038393003e372401f832507d604ec2248c310e9e0ecc39c8f1b1b9d007e008801300c232d2008c029075e00446e48009030e003c6e58d03000e007c01b8cb4803f00a4011800f1b960024215818700e600045bc801f094e04bc6998e9500a600c40a3401f9252007c5928179119100de1f98ba48063031c4a640298046003c6e580111b920024215818700e6340c6e78481006e30c40148d5f0072138c01e803119d62b6409c800710dd) (ReplayFast.packedGroup 6 0x40a45f0819b032e009402b84db053e1964106831d03c2055c23d836a8093002c01182dd0a460074016822b007202dc408829d0bba045c56887290332009402480579f4616e4781404980be136c10440438016008c00e802d045600e405b8811053a17743e081b5004a2b44306805f075e082201cc811038500b6021830d053a002c01187ed03b6010c05b80b507c6012400e82dd102200e40318065081200b4112862b00ae40a45f0821b01f5015e5688f9f00ad00e60058023046e00e402180b7016a0a741f1801d0cda20442ee836715ca1f0402f802515a204aa02bc2c50db5010e00e800b00460b7440885dd0186010c12b8cc30b7e155402e852108ae0f7a00ec5dd0ae1002e14e87e11e0600742d0829d0bba183414e85dd08ae3a4c814800b04420aa2005c00b0d021f040b98a8d0fed00760ad80170a820a7478187e10bca0074034805d0702003c02980570976010200ec5dd0ae23c0c14e87e10b420072035c045157e010200bc017154500a600b802880c3005c0304009802e002202fc017113100f600b803c8063005c018405b802e2a9a02cc0170681015e00b8a6a80a7005c60e4051802e0422026c01712c5012e00b8d70808f005c6b04045802e2a22020c01714a500fe00b89188077005c4c14035802e271a017c0171331008e00b8aa8803f214c5e3806e802f007c0ad801f05b2007c00b866d0046338c2eb81a9001a115c01785d7045617d4136402f802e007c2eb80230cda338c03e800d08ae0a743888161072220440d4871900a20c1401a825105ca09b200fc03f00762f1c011801f002e19b40b0802f1326272417f859505ba3ac428481ed135500be01d801f02c200bc54f403f80762f1c00f81610406261201dc023002e196c01b4023978e003400b863b0076337c0ad802315f61e7472381df007d008e01d8cdf03be056c00b801f0c7600340208023059a2b3c724806a807f0104035403b803e058454f8161138200be6cc801a803f007c14d8016803f08dc00b40198416313200bcbc7002e056c00b801900b2005c00c800d004e00bc01d8241003d00ee1b08af2805f005c00c8eff0019006600b815b008a005c5e3803b008e18ec0068381003233dc017865f0f3e1d5c088857d0b86046451c8817067e00fc5dc89b6808f005c01d8547178e044401780451f6a17ac3cf871f001a163408c85a511d5011600d801700762f1c01782ff001a24ac01fcbe30bb21e9c2f28381133d00ee01d8057002d00ee5e38111002e056c00fc63b0036366c01d8aa5003e25fa01dc02f18ea153200bc00d008a00fc01d8017004e01f44e7804b008e07d2025c161005e009c4ae81f30bd5011e01d803f004e005c03e8343148200ec00b803f004e01f41a1804711ca057a023c03b002e00fc013807d139e0d0c1f080b702b1011601d801702c2117a01fc017007e00ec0888161005e117c2f5403f8076058423e403b80760584550403b82c2005c489802f1f6a1e7c319801b06023e745268053005e058400689c108b2086200bc00d002e2f1c03480450bba06a40078161159e1e7472387151e6a270400d804d0d9a059c6b7401782c200bc0068393178e00ec2e1867312ba01b431c80471d6a39741f4802708b2023432082a516ce390c0078629117a089c3cf879d0cc2040407e84670eae1c542418f49056e0c9c0f481bb002d00ee5e3803f001a00bc01d807d0bb611640468eb100be03ba01dcbc7007e00340b0802f1dea01bc08883910bd62b3c02d837f0f4a1e1402580ef1d62003432d8bc700de00fc77a89cf068602bc01783770076146c03883bd08ae130c0ba81b51dd20a82038ce5f06c500ee32d800d178e01bc0b08391159e1e74723803f1dea0d0c017815503720c2c01d827b0a4a0132025c1610cb601c417f804b1b322612038c993123a281a01dc4db007501be1a1803f0a3e009c1e98267037101b650485c9128101ae72c806b060a1a4c0e6868c80d3002c36e401595e6003a005c00b0cf60a7413080f1001619ec14e825b1fd601fc37b400b801619f416b80f102f9002e0e0800b0cfa19bc33d866d04720c4c0be8311173608fc00a8089011e094437b81931f223d9c7ad82a30e1a39e4036842b0e01019e0f7800e80b3054400640278d4a009a026c01b0f0e2702013c15d06b6009c015ce870081009e10380f1005626342988bc70a3a009c60e80d912a500ae1ad8af28027174c0e2806e801f003400984d300260ba41758cef05fa013401589b3001e2a12026c01319de215c03b888c805726ec17e85310216016400785fa80272a5c0b0800d0026019c034859900d2019c0ad8699005615242e981cb009901a6033801b152e00bc7da879f02b618cc00982910fba01a44bd8a9514920bfc613406982b62a5c66f824d0bb225dc10e801f172e2ad2033c9f7152e004c0398a9b0cda2f1c75889bd05e2366454c405986a23512009c01300ab0bac187401380262a5a020c5d909de11642c68cf706ba0d5c2a48441141d004e5e38013008201644fb800d03f2015202cc01300af015c00640138482004c0338bc70d6617ac178866d0082165454c80690019004e006807900e201f43538ef5002601646cd401395ea0b740094055937a366454c830900aa046a03cc15b00a60104548406780f60c0403c89fd05d2019c6778323131d)) (q (ReplayFast.packedGroup 4 0xb9c02f8045006a002c01d81110c6e009400d82ff1f061b62001c00b05ce003400280230076006c01a80030702016a002c00b05ce00341c0805b0c86001401b8013802e016c01d801b006a00f418482a5058200cc650400580be00ac0068381000a00fc005805105ce016c321800d0076006c01a803d05860a9416087170efa1c7c6508f95002e04fc353801f002613fc1898d04800b017c01582e7001a0e0402d8643001600fc01d801b006a00f41848759054a0b04033871700821df40408ca1000a027c00b402b81fe00fa012c02b004a173c01d4025804a0102015c0250082172c2e3801715de008a012c00b004a005c2e6803a804b00ac012800c805709743dd402586ba00aa010c00d00120e04268804f099e3ae402884d1002e0084268804f03b200ea010c4d1099e3ae4007801700b614fc013804f009a164c086401f80ea007a009c013057900260e88008803f0a9c04b401d803e0032007c0470222009c006400b801a0a740058023046e016c00e802d045600e405b8b5b061a00941eb8069009e003c2988053004201248148be1008600bc0188d3880931ca400d804380c200fa012c00b00460074016822b00720c3401282d908b20102012c3e90016008c11b802d16b600741158039016e08b416e8811053a177402185230092) (q (ReplayFast.packedGroup 2 0x3b2001c00b00020034004801d00a2003c05780170046150401380590c6a1ebc3b28003002a091c15b801503ae09d2001c0010042012c035400180060004002829f06be001402f835109b600a46a1400180062f1c50e8001000e001426d84c500320952003c29f000b00347608381007a0042001c0070006) (ReplayFast.packedGroup 0 0x2a8bc700160034000802100060024708801280070004001800d004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31517 : (runProg 6 (evenMask 217) (s31517,get4 s31517 0) p31517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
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
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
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
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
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
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u32 := (R u96 Z1606 96)
  have u35 := (R u99 Z1765 99)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31517 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4405 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z971 20),(R (R (R Z5567 u48 48) u93 93) u112 112),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1953,(R Z6744 u74 74),Z1953,Z1953⟩,⟨(R u120 Z2914 120),(R (R Z7695 u28 28) u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z267,(R Z4864 u76 76),Z267,Z267⟩,⟨(R u71 Z1167 71),Z5794,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,(R Z6892 u74 74),Z2151,Z2151⟩,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩,⟨⟨Z455,Z5019,Z455,Z455⟩,⟨(R u62 Z1510 62),(R Z6108 u74 74),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2344,(R Z7096 u74 74),Z2344,Z2344⟩,Z3519⟩,⟨⟨(R u7 Z707 7),(R (R Z5294 u48 48) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u99 Z1799 99),Z6436,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2635,Z7428,Z2635,Z2635⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4655 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,Z5683,Z1044,Z1044⟩,⟨Z1976,Z6789,Z1976,Z1976⟩,⟨(R u121 Z2956 121),(R (R Z7746 u28 28) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4896 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R (R Z5839 u48 48) u112 112),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2219,Z6926,Z2219,Z2219⟩,Z3326⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z5208 u93 93),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z6192,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u126 Z2394 126),Z7176,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3593⟩,⟨⟨(R u71 Z746 71),(R (R Z5447 u48 48) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1835,Z6512,Z1835,Z1835⟩,⟨Z2719,(R Z7510 u116 116),Z2719,Z2719⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4749 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1086,Z5723,Z1086,Z1086⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6833,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z336 7),Z4956,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1363 u28 28),Z5964,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2252,Z6988,Z2252,Z2252⟩,Z3384⟩,⟨⟨Z606,(R Z5229 u93 93),Z606,Z606⟩,⟨Z1723,Z6272,Z1723,Z1723⟩,⟨(R u57 Z2512 57),(R Z7251 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3663⟩,⟨⟨(R u1 Z828 1),(R (R Z5488 u48 48) u112 112),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1873,Z6592,Z1873,Z1873⟩,⟨Z2770,Z7582,Z2770,Z2770⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z4816 u76 76) u93 93),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R Z1128 u94 94),Z5756,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2078 u112 112),Z6871,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z368 71),Z4991,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1391,(R Z6032 u74 74),Z1391,Z1391⟩,⟨(R (R Z2294 u76 76) u112 112),(R (R Z7051 u74 74) u116 116),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3441⟩,⟨⟨(R Z651 u93 93),Z5264,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1752,Z6348,Z1752,Z1752⟩,⟨Z2576,Z7326,Z2576,Z2576⟩,Z3726⟩,⟨⟨(R u90 Z907 90),(R Z5536 u93 93),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1920,(R Z6704 u116 116),Z1920,Z1920⟩,⟨(R u126 Z2816 126),Z7623,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4485 u48 48) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z977 20),(R Z5573 u93 93),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1959,Z6753,Z1959,Z1959⟩,⟨(R (R u120 Z2928 120) u128 128),Z7719,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨Z287,(R Z4872 u76 76),Z287,Z287⟩,⟨(R u71 Z1174 71),(R (R Z5800 u48 48) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2164,(R Z6897 u74 74),Z2164,Z2164⟩,(R u63 Z3231 63)⟩,⟨⟨Z493,(R (R Z5029 u48 48) u112 112),Z493,Z493⟩,⟨(R u63 Z1566 63),(R Z6124 u74 74),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2348,(R (R Z7105 u74 74) u116 116),Z2348,Z2348⟩,Z3525⟩,⟨⟨(R u7 Z716 7),Z5301,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6452,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2657,Z7455,Z2657,Z2657⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4676,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1049,(R (R Z5691 u48 48) u112 112),Z1049,Z1049⟩,⟨(R u7 Z1987 7),(R Z6796 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2960 121),(R (R Z7764 u28 28) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4926,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5848 u48 48) u112 112),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u99 Z2226 99),Z6934,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3351⟩,⟨⟨(R Z545 u67 67),Z5214,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u1 Z1677 1),Z6216,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u63 Z2413 63),(R Z7192 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3608⟩,⟨⟨Z754,(R (R Z5457 u48 48) u112 112),Z754,Z754⟩,⟨(R u99 Z1845 99),(R Z6528 u116 116),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2731,(R Z7520 u116 116),Z2731,Z2731⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4774 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1101,Z5728,Z1101,Z1101⟩,⟨(R Z2052 u48 48),(R Z6842 u28 28),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z340 7),Z4962,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1369,Z5980,Z1369,Z1369⟩,⟨Z2262,(R Z7007 u116 116),Z2262,Z2262⟩,Z3390⟩,⟨⟨Z620,Z5247,Z620,Z620⟩,⟨Z1734,Z6292,Z1734,Z1734⟩,⟨(R u121 Z2538 121),Z7289,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3675⟩,⟨⟨(R u65 Z845 65),Z5494,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,Z6620,Z1879,Z1879⟩,⟨(R u62 Z2781 62),(R Z7589 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z3996 u76 76) u93 93)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4822 u76 76) u93 93),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),Z5764,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),(R Z6876 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u1 Z389 1),Z4996,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1427 96),Z6048,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2310,(R (R Z7058 u28 28) u74 74),Z2310,Z2310⟩,Z3447⟩,⟨⟨Z656,Z5271,Z656,Z656⟩,⟨Z1756,(R Z6364 u28 28),Z1756,Z1756⟩,⟨Z2586,(R Z7356 u28 28),Z2586,Z2586⟩,Z3737⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5544 u48 48) u93 93) u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1924,Z6715,Z1924,Z1924⟩,⟨Z2837,(R Z7646 u28 28),Z2837,Z2837⟩,(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4540,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z986 20),Z5657,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1965,(R Z6762 u116 116),Z1965,Z1965⟩,⟨(R u57 Z2939 57),Z7727,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z294,(R Z4881 u76 76),Z294,Z294⟩,⟨(R u20 Z1194 20),(R (R Z5817 u48 48) u112 112),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R (R Z2186 u74 74) u122 122),Z6901,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,Z3317⟩,⟨⟨Z514,Z5034,Z514,Z514⟩,⟨(R u96 Z1637 96),(R Z6148 u74 74),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u62 Z2365 62),(R (R Z7126 u74 74) u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3546⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5424 u48 48) u93 93) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6476,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2668,Z7490,Z2668,Z2668⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4736 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1072,Z5709,Z1072,Z1072⟩,⟨(R u71 Z2007 71),(R Z6808 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7808,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4930 u48 48) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u90 Z1316 90),Z5878,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u99 Z2235 99),Z6953,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3359⟩,⟨⟨Z551,Z5218,Z551,Z551⟩,⟨(R u65 Z1694 65),Z6236,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2448 u112 112) u127 127),Z7209,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3613⟩,⟨⟨(R (R Z782 u32 32) u48 48),Z5471,(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨(R u99 Z1851 99),(R Z6552 u28 28),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R Z2740 u61 61),(R Z7537 u116 116),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4778 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R (R Z5734 u48 48) u112 112),Z1108,Z1108⟩,⟨(R (R Z2056 u48 48) u56 56),Z6850,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z344 7),(R Z4969 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1376,Z5996,Z1376,Z1376⟩,⟨Z2271,Z7023,Z2271,Z2271⟩,Z3417⟩,⟨⟨Z626,Z5254,Z626,Z626⟩,⟨Z1740,Z6308,Z1740,Z1740⟩,⟨(R u121 Z2547 121),(R Z7297 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3692⟩,⟨⟨(R u65 Z853 65),(R Z5522 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,Z6664,Z1894,Z1894⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7594 u28 28),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z4092⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4841 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5770 u48 48) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),(R Z6884 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 Z3189 62)⟩,⟨⟨(R u1 Z405 1),Z5006,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1459,(R Z6064 u28 28),Z1459,Z1459⟩,⟨Z2323,(R Z7069 u74 74),Z2323,Z2323⟩,Z3471⟩,⟨⟨Z682,(R (R Z5278 u48 48) u112 112),Z682,Z682⟩,⟨Z1760,(R Z6396 u116 116),Z1760,Z1760⟩,⟨(R (R Z2607 u116 116) u122 122),Z7383,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3752⟩,⟨⟨(R u20 Z926 20),(R (R (R Z5552 u48 48) u93 93) u112 112),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1928,(R Z6729 u116 116),Z1928,Z1928⟩,⟨(R u120 Z2852 120),Z7673,(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R (R Z4343 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4624 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,Z5666,Z1023,Z1023⟩,⟨Z1972,Z6780,Z1972,Z1972⟩,⟨(R u57 Z2946 57),(R Z7737 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z298,(R (R (R Z4887 u48 48) u76 76) u112 112),Z298,Z298⟩,⟨(R u120 (R u96 Z1217 96) 120),Z5823,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2196,Z6919,Z2196,Z2196⟩,Z3321⟩,⟨⟨Z519,(R (R Z5040 u48 48) u112 112),Z519,Z519⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6176,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u126 Z2382 126),(R Z7158 u74 74),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3575⟩,⟨⟨(R u71 Z739 71),(R Z5429 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1831,Z6492,Z1831,Z1831⟩,⟨Z2680,(R Z7499 u116 116),Z2680,Z2680⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4741 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,Z5713,Z1076,Z1076⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6823,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z3018,(R Z7844 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z332 71),Z4935,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5918,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2245,(R Z6972 u28 28),Z2245,Z2245⟩,Z3376⟩,⟨⟨Z559,(R Z5225 u93 93),Z559,Z559⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6248,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2452 u112 112) u127 127),Z7224,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3635⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z5479,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1859,Z6572,Z1859,Z1859⟩,⟨Z2761,(R Z7568 u28 28),Z2761,Z2761⟩,Z3878⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R (R Z4806 u48 48) u76 76) u112 112),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1121,Z5741,Z1121,Z1121⟩,⟨(R u120 Z2068 120),Z6859,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u71 Z364 71),(R Z4973 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1386,Z6016,Z1386,Z1386⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z7038 u74 74),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3425⟩,⟨⟨(R Z646 u93 93),Z5260,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1746,Z6328,Z1746,Z1746⟩,⟨Z2556,Z7311,Z2556,Z2556⟩,Z3710⟩,⟨⟨(R u20 Z877 20),(R Z5526 u93 93),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1902,(R Z6684 u116 116),Z1902,Z1902⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7608,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z4116⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4857 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),Z5777,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2125 121),(R Z6888 u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z430 65),(R (R Z5014 u48 48) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1470 u61 61),Z6092,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2332,(R Z7076 u74 74),Z2332,Z2332⟩,Z3503⟩,⟨⟨(R Z702 u94 94),Z5286,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1764,(R Z6412 u28 28),Z1764,Z1764⟩,⟨(R (R Z2612 u116 116) u122 122),Z7412,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3763⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5561 u93 93),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1948,(R Z6735 u74 74),Z1948,Z1948⟩,⟨(R u120 Z2858 120),Z7677,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4356⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4408 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z973 20),(R (R (R Z5568 u48 48) u93 93) u112 112),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1954,(R (R Z6746 u74 74) u116 116),Z1954,Z1954⟩,⟨(R u120 Z2920 120),Z7699,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨Z268,(R Z4866 u76 76),Z268,Z268⟩,⟨(R u71 Z1169 71),(R (R Z5796 u48 48) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2157,(R Z6893 u74 74),Z2157,Z2157⟩,(R u63 Z3228 63)⟩,⟨⟨(R Z461 u26 26),(R (R Z5022 u48 48) u112 112),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u62 Z1520 62),(R Z6112 u74 74),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2345,(R (R Z7097 u28 28) u74 74),Z2345,Z2345⟩,Z3521⟩,⟨⟨(R u7 Z710 7),(R (R Z5296 u48 48) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u99 Z1802 99),Z6440,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R u99 Z2651 99),Z7438,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4660 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,(R (R Z5687 u48 48) u112 112),Z1046,Z1046⟩,⟨Z1977,(R Z6791 u116 116),Z1977,Z1977⟩,⟨(R u121 Z2957 121),(R Z7755 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4922,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,(R (R Z5841 u48 48) u112 112),Z1235,Z1235⟩,⟨(R u99 Z2220 99),Z6928,(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z3337⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z5210,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1659,(R Z6196 u28 28),Z1659,Z1659⟩,⟨(R Z2396 u112 112),(R Z7178 u28 28),(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3594⟩,⟨⟨(R u71 Z748 71),Z5450,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1836,Z6516,Z1836,Z1836⟩,⟨Z2722,(R Z7512 u28 28),Z2722,Z2722⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4769 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1088,(R (R Z5725 u48 48) u112 112),Z1088,Z1088⟩,⟨(R u71 Z2023 71),Z6835,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u7 Z337 7),Z4958,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),Z5968,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2256,(R Z6993 u28 28),Z2256,Z2256⟩,Z3385⟩,⟨⟨Z609,(R Z5230 u93 93),Z609,Z609⟩,⟨Z1726,Z6276,Z1726,Z1726⟩,⟨(R u57 Z2516 57),(R Z7253 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3666⟩,⟨⟨(R u1 Z830 1),(R (R Z5489 u48 48) u112 112),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1874,(R Z6596 u116 116),Z1874,Z1874⟩,⟨Z2772,Z7584,Z2772,Z2772⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4818 u76 76) u93 93),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1129,Z5757,Z1129,Z1129⟩,⟨Z2083,(R Z6872 u116 116),Z2083,Z2083⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u71 Z369 71),Z4992,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1392,Z6036,Z1392,Z1392⟩,⟨Z2295,(R Z7054 u74 74),Z2295,Z2295⟩,Z3443⟩,⟨⟨Z652,Z5266,Z652,Z652⟩,⟨Z1753,Z6352,Z1753,Z1753⟩,⟨Z2581,(R Z7333 u28 28),Z2581,Z2581⟩,Z3729⟩,⟨⟨(R u90 Z908 90),(R Z5537 u93 93),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1921,Z6708,Z1921,Z1921⟩,⟨(R u126 Z2818 126),(R Z7628 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4228 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4487 u48 48) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z980 20),(R Z5575 u93 93),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1961,(R Z6754 u28 28),Z1961,Z1961⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z7720,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨Z289,(R (R (R Z4876 u48 48) u76 76) u112 112),Z289,Z289⟩,⟨(R u71 Z1175 71),Z5805,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2173,(R Z6898 u74 74),Z2173,Z2173⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z503,Z5030,Z503,Z503⟩,⟨(R Z1574 u32 32),(R Z6128 u74 74),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u62 Z2354 62),(R (R Z7108 u28 28) u74 74),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3528⟩,⟨⟨(R u7 Z719 7),Z5303,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z6456 u28 28),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u99 Z2658 99),Z7474,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4680,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1053,Z5693,Z1053,Z1053⟩,⟨(R u7 Z1992 7),Z6802,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z7770,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4927,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5855,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u99 Z2230 99),(R Z6936 u28 28),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3352⟩,⟨⟨Z547,(R (R Z5215 u48 48) u112 112),Z547,Z547⟩,⟨(R u1 Z1678 1),Z6224,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u63 Z2415 63),Z7196,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3609⟩,⟨⟨Z758,Z5458,Z758,Z758⟩,⟨(R u99 Z1846 99),Z6532,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2732,(R Z7525 u28 28),Z2732,Z2732⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4775 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1102,Z5730,Z1102,Z1102⟩,⟨(R Z2053 u56 56),(R Z6843 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z341 7),Z4964,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1372,Z5984,Z1372,Z1372⟩,⟨(R Z2264 u48 48),Z7011,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3412⟩,⟨⟨Z621,Z5248,Z621,Z621⟩,⟨Z1735,Z6296,Z1735,Z1735⟩,⟨(R u121 Z2541 121),Z7293,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3689⟩,⟨⟨(R u65 Z847 65),Z5495,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1885,Z6628,Z1885,Z1885⟩,⟨(R u62 Z2789 62),(R Z7591 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R (R Z4021 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨Z194,(R (R Z4824 u76 76) u93 93),Z194,Z194⟩,⟨(R u7 Z1139 7),Z5766,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2099 57),Z6878,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨(R u1 Z392 1),Z4998,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z6052,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2313,(R Z7062 u74 74),Z2313,Z2313⟩,Z3449⟩,⟨⟨Z657,Z5272,Z657,Z657⟩,⟨Z1757,Z6368,Z1757,Z1757⟩,⟨Z2593,(R Z7358 u28 28),Z2593,Z2593⟩,Z3738⟩,⟨⟨Z917,(R Z5546 u93 93),Z917,Z917⟩,⟨Z1925,Z6716,Z1925,Z1925⟩,⟨(R u63 Z2839 63),(R Z7648 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4548,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z989 20),Z5659,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1966,Z6764,Z1966,Z1966⟩,⟨(R u57 Z2940 57),(R Z7728 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z295,(R (R (R Z4883 u48 48) u76 76) u112 112),Z295,Z295⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R Z5818 u48 48) u112 112),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R (R Z2187 u74 74) u122 122),Z6911,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,Z3318⟩,⟨⟨Z515,(R (R Z5036 u48 48) u112 112),Z515,Z515⟩,⟨(R u96 Z1638 96),(R Z6160 u74 74),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u62 Z2367 62),(R (R Z7131 u28 28) u74 74),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3550⟩,⟨⟨(R u7 Z725 7),(R Z5425 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1818,Z6480,Z1818,Z1818⟩,⟨(R u20 Z2670 20),(R Z7491 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4737 u76 76) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1073 u93 93),(R (R Z5710 u48 48) u112 112),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6812,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7810 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4931,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5898,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2238,Z6955,Z2238,Z2238⟩,Z3372⟩,⟨⟨Z553,Z5220,Z553,Z553⟩,⟨(R u65 Z1695 65),Z6240,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2449 u112 112),(R Z7217 u28 28),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3620⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z5473,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u99 Z1853 99),(R Z6560 u28 28),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R Z2741 u61 61),(R Z7555 u116 116),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4782 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R (R Z5736 u48 48) u112 112),Z1114,Z1114⟩,⟨Z2057,Z6852,Z2057,Z2057⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z361 71),(R Z4970 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1379,Z6000,Z1379,Z1379⟩,⟨Z2276,(R Z7025 u116 116),Z2276,Z2276⟩,Z3420⟩,⟨⟨Z629,Z5256,Z629,Z629⟩,⟨Z1741,(R Z6312 u28 28),Z1741,Z1741⟩,⟨(R u121 Z2548 121),Z7301,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3694⟩,⟨⟨(R u65 Z854 65),(R Z5523 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1895,(R Z6668 u116 116),Z1895,Z1895⟩,⟨(R u126 Z2803 126),(R (R Z7595 u28 28) u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R Z4096 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4842 u48 48) u76 76) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5772 u48 48) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),(R Z6885 u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u65 Z424 65),Z5007,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,Z6068,Z1461,Z1461⟩,⟨Z2325,(R Z7070 u74 74),Z2325,Z2325⟩,Z3472⟩,⟨⟨Z693,Z5279,Z693,Z693⟩,⟨Z1761,Z6400,Z1761,Z1761⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7386 u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3754⟩,⟨⟨Z943,(R Z5557 u93 93),Z943,Z943⟩,⟨Z1931,(R Z6731 u74 74),Z1931,Z1931⟩,⟨(R u120 Z2854 120),Z7674,(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R (R Z4344 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4636,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1027,Z5668,Z1027,Z1027⟩,⟨Z1973,Z6782,Z1973,Z1973⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7738 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4889 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u96 Z1222 96),Z5824,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2212,Z6920,Z2212,Z2212⟩,Z3323⟩,⟨⟨Z532,Z5042,Z532,Z532⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z6180,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u126 Z2384 126),(R (R Z7161 u74 74) u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3579⟩,⟨⟨(R u71 Z740 71),Z5443,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1832,(R Z6496 u28 28),Z1832,Z1832⟩,⟨(R u20 Z2681 20),Z7503,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4744 u48 48) u76 76) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,Z5715,Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z6825,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7849 u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4952 u93 93),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1341,Z5942,Z1341,Z1341⟩,⟨Z2246,Z6976,Z2246,Z2246⟩,Z3378⟩,⟨⟨Z561,(R Z5226 u93 93),Z561,Z561⟩,⟨(R u65 Z1703 65),Z6252,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2453 u127 127),Z7232,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3637⟩,⟨⟨Z811,(R (R Z5481 u48 48) u112 112),Z811,Z811⟩,⟨Z1862,Z6580,Z1862,Z1862⟩,⟨Z2766,Z7569,Z2766,Z2766⟩,Z3879⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4809 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1124 u94 94),Z5743,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2069,(R Z6861 u116 116),Z2069,Z2069⟩,Z3071⟩,⟨⟨(R u71 Z365 71),(R Z4974 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1388,Z6020,Z1388,Z1388⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z7042 u74 74),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3427⟩,⟨⟨Z647,(R (R Z5261 u48 48) u112 112),Z647,Z647⟩,⟨Z1749,Z6332,Z1749,Z1749⟩,⟨Z2560,Z7314,Z2560,Z2560⟩,Z3713⟩,⟨⟨(R u90 Z895 90),(R Z5528 u93 93),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1903,Z6688,Z1903,Z1903⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7619,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z4195⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4861 u48 48) u76 76) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),Z5781,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),(R Z6889 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3197 126)⟩,⟨⟨(R Z436 u74 74),Z5015,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1472 u61 61),(R Z6096 u116 116),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2336,(R Z7078 u74 74),Z2336,Z2336⟩,Z3505⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z5288,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R u99 Z1794 99),Z6416,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2613,(R Z7413 u28 28),Z2613,Z2613⟩,Z3775⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5562 u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1950,(R Z6737 u74 74),Z1950,Z1950⟩,⟨(R Z2877 u127 127),(R Z7683 u116 116),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4380 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4416 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z974 20),(R (R (R Z5570 u48 48) u93 93) u112 112),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1955,Z6749,Z1955,Z1955⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z7701,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨Z269,(R (R (R Z4869 u48 48) u76 76) u112 112),Z269,Z269⟩,⟨(R u71 Z1171 71),(R (R Z5797 u48 48) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2159,(R Z6895 u74 74),Z2159,Z2159⟩,(R u63 Z3229 63)⟩,⟨⟨Z462,Z5023,Z462,Z462⟩,⟨Z1553,(R Z6116 u74 74),Z1553,Z1553⟩,⟨Z2346,(R Z7098 u74 74),Z2346,Z2346⟩,Z3522⟩,⟨⟨(R u7 Z713 7),Z5298,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u99 Z1805 99),(R Z6444 u116 116),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u99 Z2655 99),(R Z7442 u116 116),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4667 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1047,(R (R Z5688 u48 48) u112 112),Z1047,Z1047⟩,⟨(R u7 Z1981 7),Z6793,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2958 121),(R (R Z7757 u28 28) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4923 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),(R (R Z5843 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u99 Z2223 99),Z6932,(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3339⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5211,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u1 Z1666 1),Z6200,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2401,Z7182,Z2401,Z2401⟩,Z3595⟩,⟨⟨(R u71 Z749 71),Z5454,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1837,Z6520,Z1837,Z1837⟩,⟨Z2723,Z7516,Z2723,Z2723⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4770 u76 76) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1097,Z5726,Z1097,Z1097⟩,⟨Z2030,(R Z6837 u116 116),Z2030,Z2030⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u7 Z338 7),(R (R Z4959 u48 48) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1365 u28 28),Z5972,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2257,(R Z6995 u28 28),Z2257,Z2257⟩,Z3386⟩,⟨⟨Z615,(R Z5231 u93 93),Z615,Z615⟩,⟨Z1729,Z6284,Z1729,Z1729⟩,⟨(R u57 Z2518 57),(R Z7254 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3670⟩,⟨⟨(R u65 Z840 65),(R (R Z5490 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1876,Z6600,Z1876,Z1876⟩,⟨(R u62 Z2777 62),(R Z7586 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3898⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R (R Z4819 u48 48) u76 76) u93 93) u112 112),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1132 7),Z5759,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),Z6873,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z370 71),Z4994,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1393,Z6040,Z1393,Z1393⟩,⟨Z2299,(R Z7055 u74 74),Z2299,Z2299⟩,Z3445⟩,⟨⟨Z653,Z5268,Z653,Z653⟩,⟨Z1754,Z6356,Z1754,Z1754⟩,⟨Z2582,Z7337,Z2582,Z2582⟩,Z3733⟩,⟨⟨Z909,(R Z5538 u93 93),Z909,Z909⟩,⟨Z1922,(R Z6712 u116 116),Z1922,Z1922⟩,⟨Z2825,Z7637,Z2825,Z2825⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4524,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z982 20),(R Z5577 u93 93),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1962,Z6758,Z1962,Z1962⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),(R Z7721 u116 116),(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨Z291,(R Z4878 u76 76),Z291,Z291⟩,⟨Z1182,Z5809,Z1182,Z1182⟩,⟨(R Z2183 u122 122),(R (R Z6899 u74 74) u116 116),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z509,Z5031,Z509,Z509⟩,⟨(R u96 Z1585 96),(R (R Z6132 u28 28) u74 74),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u62 Z2356 62),(R Z7112 u74 74),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3531⟩,⟨⟨(R u7 Z720 7),(R Z5420 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6460,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u99 Z2659 99),(R Z7477 u116 116),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3824⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4716,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1056,Z5696,Z1056,Z1056⟩,⟨(R u7 Z1993 7),(R Z6804 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),(R Z7785 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4928,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),Z5858,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u99 Z2232 99),Z6940,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3353⟩,⟨⟨Z548,Z5216,Z548,Z548⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z6228 u116 116),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2423 u48 48),Z7198,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3610⟩,⟨⟨(R Z779 u32 32),Z5462,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u99 Z1848 99),(R Z6536 u28 28),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2735,(R (R Z7529 u28 28) u116 116),Z2735,Z2735⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4776 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,(R (R Z5732 u48 48) u112 112),Z1103,Z1103⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z6844 u28 28),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z342 7),(R Z4967 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1373,Z5988,Z1373,Z1373⟩,⟨(R Z2268 u48 48),(R Z7014 u116 116),(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3413⟩,⟨⟨Z623,Z5249,Z623,Z623⟩,⟨Z1736,Z6300,Z1736,Z1736⟩,⟨(R u121 Z2542 121),Z7294,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3690⟩,⟨⟨(R u65 Z849 65),Z5497,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,Z6656,Z1888,Z1888⟩,⟨(R u62 Z2790 62),(R Z7592 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R (R Z4024 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4838 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5768 u48 48) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2112 121),(R Z6879 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u1 Z398 1),Z5004,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1450,Z6056,Z1450,Z1450⟩,⟨(R Z2316 u61 61),(R Z7064 u74 74),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3469⟩,⟨⟨Z663,Z5273,Z663,Z663⟩,⟨Z1758,Z6380,Z1758,Z1758⟩,⟨Z2596,(R Z7359 u28 28),Z2596,Z2596⟩,Z3739⟩,⟨⟨(R u20 Z919 20),(R Z5547 u93 93),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1926,Z6725,Z1926,Z1926⟩,⟨(R u63 Z2842 63),Z7654,(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4564 u48 48) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u20 Z992 20) u28 28),Z5664,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1969,Z6773,Z1969,Z1969⟩,⟨(R u57 Z2941 57),Z7729,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z296,(R (R (R Z4884 u48 48) u76 76) u112 112),Z296,Z296⟩,⟨(R u96 Z1210 96),(R (R Z5819 u48 48) u112 112),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z6915 u116 116),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,Z3319⟩,⟨⟨Z517,(R (R Z5037 u48 48) u112 112),Z517,Z517⟩,⟨(R u96 Z1640 96),(R Z6168 u74 74),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u62 Z2368 62),(R (R Z7133 u28 28) u74 74),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3572⟩,⟨⟨(R u71 Z733 71),(R Z5426 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1829,Z6484,Z1829,Z1829⟩,⟨(R u20 Z2675 20),Z7495,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4739 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1074 u93 93),Z5711,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u71 Z2012 71),Z6814,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7813 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4932,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5906,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2242,(R Z6961 u28 28),Z2242,Z2242⟩,Z3373⟩,⟨⟨Z555,(R Z5223 u93 93),Z555,Z555⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6244,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R Z2450 u112 112) u127 127),Z7221,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3632⟩,⟨⟨(R u96 Z787 96),(R (R Z5474 u48 48) u112 112),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1855,(R (R Z6564 u28 28) u116 116),Z1855,Z1855⟩,⟨Z2757,Z7561,Z2757,Z2757⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4802 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1115,Z5738,Z1115,Z1115⟩,⟨(R u120 Z2059 120),(R Z6854 u116 116),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z362 71),(R Z4971 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1381,Z6008,Z1381,Z1381⟩,⟨Z2282,(R Z7029 u116 116),Z2282,Z2282⟩,Z3422⟩,⟨⟨Z632,Z5258,Z632,Z632⟩,⟨Z1743,Z6316,Z1743,Z1743⟩,⟨(R u121 Z2550 121),Z7303,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3696⟩,⟨⟨(R u65 Z856 65),(R Z5524 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,Z6672,Z1897,Z1897⟩,⟨(R u126 Z2806 126),(R Z7596 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4100⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4852 u48 48) u76 76) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),Z5774,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2121 121),(R Z6886 u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u65 Z427 65),Z5008,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1464,Z6080,Z1464,Z1464⟩,⟨Z2326,(R Z7071 u74 74),Z2326,Z2326⟩,Z3475⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z5283,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1762,Z6404,Z1762,Z1762⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7393 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3756⟩,⟨⟨Z958,(R (R (R Z5559 u48 48) u93 93) u112 112),Z958,Z958⟩,⟨Z1937,(R Z6732 u74 74),Z1937,Z1937⟩,⟨(R u120 Z2855 120),Z7675,(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z4347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4644,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,(R (R Z5673 u48 48) u112 112),Z1032,Z1032⟩,⟨Z1974,(R Z6783 u28 28),Z1974,Z1974⟩,⟨(R u121 Z2954 121),(R Z7742 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4890 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5826,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R Z2213 u35 35),(R Z6922 u28 28),(R Z2213 u35 35),(R Z2213 u35 35)⟩,Z3324⟩,⟨⟨Z535,Z5043,Z535,Z535⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z6184,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u126 Z2391 126),(R (R Z7168 u74 74) u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3589⟩,⟨⟨(R u71 Z742 71),Z5444,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1833,Z6500,Z1833,Z1833⟩,⟨(R u20 Z2682 20),Z7506,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4745 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1079,(R (R Z5718 u48 48) u112 112),Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R Z6827 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),(R Z7851 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z334,Z4954,Z334,Z334⟩,⟨Z1358,Z5956,Z1358,Z1358⟩,⟨Z2250,Z6978,Z2250,Z2250⟩,Z3380⟩,⟨⟨Z564,(R Z5227 u93 93),Z564,Z564⟩,⟨(R u65 Z1704 65),(R Z6256 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,(R Z7236 u116 116),Z2507,Z2507⟩,Z3641⟩,⟨⟨(R u1 Z817 1),Z5482,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1870 u116 116),Z6584,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2767,Z7572,Z2767,Z2767⟩,Z3880⟩⟩,⟨⟨⟨Z163,(R Z4811 u76 76),Z163,Z163⟩,⟨(R Z1126 u94 94),Z5748,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u120 Z2072 120),Z6869,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u71 Z366 71),(R Z4975 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1389,(R Z6024 u116 116),Z1389,Z1389⟩,⟨(R Z2292 u76 76),(R (R Z7043 u28 28) u74 74),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3428⟩,⟨⟨(R Z649 u93 93),Z5262,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1750,Z6340,Z1750,Z1750⟩,⟨Z2561,(R Z7318 u116 116),Z2561,Z2561⟩,Z3716⟩,⟨⟨Z897,(R Z5534 u93 93),Z897,Z897⟩,⟨Z1905,Z6692,Z1905,Z1905⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7620,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4197 u93 93)⟩⟩,⟨⟨⟨Z247,(R Z4862 u76 76),Z247,Z247⟩,⟨(R u71 Z1163 71),(R (R Z5789 u48 48) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2128 121),(R Z6890 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3198 126)⟩,⟨⟨Z444,Z5016,Z444,Z444⟩,⟨(R Z1473 u61 61),Z6100,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2339,(R (R Z7080 u74 74) u116 116),Z2339,Z2339⟩,Z3512⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R Z5292 u48 48) u112 112),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R u99 Z1796 99),Z6428,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2620,Z7417,Z2620,Z2620⟩,Z3776⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5564 u93 93),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1951,(R (R Z6738 u28 28) u74 74),Z1951,Z1951⟩,⟨(R u120 Z2907 120),(R Z7691 u28 28),(R u120 Z2907 120),(R u120 Z2907 120)⟩,(R Z4392 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4473,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z976 20),(R Z5572 u93 93),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1957,Z6751,Z1957,Z1957⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z7708,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨Z270,(R Z4871 u76 76),Z270,Z270⟩,⟨(R u71 Z1172 71),(R (R Z5798 u48 48) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2162,(R Z6896 u74 74),Z2162,Z2162⟩,(R u63 Z3230 63)⟩,⟨⟨(R Z464 u26 26),Z5027,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1564,(R Z6120 u74 74),Z1564,Z1564⟩,⟨Z2347,(R Z7101 u74 74),Z2347,Z2347⟩,Z3524⟩,⟨⟨(R u7 Z714 7),Z5299,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u99 Z1808 99),Z6448,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u99 Z2656 99),(R Z7447 u28 28),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4668 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1048,(R (R Z5689 u48 48) u112 112),Z1048,Z1048⟩,⟨(R u7 Z1986 7),Z6795,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2959 121),(R (R Z7761 u28 28) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4925,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5845 u48 48) u112 112),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u99 Z2224 99),Z6933,(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3341⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z5212,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u1 Z1669 1),Z6212,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2412,Z7191,Z2412,Z2412⟩,Z3596⟩,⟨⟨(R u71 Z751 71),Z5456,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1838,Z6524,Z1838,Z1838⟩,⟨Z2729,Z7518,Z2729,Z2729⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4772 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1098,Z5727,Z1098,Z1098⟩,⟨Z2031,(R Z6840 u28 28),Z2031,Z2031⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u7 Z339 7),Z4960,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1366 u28 28),Z5976,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2258,Z7003,Z2258,Z2258⟩,Z3388⟩,⟨⟨Z618,(R Z5233 u93 93),Z618,Z618⟩,⟨Z1732,(R Z6288 u116 116),Z1732,Z1732⟩,⟨(R u121 Z2535 121),(R Z7288 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3672⟩,⟨⟨(R u65 Z843 65),(R (R Z5492 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1877,Z6608,Z1877,Z1877⟩,⟨(R u62 Z2780 62),(R Z7588 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z4820 u76 76) u93 93),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R (R Z5761 u48 48) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z6874,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨Z387,(R (R Z4995 u48 48) u112 112),Z387,Z387⟩,⟨(R u96 (R u90 Z1421 90) 96),Z6044,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2304,(R Z7056 u74 74),Z2304,Z2304⟩,Z3446⟩,⟨⟨Z654,(R (R Z5270 u48 48) u112 112),Z654,Z654⟩,⟨Z1755,Z6360,Z1755,Z1755⟩,⟨Z2585,Z7347,Z2585,Z2585⟩,Z3735⟩,⟨⟨(R u90 Z910 90),(R Z5543 u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1923,(R Z6713 u74 74),Z1923,Z1923⟩,⟨(R u63 Z2836 63),Z7639,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4313 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4528 u48 48) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z983 20),(R (R Z5656 u48 48) u112 112),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1963,Z6760,Z1963,Z1963⟩,⟨(R u57 Z2936 57),Z7723,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z293,(R Z4879 u76 76),Z293,Z293⟩,⟨(R u20 Z1183 20),Z5812,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z6900 u74 74),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z512,Z5032,Z512,Z512⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6136 u74 74),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u62 Z2358 62),(R Z7122 u74 74),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3534⟩,⟨⟨(R u7 Z722 7),(R Z5423 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6472,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R Z2661 u116 116),(R Z7484 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3825⟩⟩,⟨⟨⟨Z35,(R Z4734 u76 76),Z35,Z35⟩,⟨(R Z1070 u93 93),Z5700,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1997 7),Z6807,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),(R Z7792 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4929,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),Z5874,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u99 Z2233 99),Z6942,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3355⟩,⟨⟨Z550,Z5217,Z550,Z550⟩,⟨(R u65 Z1692 65),Z6232,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2440,(R Z7200 u116 116),Z2440,Z2440⟩,Z3611⟩,⟨⟨(R Z780 u48 48),(R (R Z5466 u48 48) u112 112),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u99 Z1849 99),(R Z6548 u28 28),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2738,Z7533,Z2738,Z2738⟩,Z3873⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R (R Z4777 u48 48) u76 76) u112 112),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1105,(R (R Z5733 u48 48) u112 112),Z1105,Z1105⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R Z6846 u28 28) u116 116),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z343 7),(R Z4968 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1375,(R Z5992 u28 28),Z1375,Z1375⟩,⟨Z2270,Z7022,Z2270,Z2270⟩,Z3415⟩,⟨⟨Z625,(R (R Z5251 u48 48) u112 112),Z625,Z625⟩,⟨Z1738,Z6304,Z1738,Z1738⟩,⟨(R u121 Z2544 121),Z7295,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3691⟩,⟨⟨(R u65 Z851 65),(R Z5521 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,Z6660,Z1893,Z1893⟩,⟨(R u62 Z2792 62),(R Z7593 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4064⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4839 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5769 u48 48) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2115 121),Z6880,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u1 Z404 1),(R (R Z5005 u48 48) u112 112),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1455,Z6060,Z1455,Z1455⟩,⟨(R Z2318 u61 61),(R Z7068 u74 74),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3470⟩,⟨⟨Z680,Z5275,Z680,Z680⟩,⟨Z1759,Z6392,Z1759,Z1759⟩,⟨Z2605,Z7364,Z2605,Z2605⟩,Z3750⟩,⟨⟨(R u20 Z922 20),(R Z5549 u93 93),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1927,Z6727,Z1927,Z1927⟩,⟨(R Z2848 u56 56),Z7661,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4596 u48 48) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z5665 u48 48) u112 112),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1971,Z6775,Z1971,Z1971⟩,⟨(R u57 Z2945 57),(R Z7735 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z297,(R (R (R Z4885 u48 48) u76 76) u112 112),Z297,Z297⟩,⟨(R u120 Z1212 120),(R (R Z5821 u48 48) u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2189,Z6918,Z2189,Z2189⟩,Z3320⟩,⟨⟨Z518,(R (R Z5038 u48 48) u112 112),Z518,Z518⟩,⟨(R u96 Z1649 96),Z6172,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u126 Z2380 126),(R Z7139 u74 74),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3574⟩,⟨⟨(R u71 Z736 71),(R Z5427 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1830,(R Z6488 u116 116),Z1830,Z1830⟩,⟨(R u20 Z2676 20),Z7497,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4740 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1075 u93 93),Z5712,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u71 Z2013 71),(R Z6816 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7838 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4933,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5910,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2244,Z6965,Z2244,Z2244⟩,Z3375⟩,⟨⟨Z557,(R Z5224 u93 93),Z557,Z557⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6245,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7223,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3633⟩,⟨⟨(R u96 Z798 96),Z5477,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1857,(R Z6568 u28 28),Z1857,Z1857⟩,⟨Z2758,(R Z7562 u116 116),Z2758,Z2758⟩,Z3877⟩⟩,⟨⟨⟨Z141,(R Z4805 u76 76),Z141,Z141⟩,⟨Z1118,Z5739,Z1118,Z1118⟩,⟨(R u120 Z2062 120),Z6858,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4972 u48 48) u93 93) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1384,Z6012,Z1384,Z1384⟩,⟨(R Z2289 u112 112),(R Z7032 u116 116),(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3424⟩,⟨⟨Z638,Z5259,Z638,Z638⟩,⟨Z1744,Z6320,Z1744,Z1744⟩,⟨(R u121 Z2551 121),Z7307,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3708⟩,⟨⟨Z864,(R (R (R Z5525 u48 48) u93 93) u112 112),Z864,Z864⟩,⟨Z1899,Z6680,Z1899,Z1899⟩,⟨(R u126 Z2807 126),Z7599,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4108⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4853 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),Z5775,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2123 121),(R Z6887 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u65 Z428 65),Z5010,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1469 u61 61),Z6084,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2330,(R (R Z7072 u28 28) u74 74),Z2330,Z2330⟩,Z3501⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R (R Z5285 u48 48) u112 112),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1763,Z6408,Z1763,Z1763⟩,⟨(R Z2611 u122 122),Z7405,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3757⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5560 u93 93),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1942,(R Z6733 u74 74),Z1942,Z1942⟩,⟨(R u120 Z2857 120),(R Z7676 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4652 u48 48) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1038,(R (R Z5680 u48 48) u112 112),Z1038,Z1038⟩,⟨Z1975,Z6787,Z1975,Z1975⟩,⟨(R u121 Z2955 121),(R Z7743 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4892 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u120 Z1224 120),(R (R Z5838 u48 48) u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u99 Z2217 99),Z6923,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3325⟩,⟨⟨Z538,Z5045,Z538,Z538⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z6188,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u126 Z2393 126),Z7174,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3591⟩,⟨⟨(R u71 Z745 71),Z5445,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1834,Z6504,Z1834,Z1834⟩,⟨(R u20 Z2686 20),Z7508,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4747 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1082,Z5719,Z1082,Z1082⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z6829 u28 28),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z335 7),Z4955,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1362 u28 28),(R Z5960 u74 74),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2251,Z6986,Z2251,Z2251⟩,Z3382⟩,⟨⟨Z599,(R (R (R Z5228 u48 48) u93 93) u112 112),Z599,Z599⟩,⟨Z1712,Z6260,Z1712,Z1712⟩,⟨(R u57 Z2509 57),Z7242,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3661⟩,⟨⟨(R u1 Z823 1),Z5486,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z6588,Z1871,Z1871⟩,⟨Z2769,(R Z7578 u28 28),Z2769,Z2769⟩,Z3881⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z4814 u76 76) u93 93),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R Z1127 u94 94),(R (R Z5754 u48 48) u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u120 Z2075 120),Z6870,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u71 Z367 71),(R Z4977 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1390,Z6028,Z1390,Z1390⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z7049 u74 74),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3430⟩,⟨⟨(R Z650 u93 93),Z5263,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1751,(R Z6344 u116 116),Z1751,Z1751⟩,⟨Z2566,(R Z7322 u28 28),Z2566,Z2566⟩,Z3719⟩,⟨⟨(R u90 Z899 90),(R (R (R Z5535 u48 48) u93 93) u112 112),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1919,Z6700,Z1919,Z1919⟩,⟨(R u126 Z2815 126),(R Z7621 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨Z259,(R Z4863 u76 76),Z259,Z259⟩,⟨(R u71 Z1165 71),Z5792,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,(R (R Z6891 u28 28) u74 74),Z2136,Z2136⟩,(R u126 Z3207 126)⟩,⟨⟨Z453,Z5017,Z453,Z453⟩,⟨(R u62 Z1509 62),(R Z6104 u74 74),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2342,(R Z7089 u74 74),Z2342,Z2342⟩,Z3517⟩,⟨⟨Z705,(R (R Z5293 u48 48) u112 112),Z705,Z705⟩,⟨(R u99 Z1797 99),Z6432,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R Z2634 u35 35),(R Z7421 u116 116),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3778⟩,⟨⟨(R Z969 u67 67),(R (R (R Z5566 u48 48) u93 93) u112 112),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1952,(R Z6742 u74 74),Z1952,Z1952⟩,⟨(R u120 Z2908 120),(R Z7693 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R (R (R Z4396 u48 48) u93 93) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31517 ok31517)
