import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s32231 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119856096296984) (lf 999903581619077152) (lf 90117)) (node (lf 22542605918217) (lf 954863182198259752) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871693) (lf 981896876067078220) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023651) (lf 999892582073188360) (lf 2023651) (lf 2023651))) (node (node (lf 5167489029) (lf 1116992772206690358) (lf 828759099868315690) (lf 5167489029)) (node (lf 16040583343) (lf 954857684640153644) (lf 16040583343) (lf 16040583343)) (node (lf 52232641470535) (lf 1130491476795719692) (lf 52232641470535) (lf 52232641470535)) (node (lf 3449251) (lf 675616915288408076) (lf 3449251) (lf 3449251))) (node (node (lf 14295408787) (lf 1026937269984591883) (lf 999910174259544138) (lf 14295408787)) (node (lf 32439015923739) (lf 900819988146356278) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810651) (lf 1130514568285077542) (lf 1810651) (lf 1810651)) (node (lf 3424567) (lf 675621314945531924) (lf 3424567) (lf 3424567))) (node (node (lf 10805829787) (lf 105557411708952) (lf 10805829787) (lf 10805829787)) (node (lf 7822338331541218279556) (lf 7822338327135587500096) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805726941351) (lf 101165002031112) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506533) (lf 7969786155846221561878) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1138823) (lf 109960223064104) (lf 8781397866791225835556) (lf 1138823)) (node (lf 90067113590792198824411146) (lf 963875879145439272) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 8486529211176512684116) (lf 7449731143) (lf 7449731143)) (node (lf 8121147479) (lf 118760007204872) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302673) (lf 7114014731) (lf 101166881767472) (lf 1302673)) (node (lf 11879686289) (lf 7527172396562072010796) (lf 11879686289) (lf 11879686289)) (node (lf 1777753) (lf 138001461182484) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 720652910891106316) (lf 3244303) (lf 3244303))) (node (node (lf 963857191810515078) (lf 1026940568519524363) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105565935485086) (lf 9150566945342316298294) (lf 105565935485086) (lf 105565935485086)) (node (lf 1004422578034032798) (lf 1130534360165761072) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3547567) (lf 7453205263087864905748) (lf 3547567) (lf 3547567))) (node (node (lf 10625612834976808763408) (lf 1116998268757737496) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 40136939708425) (lf 9150548936441364922432) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 82468069883912) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391859) (lf 909809593470238742) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1409392645) (lf 136347495235591) (lf 7969876235535350530084) (lf 1409392645)) (node (lf 90673421238059478307651596) (lf 1026932871938015272) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14295916739) (lf 9150612001129799385178) (lf 14295916739) (lf 14295916739)) (node (lf 13872496543863466164312) (lf 999910174259494920) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3288473613) (lf 1035933476472012864) (lf 12348686406) (lf 3288473613)) (node (lf 12349489300) (lf 8043735273822407524396) (lf 12349489300) (lf 12349489300)) (node (lf 14564384969) (lf 1130500273828397082) (lf 14564384969) (lf 14564384969)) (node (lf 3391773) (lf 747674510937079820) (lf 3391773) (lf 3391773))) (node (node (lf 10330573015638421438472) (lf 1117019160754192486) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1597507) (lf 981894675969933370) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 16844980294) (lf 15369789603) (lf 15369789603)) (node (lf 3490125) (lf 972881983049498644) (lf 3490125) (lf 3490125))) (node (node (lf 12013854883) (lf 981901273039798296) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745161) (lf 7896161336625625464904) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315497005) (lf 765699900402040840) (lf 7315497005) (lf 7315497005)) (node (lf 3416479) (lf 6272640667264605274138) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40134926082057) (lf 1035922479140667403) (lf 909828290939273254) (lf 40134926082057)) (node (lf 1433647) (lf 1117012562409111592) (lf 1433647) (lf 1433647)) (node (lf 121510330785989) (lf 137999849668616) (lf 121510330785989) (lf 121510330785989)) (node (lf 761917) (lf 828743704692031500) (lf 761917) (lf 761917))) (node (node (lf 10403094675) (lf 1026930675532202056) (lf 107757508804676) (lf 10403094675)) (node (lf 135802102669463) (lf 1116987273641803820) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610379350171) (lf 1130525562998865952) (lf 122610379350171) (lf 122610379350171)) (node (lf 3522857) (lf 882809989965053964) (lf 3522857) (lf 3522857))) (node (node (lf 1812111373) (lf 136347495235608) (lf 1812111373) (lf 1812111373)) (node (lf 97926681079912863791333380) (lf 1035947767908483130) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 129757741859012) (lf 747674506507681800) (lf 129757741859012) (lf 129757741859012)) (node (lf 3227993) (lf 828747003898052630) (lf 3227993) (lf 3227993))) (node (node (lf 30239321546787) (lf 126450951569432) (lf 30239321546787) (lf 30239321546787)) (node (lf 8043708269824413548682) (lf 9150611991234194735176) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1949932) (lf 1071946878649925640) (lf 1949932) (lf 1949932)) (node (lf 2684551179) (lf 84669375234074) (lf 2684551179) (lf 2684551179))))) (node (node (node (node (lf 155659) (lf 126452897726488) (lf 87966299504672) (lf 155659)) (node (lf 57727112241161) (lf 1116992771199516712) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472097464460) (lf 9150611993433217990732) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056403) (lf 96764002959368) (lf 2056403) (lf 2056403))) (node (node (lf 774698310208405636) (lf 109960223064122) (lf 104465954062378) (lf 774698310208405636)) (node (lf 35737416622121) (lf 1035922479140782124) (lf 35737416622121) (lf 35737416622121)) (node (lf 103367511432038939215151126) (lf 792710508083281932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178761) (lf 6272586616372495335436) (lf 3178761) (lf 3178761))) (node (node (lf 17044108140563) (lf 116557561544788) (lf 17044108140563) (lf 17044108140563)) (node (lf 11584825526706189451290) (lf 8412634131997808754742) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1810637) (lf 1130500274902138922) (lf 1810637) (lf 1810637)) (node (lf 3391803) (lf 855768601528057876) (lf 3391803) (lf 3391803))) (node (node (lf 10671579287) (lf 117653516009496) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172896167501956) (lf 8486421113790339317824) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135255434215590) (lf 81369229328392) (lf 135255434215590) (lf 135255434215590)) (node (lf 3342697) (lf 972878684648833046) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1204363) (lf 116553870016523) (lf 765702103586127908) (lf 1204363)) (node (lf 783720904639398026) (lf 105560230330408) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040845519) (lf 1117009263874359380) (lf 16040845519) (lf 16040845519)) (node (lf 974903) (lf 909834881834975240) (lf 974903) (lf 974903))) (node (node (lf 1433739) (lf 900825487650652224) (lf 882802290967740464) (lf 1433739)) (node (lf 3959873587) (lf 8412616112101741101100) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882121) (lf 138001058545686) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195157) (lf 6272631652368769122316) (lf 3195157) (lf 3195157))) (node (node (lf 18143619768341) (lf 119856096428122) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926223011888) (lf 1116992771199942710) (lf 175926223011888) (lf 175926223011888)) (node (lf 14832836769) (lf 138002266783818) (lf 14832836769) (lf 14832836769)) (node (lf 3227975) (lf 6494001592850987663380) (lf 3227975) (lf 3227975))) (node (node (lf 1335331) (lf 981894675969933336) (lf 1335331) (lf 1335331)) (node (lf 57730333745223) (lf 8486529200181396406336) (lf 57730333745223) (lf 57730333745223)) (node (lf 61030076604459) (lf 999881586956746760) (lf 61030076604459) (lf 61030076604459)) (node (lf 3252619) (lf 6125039693076896153626) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 94567328596012) (lf 1071946878650482724) (lf 11074117765)) (node (lf 97318390292621) (lf 981901273039798312) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134419) (lf 9150621013826612281444) (lf 14430134419) (lf 14430134419)) (node (lf 136905775325369) (lf 6979977224) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5435957257) (lf 105562445267008) (lf 111063023288394) (lf 5435957257)) (node (lf 1499191) (lf 8412679162496524402732) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 1130514567479771162) (lf 16711885013) (lf 16711885013)) (node (lf 3178785) (lf 7453250294686092181516) (lf 3178785) (lf 3178785))) (node (node (lf 3959644179) (lf 94560953106456) (lf 3959644179) (lf 3959644179)) (node (lf 14161584323) (lf 954875276826345530) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 1130522267282505802) (lf 1876069) (lf 1876069)) (node (lf 3260753) (lf 882786896194338836) (lf 3260753) (lf 3260753))) (node (node (lf 8338730055520019054755) (lf 1117009263874179096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14497161412) (lf 954873079279550536) (lf 14497161412) (lf 14497161412)) (node (lf 15906676941) (lf 87965628104712) (lf 15906676941) (lf 15906676941)) (node (lf 3539325) (lf 7453232287984164061210) (lf 3539325) (lf 3539325)))) (node (node (node (lf 79791760605869320014209030) (lf 100064886734902) (lf 101166210678822) (lf 79791760605869320014209030)) (node (lf 3154468903) (lf 126450951569448) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237781) (lf 16845881352) (lf 121510599237781) (lf 121510599237781)) (node (lf 1941725) (lf 7453151215494289850380) (lf 1941725) (lf 1941725))) (node (node (lf 12013723795) (lf 109960223342664) (lf 909834883848290372) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1116992771199549494) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 1130500274499485732) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3375405) (lf 909804097522712588) (lf 3375405) (lf 3375405))) (node (node (lf 10478020867438598586380) (lf 918828887084204056) (lf 10478020867438598586380) (lf 10478020867438598586380)) (node (lf 125907840311491) (lf 125351439925306) (lf 125907840311491) (lf 125907840311491)) (node (lf 129757741613220) (lf 104462999977992) (lf 129757741613220) (lf 129757741613220)) (node (lf 3473755) (lf 828750302432985110) (lf 3473755) (lf 3473755))) (node (node (lf 88859811084653856798556166) (lf 94561892663336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981897982089117834) (lf 7896161338824648720460) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1933488) (lf 104464745021448) (lf 1933488) (lf 1933488)) (node (lf 94567328481304) (lf 6272631663363885400096) (lf 94567328481304) (lf 94567328481304))))) (node (node (node (node (lf 548883) (lf 136348502523928) (lf 6272640672762163413028) (lf 548883)) (node (lf 57727649128457) (lf 119852807700520) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436465227) (lf 8043744303011894837332) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 111063023042568) (lf 1728691) (lf 1728691))) (node (node (lf 918828891447050372) (lf 117657073008698) (lf 101166479114282) (lf 918828891447050372)) (node (lf 91880723694654925561987088) (lf 7527136367765052981292) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122609976631447) (lf 104463000838156) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293449) (lf 693631313126834188) (lf 3293449) (lf 3293449))) (node (node (lf 84022336846697872777953286) (lf 981902375839809622) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 499771) (lf 8412670160794827784246) (lf 499771) (lf 499771)) (node (lf 6376087631) (lf 1130525563669954602) (lf 6376087631) (lf 6376087631)) (node (lf 3522875) (lf 7969687075554907602964) (lf 3522875) (lf 3522875))) (node (node (lf 14966579351) (lf 7114014744) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 8043735284817523802176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 693636807732150280) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457387) (lf 972881983183716374) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597587) (lf 119852807553035) (lf 792723701350400036) (lf 1597587)) (node (lf 95668988559498) (lf 963880277192015912) (lf 95668988559498) (lf 95668988559498)) (node (lf 1513254010252525584) (lf 8486529212276024311894) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 16712130791) (lf 107759119400968) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695879) (lf 954868679756480523) (lf 12752191568) (lf 1695879)) (node (lf 1466515) (lf 7822338316140471222316) (lf 1466515) (lf 1466515)) (node (lf 48933972287513) (lf 1130514567211335702) (lf 48933972287513) (lf 48933972287513)) (node (lf 3277079) (lf 738667311682322444) (lf 3277079) (lf 3277079))) (node (node (lf 48930482233367) (lf 1035953267949748324) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691389089) (lf 963875879145439290) (lf 106115691389089) (lf 106115691389089)) (node (lf 14899937440) (lf 16845881414) (lf 14899937440) (lf 14899937440)) (node (lf 3457353) (lf 7969741118750436147220) (lf 3457353) (lf 3457353))) (node (node (lf 3422871587) (lf 1117002666804314136) (lf 3422871587) (lf 3422871587)) (node (lf 57729796874309) (lf 1116998268758081600) (lf 57729796874309) (lf 57729796874309)) (node (lf 13355929156955920744490) (lf 747682203089190920) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3449251) (lf 720660607472500762) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 918828891043889196) (lf 765703203097755686) (lf 13221798021)) (node (lf 130304007577765) (lf 1117009263874179112) (lf 130304007577765) (lf 130304007577765)) (node (lf 1744981) (lf 16845881461) (lf 1744981) (lf 1744981)) (node (lf 136905708208312) (lf 130849266532360) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10805715085) (lf 918844284206678088) (lf 130854232637544) (lf 10805715085)) (node (lf 11437512780695877238806) (lf 8412697176895033917484) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794139) (lf 1130494776672829472) (lf 1794139) (lf 1794139)) (node (lf 3162407) (lf 7969786150348663422988) (lf 3162407) (lf 3162407))) (node (node (lf 86871821664394) (lf 109955994943512) (lf 86871821664394) (lf 86871821664394)) (node (lf 1613893) (lf 1117004865827602490) (lf 1613893) (lf 1613893)) (node (lf 59930430971973) (lf 16845176912) (lf 59930430971973) (lf 59930430971973)) (node (lf 3424597) (lf 81370840350740) (lf 3424597) (lf 3424597))) (node (node (lf 11611185315) (lf 117654858416152) (lf 11611185315) (lf 11611185315)) (node (lf 14497161412) (lf 8486466154184659615816) (lf 14497161412) (lf 14497161412)) (node (lf 7449960551) (lf 747687700647411720) (lf 7449960551) (lf 7449960551)) (node (lf 3441023) (lf 855777398023864346) (lf 3441023) (lf 3441023)))) (node (node (node (lf 352267) (lf 963870384875814966) (lf 972881984257458214) (lf 352267)) (node (lf 11879702695) (lf 7379517379178834346028) (lf 11879702695) (lf 11879702695)) (node (lf 990910679573217428) (lf 16844980232) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 25636552798) (lf 666609717644263436) (lf 25636552798) (lf 25636552798))) (node (node (lf 7748434236364146507923) (lf 954875280517398604) (lf 972885278631592004) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 864791191127326774) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 1130525563267301412) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522861) (lf 6124994653782087483412) (lf 3522861) (lf 3522861))) (node (node (lf 10478164998020239884300) (lf 94565113888792) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 125908377215173) (lf 7527172407557188288576) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273252903) (lf 76971182751752) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277151) (lf 6125057705276382412822) (lf 3277151) (lf 3277151))) (node (node (lf 127005875298467) (lf 954857684640038952) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336231399437) (lf 954875278302806092) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 972868784883023880) (lf 974947) (lf 974947)) (node (lf 105562176487448) (lf 828753601639006240) (lf 105562176487448) (lf 105562176487448))))) (node (node (node (node (lf 1138821) (lf 9328607272) (lf 7453232293481722200100) (lf 1138821)) (node (lf 32438613270563) (lf 136347495383080) (lf 32438613270563) (lf 32438613270563)) (node (lf 5302214727) (lf 9150548947436481200212) (lf 5302214727) (lf 5302214727)) (node (lf 958549) (lf 12348882952) (lf 958549) (lf 958549))) (node (node (lf 647215) (lf 125353654517818) (lf 7969876238833885413418) (lf 647215)) (node (lf 11879702701) (lf 8412580083304722071596) (lf 11879702701) (lf 11879702701)) (node (lf 9076798002144061571222) (lf 1130485979774369812) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244301) (lf 6125039685380314759180) (lf 3244301) (lf 3244301))) (node (node (lf 100615985488019) (lf 117654858416139) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115691372703) (lf 963870382929657910) (lf 106115691372703) (lf 106115691372703)) (node (lf 14967070927) (lf 138000521019440) (lf 14967070927) (lf 14967070927)) (node (lf 3440961) (lf 6493974571253223391252) (lf 3440961) (lf 3440961))) (node (node (lf 2214846489) (lf 954868679756480536) (lf 2214846489) (lf 2214846489)) (node (lf 1646665) (lf 9150539929242110165056) (lf 1646665) (lf 1646665)) (node (lf 57731273269289) (lf 792716001010696200) (lf 57731273269289) (lf 57731273269289)) (node (lf 3309935) (lf 882787995705966614) (lf 3309935) (lf 3309935)))) (node (node (node (lf 872488965) (lf 126450682626059) (lf 882809991575666724) (lf 872488965)) (node (lf 24741897609229) (lf 109958276907048) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 9150621006130030886998) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 122052099489800) (lf 16577781943) (lf 16577781943))) (node (node (lf 7600842271574581133446) (lf 981890277923356683) (lf 130854635896942) (lf 7600842271574581133446)) (node (lf 12416606357) (lf 8486421102795223040044) (lf 12416606357) (lf 12416606357)) (node (lf 12691900403601495359512) (lf 1130493676758532122) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3522841) (lf 855775198061051916) (lf 3522841) (lf 3522841))) (node (node (lf 48929945329673) (lf 1117018061242564708) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115624272048) (lf 1116998268757737530) (lf 106115624272048) (lf 106115624272048)) (node (lf 7181475939) (lf 16845881448) (lf 7181475939) (lf 7181475939)) (node (lf 3375437) (lf 828755799856988180) (lf 3375437) (lf 3375437))) (node (node (lf 11476967587) (lf 1026932871938015256) (lf 11476967587) (lf 11476967587)) (node (lf 57729259970569) (lf 8412634141893413404744) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742797) (lf 882790193923571720) (lf 7315742797) (lf 7315742797)) (node (lf 3187075) (lf 6272631660065350516762) (lf 3187075) (lf 3187075)))) (node (node (node (lf 319495) (lf 963864887586111532) (lf 792724800862027814) (lf 319495)) (node (lf 1062946280693907620) (lf 1117010363385823272) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 102762974726246480931749908) (lf 137999044263944) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958557) (lf 6051198665889813790732) (lf 958557) (lf 958557))) (node (node (lf 1204243) (lf 963880280480464968) (lf 118760007204934) (lf 1204243)) (node (lf 105015777091751) (lf 1026915280154820652) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287955625000986) (lf 138001461280800) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3309863) (lf 909828289194442764) (lf 3309863) (lf 3309863))) (node (node (lf 981871590588432522) (lf 119852807553048) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55531042054213) (lf 1117009263874179130) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076771388835266596) (lf 675616911396012040) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359063) (lf 972858890352525332) (lf 3359063) (lf 3359063))) (node (node (lf 15369347237) (lf 1117012562409111576) (lf 15369347237) (lf 15369347237)) (node (lf 58829979623499) (lf 981894677043822664) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911055) (lf 104464610787336) (lf 16040911055) (lf 16040911055)) (node (lf 100064886702087) (lf 972878684917268506) (lf 100064886702087) (lf 100064886702087)))) (node (node (node (lf 1400971) (lf 1026920779927552054) (lf 91266445082662) (lf 1400971)) (node (lf 12819226795) (lf 9150404810258172526636) (lf 12819226795) (lf 12819226795)) (node (lf 1761367) (lf 138004682096648) (lf 1761367) (lf 1761367)) (node (lf 3227907) (lf 6124994649384040972300) (lf 3227907) (lf 3227907))) (node (node (lf 1677893637) (lf 1035940071326973963) (lf 122052099571782) (lf 1677893637)) (node (lf 136902151184567) (lf 7896107283534492270646) (lf 136902151184567) (lf 136902151184567)) (node (lf 761947) (lf 1130500274633703462) (lf 761947) (lf 761947)) (node (lf 3260721) (lf 675621312663830548) (lf 3260721) (lf 3260721))) (node (node (lf 6375612447) (lf 963870381587218456) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289221) (lf 8412616123096857378880) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563847118798918) (lf 693635708220506120) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375461) (lf 828753600967917590) (lf 3375461) (lf 3375461))) (node (node (lf 1035927981061849222) (lf 94565113888808) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114897932) (lf 8486466156383682871372) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 811059) (lf 792726996127137800) (lf 811059) (lf 811059)) (node (lf 112159514787864) (lf 792721502327144480) (lf 112159514787864) (lf 112159514787864)))))) (node (node (node (node (node (lf 155653) (lf 125353386082328) (lf 104464342908960) (lf 155653)) (node (lf 57727112241189) (lf 981884780365135912) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062970472097464516) (lf 9150566957436944203852) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2023635) (lf 101166881308680) (lf 2023635) (lf 2023635))) (node (node (lf 5167751181) (lf 1116992772475125814) (lf 855780697632538666) (lf 5167751181)) (node (lf 1450033) (lf 963864884029112364) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 747674511809495052) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 675616916899020812) (lf 3514795) (lf 3514795))) (node (node (lf 14295408773) (lf 1035944471588290644) (lf 111057654382666) (lf 14295408773)) (node (lf 1414163272303001642) (lf 9150485880549023481910) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 14832853205) (lf 1130525563401519142) (lf 14832853205) (lf 14832853205)) (node (lf 3473719) (lf 6051225691885624573972) (lf 3473719) (lf 3473719))) (node (node (lf 10805829783) (lf 109955995090968) (lf 10805829783) (lf 10805829783)) (node (lf 8412634141899923931268) (lf 7896125303430559924288) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135255904018658) (lf 104463536914440) (lf 135255904018658) (lf 135255904018658)) (node (lf 3539301) (lf 104465953898518) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1204359) (lf 109960491499560) (lf 6494019616045590200356) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 981890277923356712) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 1026937270387376212) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 12751536136) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433745) (lf 9329000506) (lf 972881984928546864) (lf 1433745)) (node (lf 12953460881) (lf 7822320301741961707564) (lf 12953460881) (lf 12953460881)) (node (lf 48934106603593) (lf 1130522263658627092) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260687) (lf 7453205258689818394636) (lf 3260687) (lf 3260687))) (node (node (lf 963870385950048390) (lf 1026940571136852058) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 864796144030826654) (lf 1026920777712959542) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14967087321) (lf 12752191605) (lf 14967087321) (lf 14967087321)) (node (lf 3195205) (lf 7969714097152671875092) (lf 3195205) (lf 3195205))) (node (node (lf 12953329823) (lf 918844280247222296) (lf 12953329823) (lf 12953329823)) (node (lf 48933703852103) (lf 8412697187890150195264) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282128667113555558440) (lf 909809593067159560) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3424627) (lf 972859989864153110) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483134469) (lf 136348502523944) (lf 882795693897973796) (lf 2483134469)) (node (lf 90673421238057828838834188) (lf 1035940071326973992) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14295916691) (lf 9150621008329054142554) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583272) (lf 111057654333448) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5435957261) (lf 1035933476740448320) (lf 12348883014) (lf 5435957261)) (node (lf 101167016476820) (lf 8412670155297269645356) (lf 101167016476820) (lf 101167016476820)) (node (lf 16711885015) (lf 138001058578458) (lf 16711885015) (lf 16711885015)) (node (lf 3440925) (lf 6494019602851450667020) (lf 3440925) (lf 3440925))) (node (node (lf 1269787) (lf 136347495776263) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 1026930672914726970) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 138003608223814) (lf 15504007363) (lf 15504007363)) (node (lf 3178833) (lf 104463537602580) (lf 3178833) (lf 3178833))) (node (node (lf 15235080355) (lf 1026937269984591896) (lf 15235080355) (lf 15235080355)) (node (lf 99135754527523827993837576) (lf 8043735289215570313288) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1941733) (lf 792721498568917000) (lf 1941733) (lf 1941733)) (node (lf 3441021) (lf 828753601236353050) (lf 3441021) (lf 3441021)))) (node (node (node (lf 79790579942186610048679940) (lf 1035922481624170540) (lf 101166210482214) (lf 79790579942186610048679940)) (node (lf 3288719403) (lf 1035953265466703912) (lf 3288719403) (lf 3288719403)) (node (lf 121510330785941) (lf 138000118136840) (lf 121510330785941) (lf 121510330785941)) (node (lf 1711431637323710524) (lf 855765302456254476) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 12013707411) (lf 1035937874518523976) (lf 972885277557702724) (lf 12013707411)) (node (lf 105015642841239) (lf 900819985864540214) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066955) (lf 137999447556128) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195179) (lf 972881982512627724) (lf 3195179) (lf 3195179))) (node (node (lf 2214764557) (lf 94561892663320) (lf 2214764557) (lf 2214764557)) (node (lf 117111478853827) (lf 119853881704506) (lf 117111478853827) (lf 117111478853827)) (node (lf 129757741858980) (lf 765688905285599240) (lf 129757741858980) (lf 129757741858980)) (node (lf 3359067) (lf 855768601662275606) (lf 3359067) (lf 3359067))) (node (node (lf 30239724216359) (lf 1117019159478976536) (lf 30239724216359) (lf 30239724216359)) (node (lf 927853687049044106) (lf 1035937872572366920) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15973843120) (lf 765703198936973320) (lf 15973843120) (lf 15973843120)) (node (lf 9328459800) (lf 909811794104107034) (lf 9328459800) (lf 9328459800))))) (node (node (node (node (lf 286731) (lf 126450682494987) (lf 87967910117408) (lf 286731)) (node (lf 26940786647049) (lf 105557411708968) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854107422429315212) (lf 1035940071595622476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056371) (lf 12752191496) (lf 2056371) (lf 2056371))) (node (node (lf 918813498284261508) (lf 112159514787898) (lf 882806693443436586) (lf 918813498284261508)) (node (lf 35737416605737) (lf 94565114003500) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311441748119) (lf 1130500272888872972) (lf 119311441748119) (lf 119311441748119)) (node (lf 3211529) (lf 6493947545257412608012) (lf 3211529) (lf 3211529))) (node (node (lf 30238247673875) (lf 1117009264881107028) (lf 30238247673875) (lf 30238247673875)) (node (lf 1414162721943142426) (lf 9150503894947532996662) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832804045) (lf 138001058709546) (lf 14832804045) (lf 14832804045)) (node (lf 3440955) (lf 693635711173345300) (lf 3440955) (lf 3440955))) (node (node (lf 12819095707) (lf 119852807700504) (lf 12819095707) (lf 12819095707)) (node (lf 56629748359235) (lf 918839884214009920) (lf 56629748359235) (lf 56629748359235)) (node (lf 135255904018598) (lf 972858889278226440) (lf 135255904018598) (lf 135255904018598)) (node (lf 3359083) (lf 999900282413105174) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1335435) (lf 116557561364520) (lf 828759099465662500) (lf 1335435)) (node (lf 783720904639398026) (lf 1116998268757737512) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1513254010252525640) (lf 8412697199984778100822) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 7986798679) (lf 107757508788232) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695883) (lf 918839882200645643) (lf 972874283515314224) (lf 1695883)) (node (lf 3959840787) (lf 8486403088396713525292) (lf 3959840787) (lf 3959840787)) (node (lf 48934106505241) (lf 104463671926806) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162391) (lf 855774098549407756) (lf 3162391) (lf 3162391))) (node (node (lf 13745439023113) (lf 1117012562409111559) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926223011872) (lf 900825483422728250) (lf 175926223011872) (lf 175926223011872)) (node (lf 14899970264) (lf 16845832272) (lf 14899970264) (lf 14899970264)) (node (lf 3260743) (lf 828753600833699860) (lf 3260743) (lf 3260743))) (node (node (lf 2617548835) (lf 1026930672914726936) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964745) (lf 1026926275271098432) (lf 48933166964745) (lf 48933166964745)) (node (lf 13355938164705535475786) (lf 82470351585288) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3375481) (lf 6272613645666841002010) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221601413) (lf 864785690750451723) (lf 6494019617145101828134) (lf 13221601413)) (node (lf 95119232770189) (lf 1026937269984591912) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 1117018059967381604) (lf 14698569923) (lf 14698569923)) (node (lf 16712122584) (lf 999917870841004040) (lf 16712122584) (lf 16712122584))) (node (node (lf 3288604689) (lf 1116998269764829248) (lf 12348883024) (lf 3288604689)) (node (lf 1396146124410372118) (lf 8486466138791496826924) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 136903762026697) (lf 1130522264061280282) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244321) (lf 7969759128750899150860) (lf 3244321) (lf 3244321))) (node (node (lf 6107127827) (lf 100059182333976) (lf 6107127827) (lf 6107127827)) (node (lf 15235326147) (lf 981896874993221690) (lf 15235326147) (lf 15235326147)) (node (lf 59930430972003) (lf 1130525565817438282) (lf 59930430972003) (lf 59930430972003)) (node (lf 3342673) (lf 7969876226739257507860) (lf 3342673) (lf 3342673))) (node (node (lf 1351717) (lf 981902372551442456) (lf 1351717) (lf 1351717)) (node (lf 1646788) (lf 9150539933640156676168) (lf 1646788) (lf 1646788)) (node (lf 15906676909) (lf 972865486348091400) (lf 15906676909) (lf 15906676909)) (node (lf 3359103) (lf 747682205907861530) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1138699) (lf 900819990092513334) (lf 1071957877524906022) (lf 1138699)) (node (lf 7449468971) (lf 1117019159478976552) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 138001863180296) (lf 119311307415701) (lf 119311307415701)) (node (lf 16779149532) (lf 666609716033650700) (lf 16779149532) (lf 16779149532))) (node (node (lf 14161207443) (lf 109960491778120) (lf 972885277557784644) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 7379562420672666271798) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 138001058660388) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3391789) (lf 999876090070286348) (lf 3391789) (lf 3391789))) (node (node (lf 10478164998020239933460) (lf 954857684640038936) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 125908377182403) (lf 1117018059967332410) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 882782497342062600) (lf 1892455) (lf 1892455)) (node (lf 3490139) (lf 855771900197208086) (lf 3490139) (lf 3490139))) (node (node (lf 88859811120682653817520134) (lf 864785690750451752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 8043735291414593568844) (lf 1679437) (lf 1679437)) (node (lf 958563) (lf 882796790993436680) (lf 958563) (lf 958563)) (node (lf 100064618266648) (lf 7969732118148251156512) (lf 100064618266648) (lf 100064618266648))))) (node (node (node (node (lf 548899) (lf 136348770959384) (lf 6494001601647080685604) (lf 548899)) (node (lf 10920940892388331929636) (lf 125351036928040) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5436465223) (lf 8412679184486756958292) (lf 5436465223) (lf 5436465223)) (node (lf 1126035161941164210) (lf 12348686344) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 253969) (lf 119852807700491) (lf 882809991978319914) (lf 253969)) (node (lf 11215841098488869093392) (lf 7822284272944942678060) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804653068439) (lf 138001461116940) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326217) (lf 7453178237092054122508) (lf 3326217) (lf 3326217))) (node (node (lf 84023517438318590189256710) (lf 1035945571099918422) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362575917) (lf 9150539923744552026166) (lf 4362575917) (lf 4362575917)) (node (lf 6376087583) (lf 138000118644778) (lf 6376087583) (lf 6376087583)) (node (lf 3350935) (lf 6051252713483388846100) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 136347495383064) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821732469624815622) (lf 8412670166292385923136) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498665) (lf 720658405899026440) (lf 57731273498665) (lf 57731273498665)) (node (lf 3506539) (lf 999903580947988502) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1597603) (lf 119856096297000) (lf 104465954013220) (lf 1597603)) (node (lf 1417261) (lf 981894675969933352) (lf 1417261) (lf 1417261)) (node (lf 1513254010252492816) (lf 1026938369899003990) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16712130775) (lf 111055641034760) (lf 16712130775) (lf 16712130775))) (node (node (lf 1433759) (lf 963875882433953856) (lf 118760007991384) (lf 1433759)) (node (lf 12282388643) (lf 7896125292435443646508) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865689) (lf 1130525562327777302) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293463) (lf 6272640659568023879692) (lf 3293463) (lf 3293463))) (node (node (lf 48929945346057) (lf 125351439925259) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691323553) (lf 981890277923356730) (lf 106115691323553) (lf 106115691323553)) (node (lf 14765719712) (lf 138002266832970) (lf 14765719712) (lf 14765719712)) (node (lf 3195211) (lf 8191102047635353419796) (lf 3195211) (lf 3195211))) (node (node (lf 6644097059) (lf 954875276826345496) (lf 6644097059) (lf 6644097059)) (node (lf 44535120437257) (lf 7822338331533634011208) (lf 44535120437257) (lf 44535120437257)) (node (lf 13355938164155175485482) (lf 765696601867108360) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3473785) (lf 7453205266386399789082) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1105927) (lf 918828891312324652) (lf 8781415882289246978086) (lf 1105927)) (node (lf 130304007577741) (lf 981902372551442472) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726248130400632900) (lf 137998104625160) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16711876792) (lf 5534689831825006821388) (lf 16711876792) (lf 16711876792))) (node (node (lf 11879456909) (lf 918844280247222283) (lf 107764890779716) (lf 11879456909)) (node (lf 1396180759362191382) (lf 981879283881033772) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 52233044189211) (lf 1130496975696117792) (lf 52233044189211) (lf 52233044189211)) (node (lf 3211559) (lf 792710507210866700) (lf 3211559) (lf 3211559))) (node (node (lf 981871590588432522) (lf 112155286634520) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55531042021443) (lf 963886874261880890) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731139018789) (lf 138003608305758) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473749) (lf 909808493958610964) (lf 3473749) (lf 3473749))) (node (node (lf 125905692565667) (lf 1117010363385823256) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 963880278534307912) (lf 1663051) (lf 1663051)) (node (lf 61030076833871) (lf 765702099425329160) (lf 61030076833871) (lf 61030076833871)) (node (lf 3506559) (lf 7453277323980437848090) (lf 3506559) (lf 3506559)))) (node (node (node (lf 614411) (lf 963870385144250422) (lf 999903582021730342) (lf 614411)) (node (lf 12819243183) (lf 7527091331768779194412) (lf 12819243183) (lf 12819243183)) (node (lf 972894631594852500) (lf 138003205521416) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3162371) (lf 8781316788803793485836) (lf 3162371) (lf 3162371))) (node (node (lf 1220629) (lf 981896878281670732) (lf 111056043720774) (lf 1220629)) (node (lf 9076653868811560468630) (lf 9150449851752004452406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 137999715991588) (lf 1810525) (lf 1810525)) (node (lf 3178801) (lf 6493929535256949604372) (lf 3178801) (lf 3178801))) (node (node (lf 1302559) (lf 1116987273641295896) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 7822320312737077985344) (lf 117111478853765) (lf 117111478853765)) (node (lf 56631493189671) (lf 999876089398525960) (lf 56631493189671) (lf 56631493189671)) (node (lf 3318163) (lf 7969732112650693017622) (lf 3318163) (lf 3318163))) (node (node (lf 127005875364007) (lf 981879282806915112) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 9150539935839179931724) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 999890383049900040) (lf 974931) (lf 974931)) (node (lf 105557411430411) (lf 7969741125347505913888) (lf 105557411430411) (lf 105557411430411))))) (node (node (node (node (lf 1204357) (lf 105562176487464) (lf 7969741127546529169444) (lf 1204357)) (node (lf 58827831877675) (lf 900825483422728232) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 8412697198885266473044) (lf 6375989323) (lf 6375989323)) (node (lf 2023543) (lf 107764890763272) (lf 2023543) (lf 2023543))) (node (node (lf 81605370723245044590002182) (lf 126450682773515) (lf 882798992432857130) (lf 81605370723245044590002182)) (node (lf 12953460911) (lf 8486367059599694495788) (lf 12953460911) (lf 12953460911)) (node (lf 1108004270019068054) (lf 1130488178797658132) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3326221) (lf 6272613637970259607564) (lf 3326221) (lf 3326221))) (node (node (lf 118209782145171) (lf 117657073172566) (lf 118209782145171) (lf 118209782145171)) (node (lf 864796144030826654) (lf 9150548930943806783542) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14967070879) (lf 1130514568956166192) (lf 14967070879) (lf 14967070879)) (node (lf 3473729) (lf 828750302298767380) (lf 3473729) (lf 3473729))) (node (node (lf 4362346527) (lf 963875879145439256) (lf 4362346527) (lf 4362346527)) (node (lf 44535120453701) (lf 8412679173491640680512) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500738633) (lf 101165136265224) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342703) (lf 7969876227838769135638) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1409359877) (lf 126453166161960) (lf 972881984123240484) (lf 1409359877)) (node (lf 26941055082509) (lf 1117002666804314152) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 1117010363385987158) (lf 6107619411) (lf 6107619411)) (node (lf 16577650871) (lf 6979895304) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187857) (lf 1026926277217255488) (lf 909834889216999492) (lf 1187857)) (node (lf 12013838485) (lf 918828889097732140) (lf 12013838485) (lf 12013838485)) (node (lf 14564384981) (lf 1130494776270176282) (lf 14564384981) (lf 14564384981)) (node (lf 3195163) (lf 747674508655378444) (lf 3195163) (lf 3195163))) (node (node (lf 48930482233353) (lf 126450951569419) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115624272032) (lf 918844280247222330) (lf 106115624272032) (lf 106115624272032)) (node (lf 7181492323) (lf 138004682752110) (lf 7181492323) (lf 7181492323)) (node (lf 3391821) (lf 7969786154746709934100) (lf 3391821) (lf 3391821))) (node (node (lf 12013838499) (lf 112157300195352) (lf 12013838499) (lf 12013838499)) (node (lf 57730333810761) (lf 8486421118188385828936) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315742765) (lf 84667093172232) (lf 7315742765) (lf 7315742765)) (node (lf 3219847) (lf 6493992588950267789338) (lf 3219847) (lf 3219847)))) (node (node (node (lf 581639) (lf 981879282806915083) (lf 104465954029606) (lf 581639)) (node (lf 1062946280693907596) (lf 1026940568519524392) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 102762974726248130400518164) (lf 87968782221320) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958525) (lf 6124985642184786214924) (lf 958525) (lf 958525))) (node (node (lf 1543675923) (lf 981894678989979720) (lf 12751536198) (lf 1543675923)) (node (lf 105015777091735) (lf 9150611975841031946284) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287955624935450) (lf 137999447277600) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3326247) (lf 101164465651724) (lf 3326247) (lf 3326247))) (node (node (lf 2214813717) (lf 125351036780568) (lf 2214813717) (lf 2214813717)) (node (lf 55531042086981) (lf 1035945568885194810) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304034852) (lf 693631310173929480) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3424599) (lf 999880488116797460) (lf 3424599) (lf 3424599))) (node (node (lf 15369281669) (lf 1035953265466703896) (lf 15369281669) (lf 15369281669)) (node (lf 99739700883462732043010058) (lf 9150566955237920948296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911023) (lf 972867685371379720) (lf 16040911023) (lf 16040911023)) (node (lf 136348770959367) (lf 999900282681540634) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 1663115) (lf 1035927976698888203) (lf 972868785957175334) (lf 1663115)) (node (lf 16040452267) (lf 864785690750566444) (lf 16040452267) (lf 16040452267)) (node (lf 52232775721031) (lf 666609718516678668) (lf 52232775721031) (lf 52232775721031)) (node (lf 3252619) (lf 828744804203675660) (lf 3252619) (lf 3252619))) (node (node (lf 5704458261) (lf 112157300195339) (lf 6979977286) (lf 5704458261)) (node (lf 16711688377) (lf 8043681236124437119030) (lf 16711688377) (lf 16711688377)) (node (lf 6241820749) (lf 138001058676774) (lf 6241820749) (lf 6241820749)) (node (lf 3309873) (lf 7453160227091591118868) (lf 3309873) (lf 3309873))) (node (node (lf 2080595991) (lf 981884780365135896) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311429) (lf 8486403099391829803072) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214782563847118798886) (lf 720657306387382280) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391845) (lf 855775198732140566) (lf 3391845) (lf 3391845))) (node (node (lf 1035927981531652230) (lf 1116987273641295912) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130305886871749) (lf 963882477557563468) (lf 130305886871749) (lf 130305886871749)) (node (lf 679987) (lf 101166478606344) (lf 679987) (lf 679987)) (node (lf 116557292929048) (lf 972878685319921696) (lf 116557292929048) (lf 116557292929048)))))) (node (node (node (node (node (lf 286725) (lf 125351036649483) (lf 882793492593016864) (lf 286725)) (node (lf 26940786663433) (lf 1026920777309929512) (lf 26940786663433) (lf 26940786663433)) (node (lf 990904631520952460) (lf 8486529206778466173004) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023603) (lf 104465416192008) (lf 2023603) (lf 2023603))) (node (node (lf 81000834017446539126980612) (lf 105557411708939) (lf 7969786166841337839658) (lf 81000834017446539126980612)) (node (lf 26941189365801) (lf 981879282807029804) (lf 26941189365801) (lf 26941189365801)) (node (lf 65426780905495) (lf 1130494775330652172) (lf 65426780905495) (lf 65426780905495)) (node (lf 3547567) (lf 6051225687487578062860) (lf 3547567) (lf 3547567))) (node (node (lf 116558232961156) (lf 1035944469373550603) (lf 118754235842640) (lf 116558232961156)) (node (lf 1414163272303001626) (lf 7822338321638029361206) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 14832853197) (lf 137999850209318) (lf 14832853197) (lf 14832853197)) (node (lf 3522871) (lf 6125012668180596998164) (lf 3522871) (lf 3522871))) (node (node (lf 12819112095) (lf 112155286781976) (lf 12819112095) (lf 12819112095)) (node (lf 8412670170696942895236) (lf 8043699256020504772672) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720846502) (lf 882786895388639240) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457383) (lf 101165136658454) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335431) (lf 112159514787880) (lf 855777398694952996) (lf 1335431)) (node (lf 90068884532267570048622602) (lf 1026926274868150312) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972619) (lf 9150611997831264501844) (lf 14966972619) (lf 14966972619)) (node (lf 974951) (lf 130854635290632) (lf 974951) (lf 974951))) (node (node (lf 1695889) (lf 136347495383051) (lf 104465416650800) (lf 1695889)) (node (lf 864788446912544912) (lf 7896107278036934131756) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882133) (lf 1130488178931875862) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293455) (lf 7969714092754625363980) (lf 3293455) (lf 3293455))) (node (node (lf 963870386419851398) (lf 1035947767908483083) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015575691422) (lf 9150611981338590085174) (lf 105015575691422) (lf 105015575691422)) (node (lf 14967087265) (lf 16845881528) (lf 14967087265) (lf 14967087265)) (node (lf 3162439) (lf 720657311219318804) (lf 3162439) (lf 3162439))) (node (node (lf 12953329809) (lf 954873077803057176) (lf 12953329809) (lf 12953329809)) (node (lf 57729796874311) (lf 981890278997311552) (lf 57729796874311) (lf 57729796874311)) (node (lf 61030211084331) (lf 82468740972552) (lf 61030211084331) (lf 61030211084331)) (node (lf 3506547) (lf 999881587628425238) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4630618117) (lf 136348770959400) (lf 90165322760228) (lf 4630618117)) (node (lf 90673421238059478307602444) (lf 112157300195368) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698602707) (lf 1117012562409242714) (lf 14698602707) (lf 14698602707)) (node (lf 1693419988264583256) (lf 118753162035208) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214731785) (lf 105562176831552) (lf 130854232637510) (lf 2214731785)) (node (lf 11946721428) (lf 954857686116761644) (lf 11946721428) (lf 11946721428)) (node (lf 136903762043081) (lf 138001461231642) (lf 136903762043081) (lf 136903762043081)) (node (lf 3490077) (lf 828755799320117260) (lf 3490077) (lf 3490077))) (node (node (lf 3959676955) (lf 136347495776267) (lf 3959676955) (lf 3959676955)) (node (lf 5033746499) (lf 109958276907066) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 138004682096710) (lf 15504007331) (lf 15504007331)) (node (lf 3211601) (lf 882786895523250196) (lf 3211601) (lf 3211601))) (node (node (lf 12013887651) (lf 1035944469373550616) (lf 12013887651) (lf 12013887651)) (node (lf 99135754527527676485861384) (lf 8412670170690432434248) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1941709) (lf 101165807435784) (lf 1941709) (lf 1941709)) (node (lf 3473789) (lf 855775199000576026) (lf 3473789) (lf 3473789)))) (node (node (node (lf 79791760533807327459983364) (lf 94567328989228) (lf 972878685722574886) (lf 79791760533807327459983364)) (node (lf 3288719399) (lf 125351439925288) (lf 3288719399) (lf 3288719399)) (node (lf 117112149942421) (lf 138000520839176) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056429) (lf 7231790286609372577804) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 1035937872303685643) (lf 999906875724578884) (lf 14161191059)) (node (lf 100617327796375) (lf 981884780365168694) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066907) (lf 1130534359092019232) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260715) (lf 104463000731660) (lf 3260715) (lf 3260715))) (node (node (lf 4093911053) (lf 864785690750451736) (lf 4093911053) (lf 4093911053)) (node (lf 125907571876035) (lf 1117012562409111610) (lf 125907571876035) (lf 125907571876035)) (node (lf 125909249589412) (lf 792710503452475400) (lf 125909249589412) (lf 125909249589412)) (node (lf 3391835) (lf 6125039690877872898070) (lf 3391835) (lf 3391835))) (node (node (lf 56628540153895) (lf 136347495776280) (lf 56628540153895) (lf 56628540153895)) (node (lf 981897982156300426) (lf 9150620998433449492552) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15973843120) (lf 792724797103849480) (lf 15973843120) (lf 15973843120)) (node (lf 94567060045848) (lf 999883786651680794) (lf 94567060045848) (lf 94567060045848))))) (node (node (node (node (lf 548875) (lf 126453166161944) (lf 87967910199328) (lf 548875)) (node (lf 57727649128485) (lf 109955995090984) (lf 57727649128485) (lf 57727649128485)) (node (lf 1062970472097415308) (lf 9150621000632472748108) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1859795) (lf 107764488110088) (lf 1859795) (lf 1859795))) (node (node (lf 7527046280383705464964) (lf 116557292929082) (lf 909828291207708714) (lf 7527046280383705464964)) (node (lf 26941055115281) (lf 1116987273641410604) (lf 26941055115281) (lf 26941055115281)) (node (lf 122610110881943) (lf 101164465954828) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227913) (lf 828747003226963980) (lf 3227913) (lf 3227913))) (node (node (lf 30238650343447) (lf 1117009265149542484) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362575931) (lf 7896161326730020814902) (lf 4362575931) (lf 4362575931)) (node (lf 1826911) (lf 138001461362730) (lf 1826911) (lf 1826911)) (node (lf 3473723) (lf 7453178241490100633620) (lf 3473723) (lf 3473723))) (node (node (lf 14966579355) (lf 125351036928024) (lf 14966579355) (lf 14966579355)) (node (lf 56630687899719) (lf 9150503900445091135552) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365720846502) (lf 999880487445102600) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391851) (lf 101165136936982) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597579) (lf 117656804573224) (lf 855780697229885476) (lf 1597579)) (node (lf 95669055742090) (lf 918844280247222312) (lf 95669055742090) (lf 95669055742090)) (node (lf 12396576851988690042896) (lf 8486484176279750525014) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986798647) (lf 972885277557686280) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302663) (lf 918839886428602432) (lf 107764891713604) (lf 1302663)) (node (lf 1499315) (lf 900814490588217388) (lf 1499315) (lf 1499315)) (node (lf 66526426882073) (lf 138001461198870) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211543) (lf 7453223273088327909388) (lf 3211543) (lf 3211543))) (node (node (lf 48929945346069) (lf 1117012563684425818) (lf 48929945346069) (lf 48929945346069)) (node (lf 1441187618913386528) (lf 918839882200645690) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 122060556402848) (lf 138003608961118) (lf 122060556402848) (lf 122060556402848)) (node (lf 3293511) (lf 747678906701889556) (lf 3293511) (lf 3293511))) (node (node (lf 2885984291) (lf 1035937872303685656) (lf 2885984291) (lf 2885984291)) (node (lf 57729259986953) (lf 9150611986836148224064) (lf 57729259986953) (lf 57729259986953)) (node (lf 13355938164705535475754) (lf 720660604922314760) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3408249) (lf 6493974574551758274586) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074183301) (lf 900814492534374444) (lf 828755801064947750) (lf 11074183301)) (node (lf 130303739125901) (lf 1035944469373550632) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698569875) (lf 1117019159479009382) (lf 14698569875) (lf 14698569875)) (node (lf 16712122552) (lf 118754235842568) (lf 16712122552) (lf 16712122552))) (node (node (lf 5436088337) (lf 1116998270033264704) (lf 118759604682840) (lf 5436088337)) (node (lf 1396180759362289702) (lf 963864885371519020) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 16711885001) (lf 137999044902938) (lf 16711885001) (lf 16711885001)) (node (lf 3277089) (lf 765688909446594572) (lf 3277089) (lf 3277089))) (node (node (lf 6107389979) (lf 3892641816) (lf 6107389979) (lf 6107389979)) (node (lf 14161633475) (lf 1026932871938015290) (lf 14161633475) (lf 14161633475)) (node (lf 57731139264581) (lf 1130534361910591562) (lf 57731139264581) (lf 57731139264581)) (node (lf 3375445) (lf 81369229738004) (lf 3375445) (lf 3375445))) (node (node (lf 55528357437477) (lf 1026938369496236056) (lf 55528357437477) (lf 55528357437477)) (node (lf 14497161412) (lf 8043744296414825070664) (lf 14497161412) (lf 14497161412)) (node (lf 15906480301) (lf 999887084514967560) (lf 15906480301) (lf 15906480301)) (node (lf 3383707) (lf 6494019610548032061466) (lf 3383707) (lf 3383707)))) (node (node (node (lf 106507) (lf 918834388870463542) (lf 104464745283622) (lf 106507)) (node (lf 7449468967) (lf 136347495776296) (lf 7449468967) (lf 7449468967)) (node (lf 121510330671253) (lf 16844898312) (lf 121510330671253) (lf 121510330671253)) (node (lf 210014640652382) (lf 7969660049559096819724) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12013756563) (lf 1117002667811340360) (lf 999906875724660804) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 7822284278442500816950) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 138001461313572) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3440941) (lf 5682272796012252938260) (lf 3440941) (lf 3440941))) (node (node (lf 10478164998020239933452) (lf 963864884028997656) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 117111747322053) (lf 1117019159478976570) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029942616135) (lf 76970511663112) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539291) (lf 7969714098252183502870) (lf 3539291) (lf 3539291))) (node (node (lf 88859811120685952419553286) (lf 900814488306286632) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921925) (lf 8412670172889455689804) (lf 44535388921925) (lf 44535388921925)) (node (lf 958547) (lf 91264163037192) (lf 958547) (lf 958547)) (node (lf 9060171800) (lf 738678306798600224) (lf 9060171800) (lf 9060171800))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567328481320) (lf 828753601907441700) (lf 77978150488493595035746308)) (node (lf 10920940892388331913224) (lf 126450682773544) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 6376005711) (lf 8486466160781729382484) (lf 6376005711) (lf 6376005711)) (node (lf 991349) (lf 118759604551688) (lf 991349) (lf 991349))) (node (node (lf 385055) (lf 119856096297018) (lf 104465013801002) (lf 385055)) (node (lf 11215908654132681310224) (lf 7896071249239915102252) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1108007568621101266) (lf 1130514566540247052) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3178765) (lf 7969687071156861091852) (lf 3178765) (lf 3178765))) (node (node (lf 84023517546408279848181766) (lf 1035945568885194763) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 532541) (lf 8412679167994082541622) (lf 532541) (lf 532541)) (node (lf 12913148743045081579550) (lf 1130534359763107882) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375425) (lf 6125039689778361270292) (lf 3375425) (lf 3375425))) (node (node (lf 8191210140627843104918) (lf 900825483422728216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98531217821735768226848774) (lf 8486457142587358347328) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755017) (lf 747680004065902600) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539307) (lf 882787995034877974) (lf 3539307) (lf 3539307)))) (node (node (node (lf 7158066364012550996100) (lf 125353654517800) (lf 999900283352629284) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 1026930672914726952) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 9150611998930776129622) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 5369282568) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695903) (lf 963875879145439243) (lf 122058542874718) (lf 1695903)) (node (lf 12282388627) (lf 8043699245025388494892) (lf 12282388627) (lf 12282388627)) (node (lf 66526426767385) (lf 137998776467478) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326231) (lf 6494001588452941152268) (lf 3326231) (lf 3326231))) (node (node (lf 18143619751945) (lf 125353654567012) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288670369) (lf 1026926274868150330) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859683) (lf 16845881424) (lf 1859683) (lf 1859683)) (node (lf 3244363) (lf 747678908983590932) (lf 3244363) (lf 3244363))) (node (node (lf 3422904355) (lf 963882476215304216) (lf 3422904355) (lf 3422904355)) (node (lf 57730333745221) (lf 7896125307828606435400) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941613) (lf 101165404733448) (lf 1941613) (lf 1941613)) (node (lf 3506553) (lf 7969714100451206758426) (lf 3506553) (lf 3506553)))) (node (node (node (lf 73735) (lf 954857684640038923) (lf 828759099599880230) (lf 73735)) (node (lf 130303739076749) (lf 1035945568885194792) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400632852) (lf 137998641561608) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056411) (lf 5682263784414951669772) (lf 2056411) (lf 2056411))) (node (node (lf 11879587985) (lf 918844284475113544) (lf 972885284402954308) (lf 11879587985)) (node (lf 101717107957927) (lf 9150566939844758159404) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909840411) (lf 1130500274231050272) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227943) (lf 104465953816588) (lf 3227943) (lf 3227943))) (node (node (lf 119857371897994) (lf 116553870016536) (lf 119857371897994) (lf 119857371897994)) (node (lf 46734412161093) (lf 981901273039798330) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304280644) (lf 1130534363252768862) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490133) (lf 909808495569223700) (lf 3490133) (lf 3490133))) (node (node (lf 15369281699) (lf 1026940568519524376) (lf 15369281699) (lf 15369281699)) (node (lf 50032947060803) (lf 9150548940839411433544) (lf 50032947060803) (lf 50032947060803)) (node (lf 7449927727) (lf 792723697592205320) (lf 7449927727) (lf 7449927727)) (node (lf 3539327) (lf 909828290133966874) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1155211) (lf 981884783653765174) (lf 91264834388006) (lf 1155211)) (node (lf 16040468655) (lf 8412535047308448284716) (lf 16040468655) (lf 16040468655)) (node (lf 990909030104334484) (lf 138003608223752) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3187075) (lf 5682272791614206427148) (lf 3187075) (lf 3187075))) (node (node (lf 1677893651) (lf 1026932871938015243) (lf 999910174259494982) (lf 1677893651)) (node (lf 12953526455) (lf 7527172402059630149686) (lf 12953526455) (lf 12953526455)) (node (lf 6241869909) (lf 1130534359360454692) (lf 6241869909) (lf 6241869909)) (node (lf 3211569) (lf 828744804740546580) (lf 3211569) (lf 3211569))) (node (node (lf 2214846491) (lf 900819985864507416) (lf 2214846491) (lf 2214846491)) (node (lf 125907571875973) (lf 7896107289032050409536) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808136231) (lf 76972793364488) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342687) (lf 738672809240461334) (lf 3342687) (lf 3342687))) (node (node (lf 819750800901554310) (lf 1026915279751708712) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132727140365) (lf 8043744298613848326220) (lf 51132727140365) (lf 51132727140365)) (node (lf 974899) (lf 91266444738568) (lf 974899) (lf 974899)) (node (lf 109960223064088) (lf 8191102054232423186464) (lf 109960223064088) (lf 109960223064088))))) (node (node (node (node (lf 1335429) (lf 105557411561483) (lf 8191102056431446442020) (lf 1335429)) (node (lf 58827831894059) (lf 918839882200645672) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 981901274113589332) (lf 7449731147) (lf 7449731147)) (node (lf 991351) (lf 12751257608) (lf 991351) (lf 991351))) (node (node (lf 1187979) (lf 126453166161978) (lf 1071950177185087530) (lf 1187979)) (node (lf 106114751766673) (lf 864785693569187884) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568621101206) (lf 1130491477332590612) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3162383) (lf 828750301761896460) (lf 3162383) (lf 3162383))) (node (node (lf 118209782210711) (lf 1117010364392734806) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565935550638) (lf 8412697182392592056374) (lf 105565935550638) (lf 105565935550638)) (node (lf 14967038159) (lf 138000521101360) (lf 14967038159) (lf 14967038159)) (node (lf 3506497) (lf 855771900062990356) (lf 3506497) (lf 3506497))) (node (node (lf 4362346521) (lf 1026926274868150296) (lf 4362346521) (lf 4362346521)) (node (lf 48933166964805) (lf 8486466149786613104704) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500738601) (lf 104463671148552) (lf 66527500738601) (lf 66527500738601)) (node (lf 3482023) (lf 82468741365782) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 9060565032) (lf 104464611344420) (lf 2483101701)) (node (lf 90671650296583557193433100) (lf 954875276826345512) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14430150867) (lf 8486529214475047567450) (lf 14430150867) (lf 14430150867)) (node (lf 1117028512710705334) (lf 130849266253832) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1140957193) (lf 1026926274868150283) (lf 107764488208452) (lf 1140957193)) (node (lf 12416491669) (lf 9150503889449974857772) (lf 12416491669) (lf 12416491669)) (node (lf 119311441764553) (lf 765696606900404250) (lf 119311441764553) (lf 119311441764553)) (node (lf 3277083) (lf 7453232280287582666764) (lf 3277083) (lf 3277083))) (node (node (lf 10330573015638421454868) (lf 126453166194790) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115624206496) (lf 954873077803057210) (lf 106115624206496) (lf 106115624206496)) (node (lf 15504023779) (lf 1130525565414785092) (lf 15504023779) (lf 15504023779)) (node (lf 3440973) (lf 792714905257377812) (lf 3440973) (lf 3440973))) (node (node (lf 15235063971) (lf 1117004865827602456) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852041) (lf 918844282260521032) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693645) (lf 738678302235164680) (lf 7315693645) (lf 7315693645)) (node (lf 3375485) (lf 855774099488931866) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1237127) (lf 981879286095626284) (lf 882806693175001126) (lf 1237127)) (node (lf 1062944631225090188) (lf 1035947767908483112) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307530437) (lf 137999446966280) (lf 119311307530437) (lf 119311307530437)) (node (lf 893021) (lf 6272559594774731063308) (lf 893021) (lf 893021))) (node (node (lf 1812127763) (lf 981894679258415176) (lf 118760007336024) (lf 1812127763)) (node (lf 101717107859607) (lf 1035922479409578028) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765561280206010400794) (lf 1130514567882424352) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3375401) (lf 999900281742016524) (lf 3375401) (lf 3375401))) (node (node (lf 2214813709) (lf 126450682626072) (lf 2214813709) (lf 2214813709)) (node (lf 55531042021381) (lf 1117010363385823290) (lf 55531042021381) (lf 55531042021381)) (node (lf 125909316706469) (lf 720652908340805640) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490135) (lf 6051225692985136201750) (lf 3490135) (lf 3490135))) (node (node (lf 1026915284114751620) (lf 125351439925272) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 8486529204579442917448) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407076245678) (lf 999889283538255880) (lf 131407076245678) (lf 131407076245678)) (node (lf 2684551175) (lf 972881983452151834) (lf 2684551175) (lf 2684551175)))) (node (node (node (lf 1155085) (lf 1035927979182309430) (lf 999890383721447462) (lf 1155085)) (node (lf 12819226791) (lf 900814488306401324) (lf 12819226791) (lf 12819226791)) (node (lf 52232775720983) (lf 1130484879725854732) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260675) (lf 7231799293808627335180) (lf 3260675) (lf 3260675))) (node (node (lf 5704425477) (lf 112159515033676) (lf 118754235842630) (lf 5704425477)) (node (lf 136352328261814) (lf 8412616117599299239990) (lf 136352328261814) (lf 136352328261814)) (node (lf 761941) (lf 138001461329958) (lf 761941) (lf 761941)) (node (lf 3359031) (lf 675621313334919188) (lf 3359031) (lf 3359031))) (node (node (lf 6375596059) (lf 100062672109592) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 900825485704495168) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214755541699262988326) (lf 747678904554258440) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3424613) (lf 7969741119849947774998) (lf 3424613) (lf 3424613))) (node (node (lf 8486322024707295297670) (lf 900819985864507432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 9150548943038434689100) (lf 112713566560397) (lf 112713566560397)) (node (lf 13651122103079349665842) (lf 104465013489672) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 117656804573208) (lf 999900283084193824) (lf 117656804573208) (lf 117656804573208)))))) (node (node (node (node (node (lf 548869) (lf 125353654517784) (lf 882793493264105504) (lf 548869)) (node (lf 57727649128487) (lf 100062672109608) (lf 57727649128487) (lf 57727649128487)) (node (lf 1062962225558880396) (lf 1026932872340865100) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056419) (lf 972874282441244680) (lf 2056419) (lf 2056419))) (node (node (lf 112711552868493) (lf 105562444922938) (lf 792726999885283370) (lf 112711552868493)) (node (lf 35737416622125) (lf 1026915279751823404) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511432038939215151174) (lf 1130496974353940492) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3383707) (lf 6125012663782550487052) (lf 3383707) (lf 3383707))) (node (node (lf 1237015) (lf 116555346771979) (lf 122052770775120) (lf 1237015)) (node (lf 1414163272302936090) (lf 8043699250522946633782) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 1810645) (lf 1130534359494672422) (lf 1810645) (lf 1810645)) (node (lf 3359035) (lf 6272586620770541846548) (lf 3359035) (lf 3359035))) (node (node (lf 14966595743) (lf 116553870163992) (lf 14966595743) (lf 14966595743)) (node (lf 8412670172895966150788) (lf 8412634137495366893632) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130857387704486) (lf 81368558239752) (lf 130857387704486) (lf 130857387704486)) (node (lf 3539303) (lf 101165136740374) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1597575) (lf 116557292929064) (lf 7969759141945038684196) (lf 1597575)) (node (lf 96218878664867) (lf 1035933474257109032) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040714443) (lf 9150621005030519259220) (lf 16040714443) (lf 16040714443)) (node (lf 974935) (lf 107756837699592) (lf 974935) (lf 974935))) (node (node (lf 1302667) (lf 136348770959418) (lf 7969876242132420296752) (lf 1302667)) (node (lf 1466419) (lf 8043681230626878980140) (lf 1466419) (lf 1466419)) (node (lf 48934106603545) (lf 1130491477466808342) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326223) (lf 720652913172807692) (lf 3326223) (lf 3326223))) (node (node (lf 7896026205551422750854) (lf 119853881704459) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1581121) (lf 9150620988537844842550) (lf 1581121) (lf 1581121)) (node (lf 14967054497) (lf 16845832262) (lf 14967054497) (lf 14967054497)) (node (lf 3211591) (lf 6272640663966070390804) (lf 3211591) (lf 3211591))) (node (node (lf 105563922088080) (lf 963880277192015896) (lf 105563922088080) (lf 105563922088080)) (node (lf 44535120453641) (lf 9150566950839874437184) (lf 44535120453641) (lf 44535120453641)) (node (lf 59930564976683) (lf 972859988789870600) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539315) (lf 6051252716781923729434) (lf 3539315) (lf 3539315)))) (node (node (node (lf 10000375941) (lf 819749699509993516) (lf 972867686445547556) (lf 10000375941)) (node (lf 97318390292645) (lf 1117004865827602472) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134467) (lf 1035953265735155812) (lf 14430134467) (lf 14430134467)) (node (lf 1693419988130267224) (lf 122052099571720) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 3288473609) (lf 105560230330379) (lf 111063023091786) (lf 3288473609)) (node (lf 12349374612) (lf 9150539918246993887276) (lf 12349374612) (lf 12349374612)) (node (lf 14564368585) (lf 137999044624410) (lf 14564368585) (lf 14564368585)) (node (lf 3522845) (lf 855777397084340236) (lf 3522845) (lf 3522845))) (node (node (lf 6107160603) (lf 136348770959466) (lf 6107160603) (lf 6107160603)) (node (lf 13624713411) (lf 1117002666804314170) (lf 13624713411) (lf 13624713411)) (node (lf 1035953273856082082) (lf 138002265931850) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244369) (lf 7453367392674450538516) (lf 3244369) (lf 3244369))) (node (node (lf 15235113123) (lf 116555346771992) (lf 15235113123) (lf 15235113123)) (node (lf 14497161412) (lf 8486457146985404858440) (lf 14497161412) (lf 14497161412)) (node (lf 1941677) (lf 104464342319112) (lf 1941677) (lf 1941677)) (node (lf 3506557) (lf 747682205236772890) (lf 3506557) (lf 3506557)))) (node (node (node (lf 79791760605864921497911300) (lf 1116987274916986924) (lf 999900283486847014) (lf 79791760605864921497911300)) (node (lf 7449485359) (lf 1117018059967332392) (lf 7449485359) (lf 7449485359)) (node (lf 121510599237829) (lf 16845832200) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056413) (lf 666609715362562060) (lf 2056413) (lf 2056413))) (node (node (lf 10403111059) (lf 1035937874786959432) (lf 107759119417412) (lf 10403111059)) (node (lf 105015642742935) (lf 1026920777309962294) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245001371) (lf 1130494776941264932) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326251) (lf 8191264172823892541452) (lf 3326251) (lf 3326251))) (node (node (lf 6241394701) (lf 900814488306286616) (lf 6241394701) (lf 6241394701)) (node (lf 117111747289283) (lf 1035953265466703930) (lf 117111747289283) (lf 117111747289283)) (node (lf 1062975421309026468) (lf 101164465094664) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3440987) (lf 6493974572352735019030) (lf 3440987) (lf 3440987))) (node (node (lf 88858040197222780681601030) (lf 819749693805658152) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 981896882577490058) (lf 1117002666804592712) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1949872) (lf 101166210138120) (lf 1949872) (lf 1949872)) (node (lf 94560952975371) (lf 6125057710773940551712) (lf 94560952975371) (lf 94560952975371))))) (node (node (node (node (lf 286739) (lf 9329000472) (lf 999887085186564128) (lf 286739)) (node (lf 57727112224777) (lf 116553870164008) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 1117004865827848268) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 12348604424) (lf 1859763) (lf 1859763))) (node (node (lf 918828891648401546) (lf 116557561364538) (lf 101166478917674) (lf 918828891648401546)) (node (lf 35737416605713) (lf 7379562415175108132908) (lf 35737416605713) (lf 35737416605713)) (node (lf 135804250415255) (lf 138001058463756) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260681) (lf 855768600991186956) (lf 3260681) (lf 3260681))) (node (node (lf 47832447000599) (lf 981902375571374166) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124077) (lf 8043735279319965663286) (lf 4094124077) (lf 4094124077)) (node (lf 6376087639) (lf 1130514568553513002) (lf 6376087639) (lf 6376087639)) (node (lf 3506491) (lf 693635711844433940) (lf 3506491) (lf 3506491))) (node (node (lf 12819095703) (lf 126450682773528) (lf 12819095703) (lf 12819095703)) (node (lf 98530627489893313900199942) (lf 7896161332227578953792) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755045) (lf 81370839941128) (lf 66527500755045) (lf 66527500755045)) (node (lf 3441003) (lf 104463671541782) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1335443) (lf 117657073008680) (lf 7969786163542802956324) (lf 1335443)) (node (lf 94569476931722) (lf 954873077803057192) (lf 94569476931722) (lf 94569476931722)) (node (lf 12396576851988690042896) (lf 9150566962934502342742) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986667575) (lf 999906875724562440) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433735) (lf 954868683179196480) (lf 12752191558) (lf 1433735)) (node (lf 1466531) (lf 9150485875051465343020) (lf 1466531) (lf 1466531)) (node (lf 66526426865737) (lf 137998776188950) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227927) (lf 7969732107153134878732) (lf 3227927) (lf 3227927))) (node (node (lf 18143619768329) (lf 1035953265466703883) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691389105) (lf 954868679756480570) (lf 106115691389105) (lf 106115691389105)) (node (lf 14899970208) (lf 138001864179780) (lf 14899970208) (lf 14899970208)) (node (lf 3342663) (lf 7453232284685629177876) (lf 3342663) (lf 3342663))) (node (node (lf 2886000675) (lf 109958276907032) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852101) (lf 9150620994035402981440) (lf 48933703852101) (lf 48933703852101)) (node (lf 13355938164705535279146) (lf 738675003700232200) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3424633) (lf 855771900465643546) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221666949) (lf 900814492802809900) (lf 765703200816054310) (lf 13221666949)) (node (lf 97318390243469) (lf 116555346772008) (lf 97318390243469) (lf 97318390243469)) (node (lf 8043744303020015894674) (lf 137999045009434) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905708208312) (lf 122052770775048) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 5436219409) (lf 918844280247222279) (lf 122058139566174) (lf 5436219409)) (node (lf 1396180759362289686) (lf 9150548925446248644652) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1117012018962530504) (lf 1130534358689366042) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3195173) (lf 855780695619272716) (lf 3195173) (lf 3195173))) (node (node (lf 85232590957989897410068490) (lf 105557411561496) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235375299) (lf 112157300195386) (lf 15235375299) (lf 15235375299)) (node (lf 59930162520133) (lf 138003608223824) (lf 59930162520133) (lf 59930162520133)) (node (lf 3391829) (lf 972858889278636052) (lf 3391829) (lf 3391829))) (node (node (lf 10773096719422698307588) (lf 1035945568885194776) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1769673) (lf 8412679177889687191624) (lf 1769673) (lf 1769673)) (node (lf 1957999) (lf 87967909806088) (lf 1957999) (lf 1957999)) (node (lf 3408255) (lf 828755800259641370) (lf 3408255) (lf 3408255)))) (node (node (node (lf 221195) (lf 954863185889493046) (lf 909831589474156582) (lf 221195)) (node (lf 11879702699) (lf 819749694074175532) (lf 11879702699) (lf 11879702699)) (node (lf 990910679573217476) (lf 138002265882632) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 25636552814) (lf 8191020978444014092300) (lf 25636552814) (lf 25636552814))) (node (node (lf 14161240211) (lf 1117002668079775816) (lf 107759119499332) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 7896071254737473241142) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224362949183415074970) (lf 1130514568150859812) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3457325) (lf 5903633724897170210836) (lf 3457325) (lf 3457325))) (node (node (lf 10478164998019837231116) (lf 1026915279751708696) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 125907840344261) (lf 136347495776314) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029942616103) (lf 909804095508938760) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244383) (lf 720658410730946582) (lf 3244383) (lf 3244383))) (node (node (lf 88859811120685952352403462) (lf 918828887084204072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921869) (lf 8486457149184428113996) (lf 44535388921869) (lf 44535388921869)) (node (lf 958515) (lf 91264834125832) (lf 958515) (lf 958515)) (node (lf 9328607256) (lf 6494001599448057430048) (lf 9328607256) (lf 9328607256))))) (node (node (node (node (lf 1106053) (lf 100064886702120) (lf 747687702794911780) (lf 1106053)) (node (lf 1400875) (lf 7114014760) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 963886875604074580) (lf 7449747535) (lf 7449747535)) (node (lf 958565) (lf 122058139484168) (lf 958565) (lf 958565))) (node (node (lf 647199) (lf 125351036928011) (lf 1071961176328224810) (lf 647199)) (node (lf 106114751783085) (lf 8043645201829859950636) (lf 106114751783085) (lf 106114751783085)) (node (lf 999917878962176150) (lf 1130525561656688652) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3195149) (lf 6051252709085342334988) (lf 3195149) (lf 3195149))) (node (node (lf 84023517546408279781031942) (lf 1035945571368353878) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 499757) (lf 8486466144289054965814) (lf 499757) (lf 499757)) (node (lf 14967070935) (lf 138001461411888) (lf 14967070935) (lf 14967070935)) (node (lf 3408193) (lf 6272613642368306118676) (lf 3408193) (lf 3408193))) (node (node (lf 1318945) (lf 918839882200645656) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 954868681233039424) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500754985) (lf 765694402843820040) (lf 66527500754985) (lf 66527500754985)) (node (lf 3285391) (lf 7453367393773962166294) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 126452897726504) (lf 101166076461092) (lf 1089541)) (node (lf 26941055131661) (lf 1035937872303685672) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839167571) (lf 1035945569153761366) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 118753161953288) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695919) (lf 963875882702389312) (lf 12752191592) (lf 1695919)) (node (lf 12416606373) (lf 8412634126500250615852) (lf 12416606373) (lf 12416606373)) (node (lf 12691760790363645214744) (lf 1130491477735243802) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3424537) (lf 828753600296828940) (lf 3424537) (lf 3424537))) (node (node (lf 48930482233365) (lf 1117018059967332363) (lf 48930482233365) (lf 48930482233365)) (node (lf 869299194036617376) (lf 105560230330426) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6913040483) (lf 138003609010270) (lf 6913040483) (lf 6913040483)) (node (lf 3342667) (lf 6494019607249497178132) (lf 3342667) (lf 3342667))) (node (node (lf 11208532131) (lf 981896874993221656) (lf 11208532131) (lf 11208532131)) (node (lf 48933166948361) (lf 8043699260418551283784) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742821) (lf 104463939616776) (lf 7315742821) (lf 7315742821)) (node (lf 3539321) (lf 720660609754202138) (lf 3539321) (lf 3539321)))) (node (node (node (lf 188423) (lf 954857688331354156) (lf 7969786164642314584102) (lf 188423)) (node (lf 792728653582860428) (lf 117654858416168) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974708232082422267924) (lf 137998775795720) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958573) (lf 5903624713299868942348) (lf 958573) (lf 958573))) (node (node (lf 96767761850508) (lf 954873081225707592) (lf 107764891058244) (lf 96767761850508)) (node (lf 101717107957911) (lf 8486529189186280128556) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765570287955625001034) (lf 138001058627616) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3260711) (lf 882806691430170636) (lf 3260711) (lf 3260711))) (node (node (lf 119857170497674) (lf 117653515862040) (lf 119857170497674) (lf 119857170497674)) (node (lf 55530505183301) (lf 1026937269984591930) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304280612) (lf 666609712007053320) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3539285) (lf 81370840432660) (lf 3539285) (lf 3539285))) (node (node (lf 11611185285) (lf 119853881704472) (lf 11611185285) (lf 11611185285)) (node (lf 58829040083011) (lf 8412697192288196706376) (lf 58829040083011) (lf 58829040083011)) (node (lf 13503516619794991923246) (lf 101166075904008) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 9059893259) (lf 101165405175834) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 1269899) (lf 1026920777309929483) (lf 972868784883286054) (lf 1269899)) (node (lf 11745452199) (lf 819749697295401004) (lf 11745452199) (lf 11745452199)) (node (lf 990910679573102740) (lf 16845176840) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3195139) (lf 6051207673089068548108) (lf 3195139) (lf 3195139))) (node (node (lf 5704425491) (lf 1026932874555457612) (lf 118753162035270) (lf 5704425491)) (node (lf 16711622839) (lf 7822320307239519846454) (lf 16711622839) (lf 16711622839)) (node (lf 6241869901) (lf 1130496976098770982) (lf 6241869901) (lf 6241869901)) (node (lf 3244337) (lf 855766402504769556) (lf 3244337) (lf 3244337))) (node (node (lf 2214846487) (lf 954863182198259736) (lf 2214846487) (lf 2214846487)) (node (lf 125908377247941) (lf 8043681241621995257920) (lf 125908377247941) (lf 125908377247941)) (node (lf 65427854647335) (lf 675621309442588680) (lf 65427854647335) (lf 65427854647335)) (node (lf 3514795) (lf 6272640665065582018582) (lf 3514795) (lf 3514795))) (node (node (lf 1035923583015338118) (lf 1035922479140667432) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939107644646129676) (lf 8412679180088710447180) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811091) (lf 1071947978161569800) (lf 811091) (lf 811091)) (node (lf 112159246352408) (lf 747685506053357600) (lf 112159246352408) (lf 112159246352408))))) (node (node (node (node (lf 1597573) (lf 105562444922920) (lf 747687705076613156) (lf 1597573)) (node (lf 58827831861283) (lf 954868679756480552) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989319) (lf 9150566961834990714964) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 111063425695752) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187975) (lf 9060565050) (lf 909820590197129258) (lf 1187975)) (node (lf 12953460909) (lf 9150449846254446313516) (lf 12953460909) (lf 12953460909)) (node (lf 1108007568553951382) (lf 138001058529300) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211535) (lf 855771899526119436) (lf 3211535) (lf 3211535))) (node (node (lf 819742003734659206) (lf 1117010364661170262) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105565935550622) (lf 981884781439172662) (lf 105565935550622) (lf 105565935550622)) (node (lf 14967038111) (lf 1130525564072607792) (lf 14967038111) (lf 14967038111)) (node (lf 3522881) (lf 720657308937617428) (lf 3522881) (lf 3522881))) (node (node (lf 4362346513) (lf 105560230330392) (lf 4362346513) (lf 4362346513)) (node (lf 57729259987013) (lf 963875880487796800) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731139051561) (lf 882787994900283400) (lf 57731139051561) (lf 57731139051561)) (node (lf 3359091) (lf 82470351978518) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630585349) (lf 9329000488) (lf 7453367401470543560740) (lf 4630585349)) (node (lf 90673421238059478307651620) (lf 981896874993221672) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698586323) (lf 1026940568922259546) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 111056043720712) (lf 2039929) (lf 2039929))) (node (node (lf 2214731789) (lf 1026926277485690944) (lf 107764488405060) (lf 2214731789)) (node (lf 12349489316) (lf 7896161321232462676012) (lf 12349489316) (lf 12349489316)) (node (lf 136903762043093) (lf 1130496975293464602) (lf 136903762043093) (lf 136903762043093)) (node (lf 3375389) (lf 8191102043237306908684) (lf 3375389) (lf 3375389))) (node (node (lf 10330573015638421454856) (lf 1117019159478976523) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 106115221553312) (lf 963880277192015930) (lf 106115221553312) (lf 106115221553312)) (node (lf 15369789635) (lf 138002265882694) (lf 15369789635) (lf 15369789635)) (node (lf 3457357) (lf 972878684514615316) (lf 3457357) (lf 3457357))) (node (node (lf 11476983971) (lf 963886874261880856) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874249) (lf 9150503904843137646664) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693613) (lf 747685501624123400) (lf 7315693613) (lf 7315693613)) (node (lf 3391869) (lf 7453223280784909303834) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1368199) (lf 1026915282369413164) (lf 101166210400294) (lf 1368199)) (node (lf 1062946280693858444) (lf 119853881704488) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311307530389) (lf 137999715434504) (lf 119311307530389) (lf 119311307530389)) (node (lf 892989) (lf 6493920523659648335884) (lf 892989) (lf 892989))) (node (node (lf 10134659219) (lf 1026930675263766600) (lf 122058542219358) (lf 10134659219)) (node (lf 135802102669479) (lf 9150620983040286703660) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765570287405265141786) (lf 137999447359520) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3457321) (lf 101164465848332) (lf 3457321) (lf 3457321))) (node (node (lf 6241394715) (lf 7113867288) (lf 6241394715) (lf 6241394715)) (node (lf 97926090784102505085681668) (lf 1026940568519524410) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307497435301) (lf 738667307118723080) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178841) (lf 6125012669280108625942) (lf 3178841) (lf 3178841))) (node (node (lf 1368103) (lf 1117018059967332376) (lf 1368103) (lf 1368103)) (node (lf 113813212455107) (lf 1026930673317609544) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040960177) (lf 90166933094408) (lf 16040960177) (lf 16040960177)) (node (lf 9060024344) (lf 84667764621338) (lf 9060024344) (lf 9060024344)))) (node (node (node (lf 5167521805) (lf 100064887128118) (lf 1071947978162110502) (lf 5167521805)) (node (lf 16040452263) (lf 918828887084318764) (lf 16040452263) (lf 16040452263)) (node (lf 48934106488855) (lf 1130488178260787212) (lf 48934106488855) (lf 48934106488855)) (node (lf 3318163) (lf 7453160222693544607756) (lf 3318163) (lf 3318163))) (node (node (lf 10182981044251920580612) (lf 1117004867103031372) (lf 122052770775110) (lf 10182981044251920580612)) (node (lf 33539064422427) (lf 8486403093894271664182) (lf 33539064422427) (lf 33539064422427)) (node (lf 761933) (lf 137999849930790) (lf 761933) (lf 761933)) (node (lf 3408183) (lf 7969669061156398088212) (lf 3408183) (lf 3408183))) (node (node (lf 6375596055) (lf 1116992771199516696) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172896167502018) (lf 9150485886046581620800) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143526567) (lf 792714901499052040) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457381) (lf 747680008495218710) (lf 3457381) (lf 3457381))) (node (node (lf 26940786663461) (lf 918834384642424872) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793849485) (lf 8412697194487219961932) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056439) (lf 909820588183601160) (lf 2056439) (lf 2056439)) (node (lf 119855827861528) (lf 101165808025632) (lf 119855827861528) (lf 119855827861528)))))))
set_option maxRecDepth 524288 in
private def p32231 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20f632d86fd23e647ac3e5c28124311bf666291d11959196e41f865524ba196c37e8cb68cb7257c3e5925d107a20fc32a8c9f193204dc32d82db194a1bf60c581548cb7327c50b8a07063a0aa431482cf0dfa1bfc3e687c10f561c24182865b0c8a494a64ccc99031e474416d811f01be326a64ccca523d2326264fcca914af474466147d38eba1ddc3e947cba4ba195452f926f064e0c744af81310252327c651927514ae189c28786710f961f343d5911719970bdc5364ca3999647a46515275898612ec5368a4f0c2a1874322843909ea1eb422a874f8f821d3a937d25d145249bc3059271858247a46614c9f8252330c8f48c9ea4df49cc937927124a549ce1888a16a4e3187430a87070f9a1eac322813112bd49be50b925705ea281a92eccd9198a4744656925d194204a44af526d87d234ca935c2311a1949a6186925723330ca48cc8706a4cf04bc62c526380ee498a932c18b0649498e117822d005e02cc8dd52618b1e44c292fd255067d47460c491d0a4bb01dc92dc65524b303840ab525785520c1292ac0d12391494e17d8a6ca4a347a4160513ba2763162927cad50a1e2b3a67bc26304ca33da926c18f24970b6c19251e981c247a264ec50d0a5d31fe64e924b18fa056c63f524b82c6057464d4c9d993a32dc0b08c80a48b0a0c91dc6650bd1476602e818f23b1329e91d8ca502ea329a33dc223013647d4371467580b2099c04d86a10cf61b5434e86750de64912900c07904f208b4118823303524802922d24523a549263d486d4a48f1ea4346524585920c74193829499ff108467f524380ae026c90b8116a4831f34383523f816a0c9291ec0cb018e317291dc17702f632da91cc60b0bfe06148f582ef064948de68085751a7d1a5e3dd8696a39b473414951338bfa198c899879ea46b48c433852338c2a469c918c66322661f2a8eec5fd23ba1de2917c04901111b4e0388059035e488411186d3245b1eec3715215a42a1b52907c05924411a5634e87b90d291b46025808c8cff1b4436c86750cfe1a24396920ea4571a8404d522981361a7435086750cf61a24394920fa41e019a913c7a90e5148962128520a44706a41185221835e07a290fc34509060e5a90ec4211a31474603b91d0995f01c411b80c1195d486e03180030221486633285e4a427484c04d52178d5e48563d486a0a4271a8c8ad81108df719fc37d521182f605f4659520f800e0e42657c267239e015c02d8caea41b01bc0388cbea39301d48e4520b8f721aaa904c0632397026c8e58688a40f09f402f82d903e91af63cb86bca40b0cbc901c2d90639480613280590136473c35083270cf60c7436a82c903cd47fe0bd8110a3fb1ee436846bb8f761aea8fdc1b9046147e63dc8724a3ef104c02d817d01361a7433a8743085947d63dd869ea3e706141398333064147c632a91ef80ee05528f6c0a1054947ae0c28331064147a60c591baa3cf037c08f51e58d62478e3cb86d6a3c3044403191df8d561ee434446a98f761aa28eec7cd0f3d475603c91d4a2ab01ec8aa51db8cfe1b623c6c7c10f19476616d811ea3af1b6404d867f0d49474632a91d0a3ab09e411651d3835e079a8e8c0e702b1473e14891cd81361bcc8e5c7b90d3947260238088a38f107c6a251c58142028c19251c380be09f48e0c1b703e946fe17b864ca37b017c13e81b703ed46ee32a91b980ee056288fc61d223d0c7e33285e0863b0c7c059831ca36f0a042ee80b5064146d61b687058a1611ba342c6850e0946ce25f864ea36307040e18612a35f132c32551ad88aa1d5432286838d061ed28d5c715065546a60a6816a8d0f1eac34387cb234f187433851a5832e0cfa8d1c2ad0581468631a82f70c9d467e31a82f90c9d467638e832aa33706f401a51998d0e1c528cbc7150d0e1f2c8c95195837201240ee51938c5219c28c8c32b059e463e38a918d8f9a1bf28c5c6150c894626282866aa30f043c16751858b8a19aa3d1c7a30bf9460e36187518f621d423b1c7630f9a1afa8c0c04d03b945fe3b587770e1d45f63e68762a2f7035415246818d021c041675179890e45de3a687598f9a1d628bac2a3053602e28b9c02f0062151a8b8c10f091108a613c8228a2df1324325516d8ac219a4237516b8c520b328b4c619094610dc2295167803600c41c05165947a2fcc2ce8beca2c7458c72283a51c6d458e8af8e49075238d28b0c6d10f721bca8afc3bb074638ea8aec72b22b71e5c35851598c2e156c8abc6630efa1ec43e141bd837606f43095155884a0fa28a9c5e10bd209d48a8c4290171453e072844ea29b1424204514b8c02183424c46518c6219428a4c0df0209451e284840ca28b133432951438b9a19aa8a0c42d227f1c9489ec7b90e85127624e8603092d44ee63784d518e944e622384490c2244d415f51378cc60ca43df87c10e2d44d60ed81d5006944ce3e687bca26318543218557225f1eb43bdc7c10ef544b611f912b8cc61bbc3ce87c4a2531824893c5cd224b142433551238c22180c0c4818b05d9107628884df083a19b2890c4f707b2137288fc643223b19bc88dc7ab22331f343e551178c2a1884256864482a703bc0a951158c1a180c2c4858304fe07d2889c6150c461912888c441088600d2887c2a9221b0c34181510b837e09dc0fe510983ca084a320c6150c81) (ReplayFast.packedGroup 6 0x80401e80629973323c64c8cea806f321401b8cfc9917491c37b4037942e33140378ccd018a05cc05080a700aa32e469a8ce7006e00e401e803f192633b469780890116326411983fd1a2e34cc10282650822473a642c12f018a285c0b980a1014e01541938c8505920c746458cc500de32e46668d3519ce00dc01c803d007e324c6768d2f011632641fe8d171a6608141328411239601a2673ca17198a0374037812f018a02d405380550caa019434487b90ce600541a083e91a660d146984ccd8166029c0d481af24d532e669a83a71a61322e1938c8505920c7467e4c85864e04bc0628a1702e601542e98cbb00de496c35586b10f721e5c34486a31916026c6428ce7007a018c1078d04990b031405080a700aa32e403180370072321464c808919f2092c67b4cb9942e32ec1448cf9193205746424c8b816a02cc30385ff19fe341c627c5890bb9174e09780c5142e05cc37285d31982313c65c9267197e09a400782091999313e09780c5142e05cc05a80b300aa08040d5800f243609b43b98ccf0db233d22e9c1730dca313c09780c500aa01bc92d86ab0d621ee43cb86890d461b5c2e98c8b19d200e410080628dcb04bc062820504ca003a2e9c055025e05cc92d86b10f2e1b5c35587b90d12031405a80b30ba633cc007806304da001401e86e519eb07ac2b585dc99e7080410492648dcb34549338cf48ba70154097817324b61ac43cb86e50dae1a8c03780c5016a028405981af04d2026c0f7856b054a177411982231aaa174c0c98d3a989f04bc062817301660154627806f24b61aac35887b90f2e1a2435186d7251a0814100820919d2227c6794ce982e602d40598ce9035e09a404d81ef243a15ac2ee8d20a51b04bc0628173016a02cc02a800f00c60994134826d000a00f467481eb24f615ac2ee8d14989f04bc0628a1702e602cc627800f04ca09a4660927b197d313e50b80b3040a08046278cc0a5170314944c0c919bd488e05980a723a6079c8f0d22319a5003e02a921b0ee61b640f3800f000a478290dc0550d221acc90d5215a42a07b250bc181142d499667992671a25471e1048d388de7026c34e87b90de60a526aac269035e01c435186d7013607bc2b585d30bba471c6aa51fb84e649928fac015013647d433b4d0981be0b02674cce91a1201e48fd528785b60562942c2750bb9499e0dc9266a5071ee43a18432a50301740c8848d024149fe1f48d1aa4fb037c8ec472f8e261cba93dc075049208b234ac695013549e634f809aa4ef105489ec09b086644f434e527584ea1782938c079194149be8e0832ca4d3057464c8c8ea4cf01e4123822ea40f06dc903525da48e1a6292dc0dd02211bf602f86fca4b3062c1398320844301c411052519192084c36f87b29193185446452198bb20c7a8f4c31305160cb2652c30d0651326e0bf91a7060a1f3c384c7c10e1119163228c588d371d2c389869a8c8b19146664c4f9972227e069824f054919166278c9b0c8a083c44f8cc2993301d4069824f245d313e6618c591932313c0aa864505ee32944c8899f13ca0c3466282d91976081410483291192470664f8718994b04ac09a8ca5196e060c16e8cbb040a33048d6c0d5034d32660798c9902a932860df82770461326630582f5058131460cb883c963f09c40fa4b198c862bc633187ad0f821efa36fc79d0dbd285e0c6883c913f0af465c483d8cce14ba3e5c615087212cc27a91ac8d071a0c3aa46fd84e247020aac15510790566197831c82ab055444f88a302b20af490c831d163226420acc15502b21bf46508a17132105660aa831d1322326458f415582b2055457891e9107a0cbc62887ca92fb182c16247cb95e20cbc1988cb70f964934652926712f947a669286fd02aa486415e8ca1142e25f2464c61d0c8505560ac88c902aa0c7469286fd057a328450b899e82ab055441e47078c1649420aac8c90caa0af417d91e90dfa33146508077142e2794383815506791c1e1548667066a0c4418287070e221f3439087ab0faa444c8d384a124a7143429651e98c520cbc64c82a90c8a330418883050e1631643d882050e020b32464c1590c8a182c15f82c5119248648f4832f197233041068ccca433182c1628655198a46ae03b925891930bf417d831d1192496c6624ccb8f9e1d963e0876499330cbc628c18b0f960c9258fccc519360cc465b813518b12c66079925b198a0cc464c9267196d20f630592711a49196e3118643059a081c1944159861a056415483050e221c843ea8327063a191469286fd020e0bf48c9865b061a0aa4182870b0f621c0438387cd0e2a349437e926922d60cac0ff812919da0af4650465b8a1a19542ff860913ae143c32d89d082b30c9c18e8d25198a01dc37e81070caa25f417e883d1a6e06340ac80e11942285e0958c68907b195458f85ff0c1214342878b190cb7130c24c4645942e196c0cb921914520c343228a070f5f495c38387cd235519169298655107e196c0c0815901c2285c90c8a29061a20f408381970c1617fc92e8c5105da328419587170e321f043d887090f5e0c144af85f5025a1914665525d8cb6494c0c0921906420a0418f5253a432196c66291f3030a1f2c19052198cb6486466283311985486632d8655107e05560c08154993f1ec43d7483d907a327a651c6a50135)) (q (ReplayFast.packedGroup 6 0x34748f98cde832b0cbc693414b807202120a3c31f0caa1bcc0a3807b084e0f941f48d4307d60d041a38d3d0742353c0a58413019217742b5842f227e19d20a3c6f3028e052e1408d36828f1bcc6a58d4f0822032401b80550296051c6888195012a48440ba8d3719c20c9419091f305920b9c1938d1f1a0619ce1028672832b17742b586f31a9600dc69b8325032a350c112c41100aa0d14112467580aa08961d38390828f1bcc6a780c900de00dc02a8079194208b41188d03046600940dc80b919e20a841008d1f04ca051c8e6414b8de6352c6a780ab014a350c1a283a71a6e052c6888225190a4842339c67523a5089601b8321074e1bcc6a580c9029a01bc02a822504c6347c1978d2c844b104411241958592352c20880c900de0154394872b0f521e5c35086b10136098c1348d1f1a0647cc1738ce10d5e06520a5cd4f019201bc02a8ca10462340c0d481b919e2080401e80670d121ee4339814b0029089604d869d0d3e1ee43dd87430dc610bc1f583d907da0fbc1128d3d192e08cc36846f38f420a0413080b70152135432a8d311a6634d41f283eb0de51b5e36b809a8f4300dc33386550cca1e84654807b190132a626a86671a6648ec8f9852e8f4332a426a817d00de00dc333840f084e34fc69987a11a8e0c940ca80c905920374241924304c614bc8f98d1a995313540be806f006e19543328ca9195e01ec39283e91a1a009c19091750bd132be01b8d331a8e343c19080c9082a01e4650822d1a020a7c68d8205240132a603780ab081e109c6998d471a1e032465082311a0206e467782012402346c93d91f3192a057466e4c8187ca0fa401380b9068e32042064c85a49a34b2640c0d30bd11e866998281249a34a2392c07904f608c40198655084e0fa2379c06f01920e9c8fb46d78d42491c03346a7819234d201bc03701921a9c0c28d348d4f4a2c01b46a58d4e026a0caccb309aa32c201bc6a5006e06146984037806e064c3528d30806f1b5c91d8037142e065490286a51a4d1b5e352818f1a611a96352831e8d97015409781128d4b1a9420f84131a9e064c69a46a5a47600dc50b86a5198a481466146a5816a02cc2ee856b02e61a9469c8d51030a063c0c983a719c632d43658d528d4b02d405985dd0ad601541d686a50dae1bcc66c8d35030632b424186f78df20e52379d23b006e48140c28cd68daf1b5c69b818519c11a961d680b5016617742b580550de614340c986a51a6a1bdc1c886f9a5061c9237bc0070026339a379d23b006e1bcc69b92051a591bce1d680b5016617742b5817300aa1bdc0c786f30d97037436546f7816a029c32a8d3508661d1c3d4872907220d041a2926c8de7065c91d8037142e06549028ca88db3491c3a346cb80aa04bc241811322ba0e52364c05524511abe097925a8d4b34dc0c88cac8d1b1a7404d41e1877e10ca01bc0370306078441e45d39a7609b467e4037806e07840598667195a48e429741e3a3ae07a20f0c0370322064c656403783c2078c8e381e3006e33640f0810701661b5c2e986cb1a4a1a343528d3b016a02cc2ee86070bfe1622352ca17198a01bc66681730166015432a826d08461bcc68b86c903d21b643b986a50e5a026c35780bd1a66324c26a927b174a16a468646f384da015406386f28d1b285c662806f199a05cc05080b3014e015419a8d17018e09943468d3b0846473c119822d1a1a32bc11a8c93245e33b2346c265016a02cc2ee856b03d219d68b0829483c702cc08380370dae174c36581e1142e48e465b81e30d1a19d4132826919aa334c14f91d48ceb285c65b806f02e602d405980a700aa335c1978cd5018e19d467285dd0ad60a5437b87a90daa07a491091e08ceb335421192010cea334a365c037020e285c05986d70d96331491c8cb68daf061c0c98cd88d97078401b810701661b2c1048d392472338a365c0b3020e00dc2e9832703c202d405386670caa199434686cb04ca09a468b8d0d046249ec0198c9307d234d42048d3307de135451f46cb999a01bc0b980b50166015469a80c9082a026c35087a90daa07a42b585dd1a761b262ba8d308d5f02d4053865507d234c41a08483083e0e5a355c7c10f4217f2346c0dd03c200dc08380b300aa199c32a866524720c74164868d19ba1354355826504d23354669927b1902337c20483ef147d1aae02a80dd0d1a337420d806f02e6488c36c87730d4a4a2404d468d82e602d405980a70caa0fa466d8033090608c408b8cd30d6209a48f191d28ba734dc91c8ce083c7082467141e1806e041c0598cd1247233f201bcc85006e078491d81e30592056467d41e3990a00dc0f08a17197604bc062817300aa496c35587b90d9206820f0c193025e031450b8173016a029c02a86550ba61b5c67586cb0d9a1ea43cb86790d1a1abc35186f919d2018c10281e303c2330468f806f01ba026c00a841b068249fa674c12f018a05cc02a80010006044c674820503c6347c04d8483082a3502674cce91a3e120c68c4ce9818a33a2675c12f018a05cc0d04ce984ca0a5236bc5d3059204bc062817302b21b5c6758cf319731a343d486cb03411b5e50b92691985174e50b81730dca1b5c6608cc3065e174a36bc1730dca04bc062805500de496c35586b102ba1ee43cb85d30d121a8c36b8cf319d20cbc65c4cf380aa) (ReplayFast.packedGroup 6 0x16c1c8438f80b60e3a1cbc05b072d0e5602d839483d701640f541ef80b207ba0f4c05903d107b602c81ec822f015c08b411380ae044a08ac05702290f6e03983da88af186422b445b8c32116a22cc61908b1115630c845487bb01cc1ee46438c2a190a323c6150c8d114e30c84528ab7185c2ad45558c2e15522abc6170aad1df63d887a28eb71ec43ad47018f621c0235bc7b10d6d1dde3d8877c8ec31f043df473b8f821cea375c7c10dd51b063e086c08cf31ea433c47218f521d82346c7b90d191c7e390871e8e231c8438846f18e421bc2370c7210dc11b1e39086c68d731c8435c476b8eee1daa3aec7770eb91d563bb87548e831ddc3a046c58eee1b123c8c79d0f211e163ce87848e7f1e7439f47318f3a1cc23bfc79d0efd19f63e6867c8f171f343c547138e261e6a3c4c7130f111dd638987748e971c4c3a547738ee61e623b8c7970ee11b363cb86cc8cef1eec33b47238f761c8a367c7bb0d9d198e3e486628f871f1c33147bf8f7e198a3dec7bd0cc51e9e3e286628f4b1f0c33145fd8f4e17f23cfc7a50bf919f63cf85fc802b19f400a46798cf2005233bc67700291ca602c8728991f037402b91fe963f017c58f4c858c6646ca114c07904510f8603d83e0812301d4048408d80ea02320fac05f03e90f8e03d83e287cf01ec1f341fd80be07f20fcc05f03f107de02f81f683f7017c0fd423180f208c2115c079045508b603c822c845f01e411744eb8caa13aa276c65509d913be32a84ee89d31954274411f80ba047a092c05d0249049e02e8126811701d4045408980ea0222047c075011d048e02e812282430174090415380ee054a0a8c07702a1055e03b815689e31954278409b87a6026a63cc6310c9531de02f910a98eb00dc63a4c73806e31ca636c03718d931ae01b8c6a98cb00dc6324c61806e318262fc03718bd317601b8c5c98af00dc62b4c55806e3152629c03718a531c601b8c7698df060c634c05d23cd1bbe3ce86ee98cf034403a808b224e0222631c05d0306047a62cc4c518a318cc3254c4f989e05740ad8e68989f3a8c0b08f20913f0af4797483d80921cde03a80d101111b560c3852081371b8c30585ff0136474441e409b81361b8c13983250326323a358c7130e6d026e33982c901361b8c139832f0642064c8f9803718c244ec35880370caa297c44f8c5f040631da358c03718ba1b54322409b8dc647cc04d86b1006e316462e86d582ba314a04dc6e304e60cbc19091f3250e329c053803718c2318c13485a9013631e2088c0db02520442350c031070d19ce01b8c66813701cc02c803704ea31c4339841101361a843d486d5189e07bc0d481af0462318a627c03718ee15c46364a57836e0772529c39908651a8e351809a8e0f00dc62c46e3806e31a234ac69501091b4601b8c6e8d5f1abc3684673806e31740668c70828f318c01bc6730dc600dc13e832505b21c1c33986e3006e09f419282d9028e330a41ed25923f60cbc17746e3a47619cc0a380370c1617fc1398321064a0cbc52b82ee8d4f149c24d469f87b228ca339c147006e47c466245d3a3f21a220a3c147018e032468e85d3028e031462745d38d4e051a0cac0550ce5051e91d81470ba61a7c0ca46af8cce10a429741959a6a051e2e98195028e174c371883d063e48143578d2c907b051c8f9883c828f34c43718147063e174c69b86af874e00dc02a86550a4211e435741478dc6174c138805f028e00dc33386550cca294c66c80d5017201d403d8c93081234cc1f788f294a7143462846e38dc60c7a41ec50d10791b8e3718429191d1b8e18f8d311a4a10a42e9827100be051c2ff86090bb207ec0fb82dd036e127c69b8655195a34e46768483041e294a2e9c5d3081e32122e9c6e30ba600dc8f98667192e14ba658c615223d323e8f9883c989f00dc1398321065e47cc66b46e3863e00dc2e9827306420cbc3718d2a8e67485404d46e38ba647cc214873304e600dc190832f0dc6349a399c17d02ea3382371c5d304e600dc190832f0dc633ea394c26923a51b8e2e98427015609cc01b8321065e01bc37182690e6634a41a2872904491cce2b8829f045a344a394c273006e0c84197814700de1c9c3dd873307b60fbc68586b1191d1b8e1d386e28ba7174c69a46f789fe44ca2e9c7290ba600dc32a8c4f0a421b4423c8d31074e1be437b4caf8e4e32a63dd87328e53103c20984170da235121f2c07b07c91bde02a83a70ded174e2e98d308d3b0cd40d345d380de015420983a70d3a1b442e98d3702fa44f237bc38f072a0d041a28ca1246e353234ec3a7082601bc02a8d3719fa05f434e85d322791a76209814700de01542138d33068a1a7411285711a711a7639387290f761ea439986a107b6026c1f7826919261ac468641478d3a051c37b8195863e00dc332827f1a620c840ca85e88def1bdc18f4c978caa1484333860b0bfe09cc8f98321064a14cc197848d05dd320604d921702251bde64086d12475051e0a3923a8d5f09fc37b4147992e1abc64b8271006e19540a38c810a4211e402a83a7063e1bde20985dd0ad61bda650c65507d301ec1f44c9799023216368831e9903051c627c429063d1e8602f827101711bce1d9842c8dc7015489e46d18c0e17fc13a8c4e8d6309bc93d46af9a6a1a7e9028d2a8d3b031406380c91a6a))) (q (q (ReplayFast.packedGroup 6 0x17fc910473d8a0e48dc48243fb8e761cf449f43898712226c482887b08da0fec43085cd1229353e3bb878e91370e241fd88610b9a239491b889b1a93474c492489b80de01cc90f8d3e87f70e246a789051a92226c1fd4d498b7624ea1fdc8e5246e0e246a4834707f614ac2128ca10cd535261a888e51016239443d80f3246e18640398d49249a43d68f0845a9a9f0ddc18b892f0b7e352c374878b23e1352e2df806d00e2352a1c4c8f909fe0e2239cc5c30bd10e2647c8389243a0d44039806d07ee1ce43c590f506d6353a87ac87b071211b402783830b86245639d893f0cd61cf62ff864a871323e443d804f06a22394039806d120a0e0427d8347071248741fb438980de01cc39e87390ea245f48b48d3f122a347c492437f86fe007c1c44d518c9618042b1487b91ca21ec482923700de01cc87a8d3f124a19546a8866aa4b7183c2b351e18eaa1f0a6a8c8e510f6241491b807300de43d469f89250caa493430c806d0b6a354447c835507ee1ce43c58d429aa316d42e691e11aa1493627d918511f143d643d8905246e487c49286550ed21e4487a521f8e7624fc926835106b224bc2e1921ea49b13d421c87670ea2114c405c4b1101548de2798f2f0a1214043b388f9124a1d441aa843908b248be07d880aa43f1584300864a90f7141c41c892508e210d421e9101122a1d9c313850f0eb6487c24486030e7624fc327873b127e202c08782f710f5487e255880a9073140c21f84708e77487c3d688c90e7620e4497521f8e7624bc3c6893b1a9b16dc6a6515f8e9e1dec2aa85f708a544060378073086a10fc21e8925122a137e28784de8e77457c88087ad0eca3cbc39d88f9243e48862e1866aa43f01bc0398655244224941bb921ea45310fc23a473b8b8613fc88087ad0eca3cbc39d915f00e601b490e83f706a24884335522383b20b12910c06f00e6182432a8475124a487e69f890491370c3c44d521b8c76127a908c63b05d947de21e8472a203457c908921b220247dc1b88476a2031874880521d8b7224ea90dc50723ef24148fb9150a423187447292112315485e3d387910b61485630685630ac201441a48380a423457c25084af0952241448a8507240310f423851e38f161ba241cc59d1071457e8af91e309fa24128f1d1e3124a10fc8af84f30c3a13fc47c92010c86462c250846f236a0ddc472859b125d48068af84ff11f2478c492865509e619743d6878d1aa219aa8ffc3770acd47c66a6893aa3c713e48afc0f300de01b48f8865f02de1afc92091f10cbe01bc03891e3124a01cc8be915f09b947c68f891fb8622226a8fbc4b3101547c6079861500de01b48f3c7c30d8a05ba8f1c61523be47546a185c723c31e4443083170f4d477e2da91d58a02474e32a866aa3a31d4438551cb8d8a1f0a8b6c37122d947263aa87b52315471e3a88454a2c316c449d515f8bf60c2444d51518c3a462a89fc7230e8944f61a88554a277150429f8034a23f10fc2744d3f89ea34fa885d1c106554406250918aa1eb19ac6a1c5b51a8543ce2da866a9e5f01bc03984f30a02141c4928d3f12093c8692086be9d4713cc3354e93853e17a2578caf10c8135562f686629aa706e41154d518b92353e49d892f1a9b01cc0388d409a97090c0e688389a8f327c3c74d45993e462a6a1c07300e2170c497893b1a8314e42d8430b85520c2a69fc43909b934f602c872d244e476c915800b03d134ee03a80d1017134e6025808a9a6f0f941f48347228d34d61a283ad0ba70e442e980669a67015c241879b22ba045a697c03f018e08441dc80669a5b00fc1d083911a57174c0324d298a0214248dc801b0115349e0738c6289cb0624073815082a713940a940ed81da0542690c189023d347e22285010a2e13a268ec0e11a3706040a84d1983ba0abc1604d17818601141f980849a2b177c3354d139a26105420f90f29a27440420990f49a2313442904d0f8a8e184a686c1631d25341e397838e9a0714242014d018f760e0234ec0d50d3933fe15682be99fb10543464cf981a6472267bc3bd19eb0194678c6930e9610ca34ec1830d3933be0c8811e99db463c1944ceb865e0c6a674c2750549339e05981a699cb09ac9154ce38a1619aa670c2a50b8e0972669c19319a5337e08280e3057d337625e843d2369336e1a1838e99b311e40904cd780a20e0266ac7bb0709334e140915099a30adc3094015a2b60052666c0d1034d331605180a10641095612a866a998349043de4cb785920c9265ac033070532ce0de81dc995b120c08b4ca7891a049264dc2c92485325e0c283209927491c03347c58f8a047a647c3430721319e38f86628f9b0a0419047c9a4921d1a3e3d1570ab11f1607482c08f83482c64747bf8cc61c7c19547bb86960d2430947b982fa1a323d8c06323be323a348c28106450a5634886fb05291ea60238c6685e318ec17542e985d21814178469580da1a520f1c05903c51cce02c8732832b09940ca47a382f6326a33fc05b0cfd1bce06486f28f3b1054219479b8836487a088c17702211b2e0bb86ca8dcb05dc3724675882619d20a5c06d02951b4e13486d28f3300dc89d4797877a457a033c05500cd018e02a806280cb0154032406980aa01a22acc6170ab1079e02c81e6810b01b4042422380e2088a0a7c06f029d0e4e02d83928723) (ReplayFast.packedGroup 6 0x217c42983d90b3a3f8a754c4ff09f223ca745c07500f2172c95e4de3898e11ba448c7ef10d3212440bc07500f20a7c96147ef85f6330496a88170fde21a2447c63709351fbe18b86230c2a01ec7458fbb111e13f43f788950a02347c33588910b6a12946a247ef9bc619ac284888b010601ec03a87ef114603ec1ec8e689d1736bc28388950cd6378e40c823300f601d400c802b0b861714451889903ba222c0e6808307b23ab26e0c50709764802415cf1302ba396240bc07500f201dc40b8e8b1b8220ac7838fbb1b5e142c4198825029a020c744482b86623c5c4154dc180f202a401581f500ea370415e8f07066a0cc441585010a124b5c0418ec31ac608147594dc19b8202a401581f5046601e48088de32046081c8144de380ee01e47dc80a9252a3aa26e0c0a9005607d411980791eba37046f1820f20a13706054807500f2080496f8d63252a05746e04f5d80f201dc9624f17829a14044194e8b902e0bec66080a90466086c745832f252a3c5a79bcee5047240f278bc4f3061e185478b8f0901e63eec28588fd0b82020c8f34e8b9d16205a6a2cd450f493a2e10d8e8b1e2f140495b4e8b80ea01dc7458f5d057a203c2838509121223f407d80831ca9205e11992d51e2e0cd4198881710563a2c96d8f5c905701e403b8fd0902f0cc419a80a9005607d403c92dd1e6e4b6440b92df1bc6082c825481780f601dc40b87e3029a20cc68f84ef09da36bc41784350a1a3ef441552df840207fc6fc52d980f2409279bc66b003200ac11992d89d8701d403c8ec302c23cda96ec331066a08cc03a8ecf25b63aaa767c239046a3b3a96dc66b003200ac96cc5c303b94b5e0a688f29d1701d403b8239046a3a2a755ceab046e40b2969c07b00ea10227f4c5390aad3c5e96980a9014e0c947844f0780f23c1c7f4815d02c23c5a7f4cf0700ea01e472e815b1d353aa603a80791d5205747f452d58152029c19286e2a5a73eec6d780ab014e14cc29784bb0a414b463d28c9f22a14b3e2dd88fca59b0f6426b52cb887211526d7c07b00ee140c6d752c99dda394c0ae8eeea30f18bc8c352af886e129c22a4cc1a552229c660814d125a140495752c79e2a35ec1048f24a55f229c9548cc1029a24b4441807b00ee4abc27684ef123e143421a843f121a204c7dec4fd0c5e043c25380fb091245dc22a4fbb805200640824fad8a72086c1ec85b09ebb01d403c80771d0a3ee411b8fba9b5f10fc2774cc180f201dc6608daf057a251c10d8fd106623c1a6d7ccc1015200ac0fa884500ea01e403b8813258e3a147de8f5d1f7236bc11b832f066204bc7d652c780f201dc4a3821b258b36cc1008fc09983219c03a807900ee204c961832f066a3d8c7d7812f1b6d32f603c8077061232f466052c38b8e096a960c7910e193eae04188f29e0f01d403c80771d123eac0b18f06a57f1e442d64d35883234d295ec1d904b94aee16792b50c8548c6918866ea5370c3c94d52b7829a24a2953c07b1a3e2172784c07500ee3a7e74f8f089e3b188c95b4ee39e8205847714e9fa54e3c740b08e9ea5731c2437f46818d021f42784cf091f5d4ade167918b256b1a143db52b38d021c2a958c5bb10fd4abe03d8077088a13ba956c03900ca49740a55191861a188c1549190a55718cc32752a98052029c08f51c7a38e1e928f0d1e108a52bc630a8af09e133c240b18e8ea54f056c0ae8e629d4b058475252a584ee06fc0fb52a38772083c2a98a3488c3035495081b7163e18e413881dd054a170c29e856106660ab4335861305820bb42309148a54309c494c529f949628f41ab8a2ea53b17c42fb8486a53716ec10d87bd24820c0a0e3c1c5038e184a94cc1b703ed4a5e20c8345072e32bc1ee529581aa0cd415252938aea0e52948c0dd190109261089068811b034c124808ca51f062c0a8528d8c4a19ba945c0d52513061405c528381aa061c05c527f806245848888104a4f744bc321526d86260caa935c05d093949a629c8558a4cb014466a524d86b60d5446f523787de0fb4732522fa43e0bf2695cd2b071d332e66584d8a43f18cc261864a85a7034473542cb859617d4169521d84e60a928fdc27d03e947c606d80dd1ca9320602b8c80a2d3014401a51618a86440631c86129e5f062c13c831a9a9712ec26083809a93444c6a1d11b0ce124fe139832492774464336492f862a2cba492c5370aad2416283866a91f3141c23748e58c3a1f2a43dc44509d51db60708150871347ec1c4473b853e0cfa1c4c73b07121e4a39dd1fb0eda0e261c486c500da01bc0b681970ed61cec79785328e770e24362806d00de05bc39d893f099248bc482476d871221ec48286190eda47ec3e1476d90f624146a1865f071201bc03688f90eda1b1c47248f980de01cc7978d3f1a912396917816e90f71cec49f84c9124a21ec285921d11f121ee472887b125d24961c491fb0f8601cc03885eb22c10e2639d893f09fa13fc27c890511f22494264843f236a0e2248ac5ff0cd523961c485c306e211bc44dc60d0ac121ee2db893a90c310fc8da473d899220e21fdc30d060d0e261fd8861062e0e221fdc8e50e7a0fec405c5c70cd50e26472873d071221ec079889b125e0fec48a880b1209245623791010ed21bbc6a5480b8b7e185c926835923c2202c22d489b8e7624fc32588e50e7a)) (q (ReplayFast.packedGroup 6 0xe9c1d68f56836306cc0d8867c88af115c6c45303873e38aa980c5390b6e155a97fc53d0ac53ec63068601093538267048df49d43008c00b8104922714dc2aa458b8c6e244a2c3c58b0c02161a748ce911f6205847504e9182c6056c7485005825e401297ec5cf25f7187433652f984021f7a97bc027002e17142e18382995f32bc1ed529182f64a426d6c5030cd535766ad8d7b1aae05746bc4d5b9ab635740b08dac9ab7058c0ad8d5a9e3717141f144579b1e0e946c340f78c5e10dc07b84568ba7004c00285d28e47170c2b04361807e01941b087230d15211e2df8846821b017478d410b821a042c8fa42f98c6a0be432652f5874e0e9472752f38b9619aa973c63325cd4bc621b8452a5df18d417b92da9a5b0d0c69652ed80be0e8c1de8dec9fd707fc1008e069ee73dcc6ed812f1fd53fce7be812f1fe5244e02e843d093521c6489887103ca20b2975ce150262366a78dcf1b25d6360402e81291b354bae02e8dc51e373c6c09781351de93c6e78d812b1ed14ba60f791e5022d4b9e17d864c9ffb04bc7fe52e5a3264b8e19492e18e3e1f52704c1ff1c113bf609781351df94b7e96c83849feb36fc1038dc29fdf08241088fee9b9b3fd46e68209201d4b1e02f92c69e7b3cf46bf82091e514b7640487f5071a1ff2815c205040240aa92dc5cb03b2496c15f52db80be017415682eea5b3017c96bc53d0b111a3e347872b074e0e3c0038064a59f09940f1467f8cfe07a2962c343073a0e3a961c26d03d1324e2168c930e8d3fe67fc82051fed4af605280a30bb94ade1fe92b1868e0f82955d1b103e9053e26a814ea54f05ec06e8116a52b0d3c30951e784d207ba8e4c04f07060e1c23583ce8e27088c37387130bad46d63a88718a307109c1a783e2a1731e9c3c885aa8ed31e443b4505182420bca7f1c05f03ee00ac05c4fbf8f5a1dec2aa4fad81060c5c4414fab887a3e1e31d86129f0b0d6477dc5390aa93a3618b8e8c9ddb14f42b04ed58e821e02746c5c101063a063d3873f07f139f631d849499830ac408082c491230d941ba8034910705c48c184588d43006c350487f8b7e0c4c0e6828b048921d6025809090c7379c82e83a120bd21662e8857a90af079483447e9902e005600a80a90fde212405380751e72222c04183251da903de3a68759091100563f792a901ee005407e887510b21fa4327886310c91fa603d80750052006403b84c9020a215c3f4843701f6043c7de8eed1df64b2428684d50a5213b442e4863815602a4053863110c6177419285d1217121d63f780fd0156029c03b887509a205342908fdb10fe086c287891a90ff01e403b8fce90eb1fbc43a821b01fa01ec03b8929123636bc28084ed09de242428684351f7a203a43ac0a9014e01e4192908890e713f407d92ae802b00543f788671e7223fc04188730436251a439c07500f23b12437c7770e1521b62b1860f057d211e0e6855a8fb305347e747b58b723eb2262c4c525551d763ae8e8107da39f23aec3ef07e23e62243c2690d190f56318864c843300ac0fa41118c220b0207bc01511061fbc07b814d10fe211a07ec4c3255503de3f780a9014e01ec03b88750a0213b427783250c06193c293833a802b1fbc954807b00ee1854660830f11224ac4746886f09fa005443a85011a3e13b427788730a1a10d4301860d0c4212943da87bd0ec21d7488c87ad090e19b4320856d0b9e160c43e401590de13f495887d9061e185403a806b00f201dc0a686630f7a1b1c8be8d3f1e7221b404183d51d1239d40b7816d043203f407b801502213ce62848fe29d1b36bc43a814d10ff01e403b8fcf043621fa448d2d51122241466082a9061e18542da8e8d09f20534331871106093a3695487ef198222446d788011d1a12ec263891111ba043c7c28d9b074e3e1a746cdaf00ea32f485984b5095a2374488843d236a3eac76a4cbd8152029c192489199821fbc44886151d1a32f479c84ff1fc623c279cc2a9253532f610d85bb05520c3c03a8029003201e427e8cbd1d8a05840828f389d1b242466087ef11220c3c03d807500ee13f47f188fd0b82020c74692b71f7e13b2825c10505812246660889105521854279929a91231fbc284850111fa4adc448479f8f3e40f63aa84529faf13ec6a24fd38b824b3a7dfc50d24653ee62e7866e9ebb1d84756c7ad0c8d1ed618786150f6a1f0c88992b099834b544238cc110ae3ab442b831109fa18544298f170ec21eb47ae489180f601d403b8e8d11223f527aec4fd0622188c825918b029a12947ae4ead89fa0c4431186150a1243cc8258761029a1eb4953918b094a2162660c8470fde4aa46d7885d00f601d403b87e9029a3a347ea8f61021e216421e84bb1fb212d442791b510a622461f78fd68fdf4b5417d8cc10fde224440b8847015200ac0fa8ead1f72205403d8019005601dc879903d10ae36bc335885d029a3f8c2e1885310ca07741ec8fc91f7e07fc7e9503d862213f481e814d209718547e8503d8c4601ec03b885d254e13b442c850d094a35227f1c5c525a53ee618886230c2a13cc7dc88571b5e142c42e8853029a3c5c7e8c6630e22495a7dccfb909661fa27dcc4f323921fa407d8455255e10e47aed2a710b13c5e2dc88649d5b205c0549295065e20547848fbb1b5e21740a6890500f601dc2e185c510ca) (q (ReplayFast.packedGroup 6 0x41d6198922ea00f0cd48d6467f8ba619fa7eec1af23cd24be188892e9f6b432486885a921213b8e1ad92689d4b3b8c7ee4e959d2a3a947da50058a0e11c27f0c4f913813efe06a85309f330e9c6e44f458c7214f42c14e399c72458a3cbce391c921e5c7264e399c724c1a722c35b06b228b271acc2706b630326f7c3bd086536ee0dc81dc9a53140421f84ea927706343b6490389f246a23ebc54500691bd62e382a4875f037c16b811e86bf012c0444045875e0fcc0618413068601148a092c4808b0ebc1f980450186129c1af913f08591ab62de85548d53187c29b8fbf0c8519de2de9130871715d4961405380a634a41cc838b25ee34a4029838b00ba0e6437a8c570cd5114e15682c48717017480283a1074e3e62029cd2907160e841d383ad00a643ba1e2c50b08e90e2e0298e3481ff044c35686a901fd06ce27a843908a5014e83a8e451b7634a40d98f4500a60e6497b812b07320e2c23383c50cd50e2e0138017070a0e2c29e92d921c2192426743c5a00e31721c5c05f1c920e2c2b88dee871703ec48140539c8a014c2648dbb1c8a014c32483991a52009c00b838525b2130c96e40538fae3d1483a839906a2391425081b301b634a401380171022185449d8385099e43e48c587b30f561cc47f092d910120e2c2ca83c50076014c0bf868680a711e402981130d5a19dc02f805d20f240340d88527086a127a7f0c3991276439437a8914927724ec4084f45836604a47228dbb1a520e6401380171e8a192426184c925be4b727a2c1b302520e640bb83511c8a128406d8d29004e005c408893b070a133c3fd847902261ad43ba90f91e8a462c20f85150f5a13d421c8fe0a1f3186c30f92d910113d1672281b3025220442508d439a86462a49dd0f91c8a128469481b301e60e6402f8dc11e8a0ddc96e8483090a200c2c3859b0b9e24ea87cce45094234a40d980f30732017c01380170702352c2648f4525ba204424184850b0e173c87bc66d2236462a83ac3991a520e9437a92f720e943c627391b8a08b05dc0658c80a0130e848774fe18e9e114a722ce451a513a560b1815b1d293f7e301861105e53d166e087fc9b7734a47a28dbb21f93d161cc867325ee1bd43354dbb9e8a34a26b6c17f0906044a694cd291b7635b2725c331063536ee6dd839925ee372672583b3077243ea6ddd3070a5241126b6cd291ada402c1df90089adb06cc056802302b635b40a88fde9adb06cc69483bf1ada008c05681509adb056c7f04d298366383c8788dc918da02b404f801702c6056c6b68dbb011602246949142a1e302b404f81a70662387237ac027002e141c37a4c6b8c1a11d20d9cc6b036638d68788e271c6a0ec471d50f1a1e23d3471850f1873e0e6c72450e780da099406086a4a1c70ec471a50e180be18dc2c4500580ba367c1cd8da49e9b0e9498147998a1a02c4056805d004e008c30485ff0caa315c65091bb093e120c3cc890e98d73d341dc83b318d643ea7a7c23b01093d3663581b31c9743841df90e69b0b170c7764c6b875a0e9c1d090ef036736146358399004e005c7a68e4b070211ac0d98399004e005c1c0846b00ba35dc6c784831a96132448e85a11059392e6c29005073231542848e4a9e9b3d348028d849e97086c8874f45874e0eb48654d85a1c60e640138023002e142428383811b0a04147a54d878c42462a6c2c023002e04146c28d87076e3d126c2c3ab073a36127a5cd8b1e9e0e847a550eb8a0e0412871cc6b0a1a14aa83bc0c7040a09943468c810d12000c031507598e219aa822cc6d0cd5401e05791eb0dc5391671c91631c8a0e8c7244f959f2a438c1e090e69f2b0edc83b4e4787420eb41d590f09c730eac71c4e45a2c6393271cc3a7075a4412635c399260a31ac71c8e45074e0e841d58f951c8e43aa7cace391c8a31ac7ca4f9d835e078a7cac3ab075a0e8401b83990cd64bdc8784e45a60a31ac71c805d20ea39141de90c11f3a0af409992f92089391601b839921ee0ecc7ca90e29c7f09a49074e3998d64c141cc8e391c7e391471b8e35075e3e547134e459c7238fc1cc90071c8a0e6c7ca8e2ca00f38e471f839907460e747ca8e2a8d0f1a1c4644f959c8e392e97b866a9c8f009c00b846d0deb14241c046cf8d9e1bd271fc0b1015a017430485ff0caa126c2904c65a53a319271cce391c960ea47274c6b9f2a4c148038c6b1c8e0e6c8028e2e98d74c147ca900721f20e642918e3f07364b2c8028c6b0cd54b2e718846b21c94a76058805f004e328404dc09b0da138fe8038f95260a43e47244d719c7e0fc46b850f9874a0e7c8028e2aa00f3e549828e35200e0ec48028e26a1db13d496550079c763e56250930500ba3e541d983b907423a8425d84c921f23e742939009025e20443fe86211a8619027cad305200e148c7ca803709423a8425d84c908d61ff4335881121da43841d690eea1db16d431083a7077e19043d687ab0ef61d6494e85550b86200a872c027002e0e142e48380a00f401c1d3900521d9401e872900588d63a827cac023002e3e5423581049f2b017480383a721ca3e542939004a00f43b47cc8527025e401a87ece19073e383249dc64112761eaa83bc3b921f941d602f907725da41d2983d307077a0efc87e5307a1ee0f0487d5305a60a3d367a68d87077e3d42982c4570367) (ReplayFast.packedGroup 6 0x18dc2c253f3983227242558bcaa7e326c425189d2a7df2b1c56784a712e51d6e317843b07b213dc28791710eb6135a9f6c49b19de12529f5cb7515d6043c4ca53e980a621329f3c62518714f9605180a106454f8e29c85aaa2e3143c8b853e18a1a464a7dcc61d0f9e3ee29efc4c1078d4f76311927aa2e310ec8b853c986b64f229edc4c10a654f662868530a7af18d4993538da71a1ef29eac2fd057d4f4e313862916354f46970866ea79f18c499353a388764e8a9e6c4cd0a654f2e0528520a7930d645df5121887210ec60c47698ed244829e3d175067d4f162509112a6e313dc9b853c38c6e184c3ebc5430fad4f062e2836d08054efe9b08034a77b188c9a153bb86ce11d23e9c051070600cc0ee44898fa612229dcc5fb09b14d0e29c85b72685350e30e8d429fd316dc7f453b7897a48029dac05119654d0e2ce9342a7671bac38b53b186b64c3c77153af8b7e16dc570512f8b3a28027f4c59d1fd1301e30b8c06958b16fc2db8ac49fd319048978fe8a4db0c4c633926ca74718bc08793a2a4d349a477153a3a7461362665c6270876143c6658670a5db0f6497653ad8c6a46fa7c0c12b1f014eae29c85aca753455c77d53a784864e963788782a57f1e9c29c92bea7471d6c24453a18ed216aa9cfc45924d23bea9cec6b70e31301e60387a4a63b1eec1c14ad9a63a2b629cdd2690ab540f61ad903ca73309fc9555397a36a116a88ed11d23154e562239134a66f4cdc3315393884a0f929c8c4470c254e3e1e9835108054e368be84d8a71718945e8456586ea1592147c28f050e1a8a9c4c1b70b114e1e21283e2a70b09fc0fa53838a7a15929c0c5c325fd4dfe2e18568a6fb4df42e085b915894df65f885bb15614dee00e80330701440629e9100a6f34de42ca8597145d4de65e385a114994dde1458328a6eb014c3fa4d458c2a35129b9c26f04554dc63de917d22414dbe1a383e2a6db4db42dc85bb15794db657085c1181d4b8e971866ea6d7143c97d52ed88764bb2945c34707cd1d9e21e928a8eb71d6c3b353698b9e178a9b3c28b24a14a2e25f928aa6cb176c2c3936384e2178a9b0c6390a8a184a9afc59b143527fe2ce89fea6bb140c21f846f10720d1c9adc04f07054b4630a92d0a6b318dc30953418b6e4d028cec6c52339465e8cb832aa6af01440268474a6ab0a2c89b53538b8617827fcc5c71ff14d462f086f50bcd4d3e9618494a4f716dc93d8efaa69b16fc3b0503da07a3bea9a5c3591bc640f681e8780a26710dc617454d8a9a44ca9a4c7770e314d1e0288384a68b10e48f0515f86b6457a9a1c1cd22614d062dd8a98a60b49d4982533f8a1214aa987d30f0f014cf627d87a6a4c314dc30f92608af314ec2e88578a6770a0c2f45275a4ea17a2942d2850bd14ce631c82eea66f1c7c8f453358e321adc0a04e7d888a39f2999c0d519ce0a928f0c61923c14cc603e8170a65f1d5c35c8140a65b18dc24a532b87ee3b542ac53298b9e1782993c4cd0c954c961fb8ed51df54c2630f9308a647012404853218506179a94ac34d25294c762db931ca63f14ec2e885aa9f733ee42f04c078eee3b8a56ccad90b7e16f455d4ad995b21704603531d8b7616e455b531ba256090a3a0c0830f861d041fb53198092022a98bc4ff17e54c5627f8b80a6270a0c12c53118b7216dc604530f8eaa116a986c14310f504f60cb813ca61701f412f53098b1e190a983c5bd0d514c1621385dca607455c2ab52f98502179285cc5390b6e42e28b1d16309394bde2d0859514c54bb628784d6a5bf1ddc63252dd8c4e143c91a52d9833a442a965cd1d0a5923b602988ec9153014c45448e980a623a2184d17f06114b0e3068582a4df49bc8c54d418b6e350294ec6290cdd4a4e3118642a51718cc24a52698eaa1e0290bd2170bd617b42d8876909b9485e3de921722fa4b0a872d0e50fa148f629e86310b05331e2878cc6a473453c3094e398892184a3cbce390f2d42d628790b48f9703ec3e54579871a15e2906c53b0ba216ca8ddc4cd0a55442e8859112a1cf0dbc1e550e5993e23227fcc29f0bc93fbe3b087ad11913ef630e91309f5b014c46b4f958c2e16dc29c92169e9f13f47d6488389fa220a649c0c919253a3627f8e8c9a9318a46a44def819237ba354c58f0d511a3e064868e9d9f3fbc7fc4eab9d9e3aaa42bc59710ad34ce0bf8d32832b031c0ca4ee38b6e3b8a481c3111205010e0218f4e9f0b01648734f4d875a3d32723ce471f29053e0be814e9bc716dc7c24d2188424a4a667c2732515331e21b8fbc89bf10ec26f4cbb8b8a17a23cec0cd0f391e6e02d879a9937141c6f14c7583824392636c183024131962db92688d23064c3484c5781ce34820a5c0bd02951c9603780731992331c0388cbf24e232ec3928ccf0c0e17fc94e4a178caa285c8f74799804a02bc1188023015a46ec906805d18ae1c1c06e8c6d004e195405883e90da21064632805f18c209943cc8c750a4211e40bd86e3247248f464d832482a706340a94f178b823c5a962c5750cfd4b0e2fb84dca53b15d42c68388a41f1a0c88b51eb898e14aa8f3c1b703e946a61a888f8a2c739f4637513f897a11ba882c4c721fb10fc47c50f98b2607342df8924a1df09c40fd50e585aa07e22e9c1b703f107ae2e981eaa1c3183c2c450c9818e19fa83cc61105dd))))) (q (q (q (ReplayFast.packedGroup 6 0x170c9c0853d0bd21bf42c442cb93de21445398ab90b2e16642c981e5157a2a8455b932718b22acc4b4810f0bfe1804391835106e2488455882cb09e6129ca4986fe90a321449d68abc90a327bc2cb859d15722adc9c0863913de214455991bf157a16742d08ab7154236142e1835106e22ac4a4a84f309ea474c55a48518c72214454b91bf157921464f782ad10a2214c17c82f5157a167455b853d0ce64e5254bc969055a21444298a9113de165c2ce85a115722adc550853d1b0a4e049ca835106e22ac453f84b3061a2a5aa5cc5430b110d3e30684eb09de0d3c9c3532fa65e116a1f0c42507c152de18a832aa7df1844302849892db25b49f754b58892126aa59c2f5234552c61888760a95f185418884ff1fdd52b617a8cfea92f14e43bf8791292e155a8c4c65523113b460288ed0a2ff45fc26c52bf8c2e4afaa4ac4a5292a454293cc5750ade430a864c26521911a063148681232548b662585bd181d08861a2841900b601cc0bd86a524f21ac491683db029a0882a55c0cf085d1b5e02a86d6a95346c40fc54a780f201d412b8814a94b10641a2838e995b05fc6564ef3826a04bc77954a39d0635641048e789ffb031c0334f8b9f163ff470b54a180a62362983d30710050b4635586ff05a1527e8ab86aca93b04ac0948dcea937017c02e860f0c020bba7b2c05f00ba36547bf8f65041e04d47b882bd1de1526615482cca92f4eac0e5821704b1117e309845f058952563d694938e9e4bc296dc63925b53bb61b88eec87cb0f942e28d36a923064c192548f838e08c28ddc509237534ae0948d2a9a271434689548d8a124f329f1c5b727c54eae2db93aaa783142c9e04efb8b6e3bea8ffc5c923fd010e0608042a04b140481241d38b96074a93fc0df18d9484e019927e8217015c085465b8c2a196a203c057242510162038669080934ae0bb94528d1f0ecc01f8064802304bc34783a722b61b2c00880031a554d3630b934c853b185c3b04297853a0a5c05c548b89ee1e92a44c04f22ce0412a43c621095a1902a42c04f07014a1615882c09e7f09d49414e47a50a178270acf3f1c2a04ac7c4440b80ea01ec2054e379c8e38b471b8e4ca907046c7d85481a80e50baa3fc5db0bcd51f6301860501e151ee29f836b0ac1508ea118568a68b13d49a2547996f617445be5477826a04a46cc5475a3e61b8a9f3c61d27cd51ce2c08612a8e310e422c546f83260c82a36c6390b11074e2a081d30ac551ae2ed8230a8d306048dc54678a82515a9c8c63b272141ee8238e4d040241eaa32d2bd0bc90a6612e825f053208c29fcc2ad22c1491610d83faa10b086c11f5027a7f212942578b74a04b145c43d43c380c20f0a54bc6550c3a462c3db871f0f5a1d3c54b924506512a5e54981b3152d3e1e11a83289dff0dac22084749d8f17042dd8b4e9c7318dc71c4eab9d56420c763823b20493b4603d8efe9d9719547c34eaf9d5e42147688239205d3abe757823504763b2a757ceaf046e409a7c3d4071f0d518e04e80a90549518604f80af054908b6137822c9f0f11147c35455816e5152a2fc21b060551760c48120a3db02cc8f64cc5998a4872a2dd2bd19d151660288560a8af170c2b15455814a0a927b6c1b9045d3bfe1a380349b173db47918d8b025e3bfaa29c0db0225514614f825ea89f0a041924f6d9b96369c09a8f6c9b9704a40958dca9a27106c689544d84f208c2a25c6e3065e48eaa24c2ef05d6063c0905395a87250bc9ca544786264ddaa22c2bd0ce5510e30684eea79702849e553e78c4e4f9aa20c27d03ed50fe14085dca523120c948543da57a179a7aec6151eb950ee186832aa8730ab47c35437861e495aa0bc5c303b215a271bc39f1c6d44ce9c384eea24344848998c1e9e83505c7a054358c72501c30954338b86076497f502b8b820912701ce031bae40ac80a52f585de441e0758612a1ff43fc97a9106a8630e941df8e0ea85f18ec71c542d855e0ac401a5407856650b29fec05f015e501a247c48f0916184a701d3fd1c0550b615a8034a85717742f354299b56120c71d482180a62082a13c27f03ed50968db86e2a23b187488e50f78c3a43da83bc05920ed508e1c0853f0ac5508618692e4a83f330416282af00694ff610581ff1bcd4fce9f993fca1433864850820520d1507631d8449056a184aa0dc50d21c9506616382c5055a0bf2a0bcf9102563882701d0552056380aa0ac04f07020ab43dd541396a6143c5aa54118e021f42a07c0e301ca184a9e9c61d27a5500ea0190550412380aa06ca3b14a2128c52c540b9196206c2cb88c0a2d70aa40f2916aa81303a424d540780ba02b419082e8a80b147c08e849ea807081c1088de69faf18542528fd6a1cb439497d5401a806500425884a31335500e5c78b73095626629fed3fd17314fce9f984a527e612cc4cd53f1a7e2129425989caa80326542538b74a7ff187493d4c17982e129425989d0a7e72e3c2568998a7e327042568c10a29b4fcc9f884b1094e2f521efc3df22994ff65d084a713410f7e69b83df22a925ae4b584af0966259a4b5caa3096a25aa4e3c9c7095e12cc4d749c7979212d44e349bf895e12d44df496da7fa1294259896ca7fb2afc256896a982f305c25689c6a7f74fec25784a517a54fee5e484a9182d4fe65b984a9171d4fde1ac93a8a7eb) (ReplayFast.packedGroup 6 0x1c9c1e684d1020e042c40680a9014e13c4306849f064a46fc03d892d128e247c2418e4107b23ce447f44f18b1213c40854727821601ec03b850109de180c306858909e320ec473864d127221142cf88ee89a315ac406807b00ea00b400c84f10e4e35646d183cd09a236bc3cd8d9f11ce0e123cdc34508320e7c1f88caf07210f36393880d0156029c01680190a421aec31b8735079a13041c28f4d11dd0f3679c83cc8e6b10f425d849a8e4f042c01687270922123439a86bb125a1e6c79c83cd08de472490043cd921a24e4406802d00320e1c47f83cd06b623bc1d48e2c8f3714242838823128d1cd603b90248e4f02ac053807b005201dc093852105ce1404a21946c89e3042c03d807900ee1c9c6d98dff1b2e380426a84f08e4f1c9c08580a700521cd408f807b05b6384239ac10b09e2203405380290e6a0f643cd81270c720b6c32689468f3724c4278c0a70052047c03d80770c720b6c173946d0c1a13c4326892c8e6b20341a28419021615ac05380290f3623541ed8735244e49241cb839108f20e7c09382c905ce3f746f548d5868a10642b580a7005201dc498812711aa1b6c3978391073e36e426a8e2e92630d1420c856b0152029c03b8479072e1cb48ed88d506491e6e40683450832042c2b580a7005201dc3cd8ca9073224c41c84ca9805a006479c838292631cb48ed811f11ab0b241738fdd1b6213546f9479b868a1064053802907b61cd49138cd9072d1c9e2b5880d00f601d4016801900ee36446ac8da91b46135420f83450e4e0f6c39a9227072e0e440b0847b07320e7c6bb8da71b3e1cae23583848e4f01ec6d180751ab20fbc6d2410b901a042c43c46bb8156029c90f8520821701ec70f80751ad218c40168019279e45bc1c28f4d1c3610141f888d480ff05ec06e83450832120c26a8d330f364a5c393872b0d7632a48ad814f07b6044c10e821f00fe02040854879927221142cf88e711dd20d66b18dd3047637e2411c90d127201ec016801911fe0e1c1ad83d91c5120364068823106a251a41dc0a9014e0b64192483580f638cc49c8f3911ce23fc49888ef06ae389a411c6310c9a0bdc3f780a9014e0c6c70e480d901a368441a85930b22239c4114835907602a4015883503ee37b40f282f710f1368649c8593108924c6016801911fe0e1c1ec8daf1259239e01680191e7207fe1e781ff079520ee32680ab015200ac31a85dd03fa38f42b78dec901b250440689311076167c1e788e6901b20ec49880a70052167c4738c590242245c4068e0f1b42043c32491bf10f931ae285837718d647faa8bc5b909fe1d825aac4f909fa2d52a8ac25d01a6022a9e8d3d12875544e29595118cd2178276ac5170a550fe62de83f91daa156aa87d1dd0aa94506209914129495436064868eaa170fbc64953a98b6e4ea2740c5bd1d0154268c687bcaa0f37d42f0550589662732a81c5db0bc554063148311246153fe55c90ef0bc553f61869136a81350249f654fb84fa470c0fa81c1057d53e60e69300a9ef09f495544e3869a138c1f45085861e421265ac01d196952060238090a56b2c7c37e9059855e0afa80fc5cb0ac53cfe285837708dd3826a4080349beb10a479f46cf8c46165c36792b511911b3e0f2949885230a447048dde85230a44102820120610a4680f820b20b107fe1c384c70705073e10681ff1be906b60638263035a00f411a820b05221b3c0e74dad8caa36b2244c627091219c2a7ac501237153ce6e08507097653c6027846ea2f34bc421b9178a9df0aa418152cd88764b32a76c5c90ad153ae07080e509d544fe21e913ea9d3058c0ad8e86a9cf42bc2b8905aa9cb30e44f184a7184d4b1621092c4a9c702f4033519984f608c2791d199221d3c7e1ab86ac9e2b186427e87609e173c2c7334f059e0a396a788ce6d1e2205747914f0b9e3e05747854f059e0a057478a4fb782c605847db4219843202e2a70c2bd067d537e1088068a5d700f40324f89a5d604ec0978f88a9bb00b41c154db81ba044aa6cc5070a65535e0e3822aa9ab109427392b0a9a7065ca68c5070a5d3d467ab83a71ea1322e6458290a997285c3834ef9a6ba13ba22bc03900c905960cb85070a66131c264846b02ca532c22b8d798b8e17145578083177d115e28381970a66131c23594cb0a5e058c0ae8d79031a115c2e585cd21e5115e0cb85070a6611ac25d84c902ca532c22b85c51df9115e0ae81631af2517477c8456a997058c62a866a9dfb26f404189729df304bc77e83a71df143ce0a88f0f8036532a6bccf0b1e1e0e9c6bc416582c6065c283853308d63154250816502ce43cc9685477831a0542779c191024935fe77994771afd533e038806f1d1153364de8bfd021e2c2aa65c031070553260948e60a98f01c41318235239d53162e5856084ef06fc13b81f4a98702cc08f54c18c6218cc0fd80b302495176073945ca97f295ca5ec2ad05ea013416054bb9a7a0e44a4ac00d0026078aa49c347270d47ae2e38258a3a7037c0914ab984fe07ea55bc18f02492ace28c852a952f12cc27e8d448d071a0c6c34a738a0e47aa428c4fd01f6116a165c2cb13de21442ff86310c6e2af4559859d0b422adc5508d850b860dc41a88ab11d465252428c2cb13de214454b8abd0b3a29cc55b4a97859627bc4288a73156e167c9e78aa094e7)) (q (ReplayFast.packedGroup 6 0x4bc08a48999c6a3122445c01d0115221e05e92ac90f3032467b48699872167452a48658b3a28ca42fc85f206e41a41008e1890bf217c10482031bad217e80a820f1bcd2176a0190a089c3063427091ee907f3b3c7fa8dce9067080c1048de09057400c35dc6bb1fce08246de46bb841e080c6df42919e7a0a446c782051e690a4635d82071af908761488833043a20ac1488833043a3752419c291041a083c1018de49057081c6e8482582ce21fa40fc627271520662de8aa0902f26549728974902b0e9c1cd8e30900313f427f8bee8ff316e49b847db887a4d623dac615226d1e6e3108fd68e4f10dc2528454881717242054645887203ec22a402180421e6c39386450e4e02a4053807500ee0c8474f4645a9661fa2010c8011e7219143fc87b50042205c40f47b590d2008430a882b0f4e1e4440a88250f6a248c44c87db12691ed6010859d106620fc3da8818902b008442f859d10291fe679c8645104a1e6c010807b00ee21742ce8833107e20643fc87e290bb01ec03b89231132201c49a87f9829a06741ec8fb28fb7086c40646458fb6170c79c8e8b0c8a1fe2424c5c31209191603d80770c8a0b2c432884907b2053466489048c8b01ec03a885d10f2020c32288a307b23254482464580ee053410d8645120921e6445821b11f9217603c8077101a222c0a68cbf1209203603d807500f201dc0418ec91d120f640a688a28ff301d403c88f310ba020c4068c8712091f6e3cd80290032041474587db10ba203478347db9e72006401481050f3601d403b8f0710f21fe43ed890911fa228c43280fb0106053472a47db8fb60f641654869862a0c5c1888869110d225674a8f10900320046d784fd09fe3ce447848019e723aa23fcc8010ff20f64407487980f601d403b8c4f10f234347d9487d898e14ca43cc07b00ea01dc6278f0c90770dc444d8c9a8817142c1bb840a906b0dc489f4825804223dc2ce8824905f131c802482b9fa63c5c165479b814e02743cd81a6903f22fc2ce881e9047198c38f943a8f371fa4a56802b102e00640ee87e929661e6c2e1866b0dc60ccc91d479b8052006487547279b5e3eea26bc3d90b724e8426b46e98b8a178235dc20904223ca234ac2fb07a913b617b92d50152027437a866a89b3140433544d18b8e1782231c61721710f362e18e46843f086c1e641098c0a183c2c14081875a3722010c0810042042210cc82b1e0501fe74b8fa702c23c4a010d3ad043e01fc05480a70636008410c82bd1e110866053809d034d0086054821f014e0c6c010809d00ea01e46708727294d008610f8211004201ec01580770432143435d846309a2445463c852309dd134643e88c328422272231c56b0b26166435d84d1015602a42ee932726a6238210cc07b00ee086428084ec8433087c01080a70156027405482190412118c03b83231f8a4aa410f80a9014e0c8c10480210156027410c807b20de3dec83684d509060eb446e8c591221118e05480a7064641ca03fc021014e02ac04e80a90432087c03d807500d600a403c807707aa193431984d1024e14842ee8463041241348338f7920c23adc7e1905f20d615b403f4463814e02ac29080a9064620cc85a882e843f0be43f4421d8412084410790128293086c453410b8152029c1904109914e21144a38081041e084410480a900560c4408481f703ea21e47a285cf0216205c43385bb0436421437492410f1616b42fc830282173a2c085414588761362085c0a9013a01e403b82a510ce086c81190811f9a0af476141098102042c0a28149021201d403c80771f823acc8088161057a3c9a0a4c07b00ea01dc80c8ebd1f92058444f414580ea01dc75d8fc7202e058415e8f2c8213169c040810b00ea01dc1d681091d6a3a1c641814d1d7224b41978daf119a243427e94fc82130d1420c821f0436087402a80a700d600a403b80bd007205140a48695010a1a6491392470cf2529422b810908f204847af414980ee0fbc7e54145828a05248fa410b80aa01ec03a806b00f201dc8308eb71f86417c82680bd007205140a48419068a087410f91f4810302ac05480790056042c040846303ee4eb44a38941114e3a2c433821b0bba1e6a406c895043624a23edc21b112a0f64445479b8f3615bc2b6904e8f3742742b890528ddb058474c4463821602043cd82830152027403c85c31b0a4e041a881cb0fb60a9417c82f5055a251c43388a7058216ec10d908501e6051c376866b22021d442798463086a1164486479b9d1601e49d68947108a229c433821b1bf20a2c46682f51bf50206040879b0fb73a2c085479b815202743f482a484433a447854081997a0202060c8350182357c11a8d64818308dc11c8dd4810301ec03a806b00f201dc3cd87db128e4aa44538e1d1b6e37f46b48e1f1c0a367410e821b043e030420c834502f60374110808123e91e6e08580ab01521e6c2ee85c30bc51e6e05485c30a7a18c42c491e725fd1c9e03a80791d5513c630290e089a301ec03b86030a0213ba1e6c5d1212d042e1e6810b09a24eb44a044d1879a042c406857109a2164c9d6884489a302a4053802b12720be419081f71bd10f36085880d015200ac0fe80a7064a0f3449e85711bd10f3605480ab00f217741e68dfd0b5238921e6c07b1c3d042e05480a702160f3431c8324879b) (ReplayFast.packedGroup 6 0x4a442038e6f05921a447314345836239cc0a78e5302f601bc73380571bda103c21384290d4a39a47378e6b0e5e0d142418935071d0f6e1ed8e6305920e44012832487b7399c4738e5f1cc604540d88e73029e394c0bd806f1cce37b406c80230052490c2418e6f257a334a1c8c5730363399c0f783dd1cce06c40f7c3db1cbd06c67308e631b8a399c210838b1cb615d40a781431ca605ec03780571bda036463d82c9056a03c421a8dff19461a9420392430e66476c3978485122207bc00981ab03620e4436e8e6b00c20e9410a438b87161a8e13e8e6287170e2c6fe4675925207d22bfc5271cad0e2e73388e7029e050c33a827f1bfe15fc729817b00de399c02b8ded01b200c400d8023005200bc0128c7d0d46456c1c58cad254e39bc23c84290a421134a1a81f48ceb51f408485830c1a03c22d3cceb1cbd15de0978e5683c3078473841e7840a374400281e6871700bc6c8414f829e0e2c2b9ce7308330a04731438b829e0e2c72f83dd84e6398a1c5ce670716396c08a8d5707ba39840738e5501d203ac6f6802f05ba1b240fc43dd842239c21c5c911022a0f74737842307150f6e4788e6a87170f6c02c80e71caa01bc6f6922b244e328c8ed80251cce15d41c5873300260b241cb847902490f7647b81151aae0f6c02c80e71caa01bc6f6922b004a399c2ba89090e660eac1648ca71cd90f6e0a780b70146039c72a8ded004600a4049817d02ea39bc72b8e6319a6333c13e8e731aae397c72d82051cce32fc962414f9cce106473983db0052008c012814f017202ec73188e11cb6039c72a806f1bda15d421085731cae05d41ee457381760b4c26ac935258a355a20cc3db0052008c012814f017202ec73188e11cb603ac0738ded006250fc2b58e671ce210647348e0107c60faca488e6b0592104c1d2842f0f9207b220cc3db0052008c012814f017202ec73188e11cb6039c72a8ded08321354737857302ea395c16989350cfe355a2b9c06f0e6652ec16488ee89ab01bc0be83dd996e1cca1edc8e10603396c17fce0f1ce1053e73188e11cb6053c4888e5f250e39820a7ce671cd6238472d8dff1bd639740d7840f00b2039c72a806f1bda036463d86751ce610a42138e6f1cd205f426a8935068a1a8c91586a503c61af491386b10ae615dc0a794a507ba0f6c17f83010902169c37b4675835e103c0738e551bda0e2c2ba86db12461cbc0be86751cde0d142128e688ceb19d46ab4e0f8412355a700c3e907c614142754dff9b6e39aa6fdc2311cb923864988dfa8d9331f46fc8e73084215ac0378e71075a23843644dfd805e07da6fdc02f03e937b66f68261005e07d40898dec822f045c8ae94a49a6734cc7294df98afe51ca6f6ce5b04d239741308deb805e08c26f2c261004a492a6f0c6d91279375e20a88789bab00940904dd382f249da2d4c5a91cb937461028ffc9b930a046e2c02519d536ce062813b00c9368e0388235239900966ab80251cd606161df8e70804b355c6d18e571cd636dc0128e5b1ce208246d98e6f1cc606140348dbf8d261d2c3ce4dbd8e9610b26dcc2091ce136de0648d569b530e6c66d4da58022355a0c2c185031e395c0978e529b2f09a46dc426b861a3c8a0e0c6690bd104560638d56804b009449881c0822724a473140259b4a394c6ab8db7018a04bc1358e73022a06dc72c803d00c61a249058e6302e6062c01291f1022509ae6ab812f018a05cc47b8d971b520004001803d080e3964133826b1b73397c9338e5c9b5336a46db80c51b2e1ec472a818b1cc536de7388d570166083c72c8e6123ce0b647314115816607dc7388e6703ea0b242b581731aae0eb46d98e6f083e24c472984831b42457408a4db38326398a6d8ce59041e39c26d4cda5025e394c0c78e629b4f141c23a4da59cae368e0c28e629b43120c1ca4d978592070605981c103e9364616481f49ab3032436b4025836e396401580251cce120c23f8e6f1cda334c6ac852701ad35f61318d591cbd07ae1d682090ae207aa6b4c2771cb9002e4a0820f1cb2398416e86fc8013002400592e89acb03a48834d279a4e39aa6acce6b1a4e399c06a8e571aae04bc73580bb074e33c49754d278826399a348c32f0d213436097811f1ca5313e23c8483189d33de0bf817d02f2394c72a8d271cad31de8fc892918ee399c2b58cbf072933861648ceb1cc1336673092071cb133262f486690a6532fe1d38e6a997b398416e8e5a995f1eec8b44ca99cc20b747294c9583220482643c5711ce1320e1698d57126a082c01e8940989f049c72941c1836e070416249418192019a49ec0cf086524d61d38d5692630b74730471384d61c4a271c42509c524a616c8e60924701c47ce491f9cba3cbc72a4911840e39c2484c5750842489c924839100260e2a47ec0cf04da08141d392c491ef105c73548e191c23982478ce710df31be41088d568df315b41d280cf082623c437c839091e3033c1d2841311e223ce3a3843291e3001c06783a5248e019c6ab48ef831e04942468e6d075239c2473c4131cd523860b988e11cae049483a8e6291c305d462b8e548d4f1a9c24f48dd857e468c46ac04d0209230e108820b208d22fe7fd88a79b8a04cc7b448a3826604e409d8eee8933047431d8498913f48dc7a4489d913a3d4c1f88e6a913b0fcc1f68e689137))) (q (q (ReplayFast.packedGroup 6 0xbfc0038e53001602ec6ab80550d1a48ac90490770d124924002806903d20e34733400f85fe398c0038e53001602ec6ab80d51cae05dc0078e6105920cbc08a807100de247a08ac0071ca6002c06a8e5702ee39ac05d8d5700aa1a343448113830a01a2033c1b70016028c0fa403f8a4e39ba009c1b7195d001e00381ed1cb5001e733800723f239ac1c884791aae0e9c2098c870729001e003839118fa004c72d81130c6e00fc736848b23622c7c0098cbc807f0e440058d57000e004c72d81130c6e1a2406a8e571cd602ec04f809d001231f41de813b03561a3c72c8e650dfa06dc1728cae80271a246ab8db90016001c06a8e571cd60e4423c80bb1aae004c736848d1cce39bc209817903de39846f28e6280270ef409d8068800f399c72f81ed1cb609946ab8205072211e4003868923f247f401f8c8703d2004c1c9403f800e1a2472f81ed1cb609941c884791aae0eac7368c87091a078c73740078012009408f8d571cbe07b472d8205072211e400580bb013e02740048c7d059218ec0038e6f0922123473683ab0356019c72c803f022a06f46578e64800f09946ab82050016107c0f781791cae0b4c49a81b103ce001c68386da83df002c05d834483db00240128931023d078e20f91f9001602ec6ab8055072a0e5c1d3800d05a607bc346400b8016399a08bc03f0766250208ac009004a047c16b8e60801739ac00581171cb609946ab8205022a0e9c2098c870cfd045e08b827f2642002a08bce6b00be002c6ab80251ce2008410883bf0172089473386f91ce607b4214842703fa39bc73482c903c632a42418117294a000c3978693036108967388e670ad6103c6ab83bf00161be473984271cd2089491387471279002e72f800b1ce107ae13b86fd04b906c61d389408017002c2b58419001615c4733400b9aae002c02f8e5b041220dc6ab800b00be396c104805d09e206c431c82ef00ba394c6ab802507ba1f7a0d8ce610016398c0578dc4801700846ab8009004a31f40058209041e396c72c8e610f421bf40db82df081e0b546ff8caf1cca399c69681b1200e395a005c00b03d6161c0f5800b004200943d08e67021239ac6ab83ad0042002463e8db707b6396437e81b70c7232bc732838b007e1cbc349894083d707ac20cc1131cb50f6e6ab83ad007a103c00480251a6a019c7348689084a47e473783951b4232a462741eb801639cc6ab826d1bfe399c21083ad0cfd002e0108d57004a09d473580b91b6e0efc20784271cce39a4112872d0e5e476c349800b07b634d401e8e59254207ac72d43db9aae08241078e5b25423962005c025004239ac6ab84271cd2399c112872f0d261cb48ed84291cde103c1df8db704ea07ac72d858107b6002c0328e531cc20f76803857687b7355c0048c7d000600fc01e8e651cb21bf40db8caf05920b9469941eb9aae0024012820903d601a473182c91a1a0c8c1998e56872300246ea438b88260e6c64741ef82f2395a0f6ce73085239bc02d8db7081e06dc0df8e591cba098c6d18cf703c705fc65441b1825e32a2089c11321dd06ae01e80bb1b66019c72b820b01aa397a0a7c009004a11e423f8e5305ce049a02bc2710ce9002673388e71cd6002402b8e568013399c1c58e5b126a00a401181ab1ce600247378df51cbe053c6ab8c872191053e0d58e730716396c0048e6f004600a402b8e571bea355c1028e5e80af37fc02b8e67029e369472941ab9bfe015c733814f1ca639ac0d58da51cad06ae0f181ab001239bc01181b11cbe39ac02b838b1cb637b473385751cc600a49418333126a355c21294551a420804734872d1cb21dcc12385a90bad078e7358e670716396c6ff8ded09a906c6733838b1cb6355c47e8e6a8357399c20c8e731cc609cc0f740579bfe399c0a78e5308fe39b40048e6f00ae05dc2bf40578716396c7338e6300ae09cc13c82811cbe39747398071035e15d448892ce80af11e41c8838b1cb607b473082c91cc6399c0128c8700ae24442d340578716396c0d88e55029e394c02b8ded005e248c0f18e5d035608a47978e5924ce08cc19391cf1cbd07b673384790716396c0f683db190e37b41c58e5b05fe1cca1c8c0091cde06c472a8023005200940398e69084a139c9e580b883db002473781b11caa009405b81ed00e639a4137c4e70a4107b61378e5f0716396c0a78e5300ae37b4915924903da39cc13d8e5d12221ca20f6ce671bda15d448881ec84df0e2c72d8e67029e394c02b8ded04ea09bc7398e5d0aea01c48eb8fdc87171a8c731802f0ce9002601780091cb6398c13e8d910012396c0a78e5302fe399c2418ded01b237fc921831b80e249c472e400980120e2c73140099cce0c6c7398575029e394c0bf84831bda03646ff800924850e2e1c58e5f07ba0094670431b8716397c0a78e5302fe399c2418ded01b2009413a8dff07b6490c1c882c91cae398c199831a87b700bc0388dfa87230e2c72f8dff029e394c0bf8e67090637b406c8c81248653241648dc91cc50e2e6ab8115029e394c0bf8e67090637b41028345990e34f4a4a83968363399c4738e630722009465b806f0716396c0a78e5302f606c472f811507b615ac6f689110e6506c60d88e73029e394c0bd806f1cce37b406c80230052009413a8dff068a02e406a8d571cae39ac09784131cc2) (ReplayFast.packedGroup 6 0x1e7e30c879e996f0ad497a4cad8b8e0a62654c5b72079301e2de8c06994f16f49954ca38c4e45c2647c4fb2761321e0968dca99070c341824c818c76501263ec733229931ee159936098ef166c97b4c4f809a466a568c17b29b52a9e025834707fa0e0a13dc27b1aa52a763019078949f141c264852a937f293c2ce8c22875f12fc1d78c84926b07dc95085410ac524c6151873892530d648bc492381f64cba48fc631247a4b5c97f827f23cd24462e28dac839307c40e449098552461a47ec619238d23de3138ca525c219c2478c4f9029a4e32477c637269d239e0ce943a91c313ec8af41e38c32078a45fc6151fdd216630b85910a6e16f48ab8f1e909f13f407d920f0e4d20de0ce911710674704a1d47c98a1214ba3e0c35b086e03ec7a747b18b6e16fc54e47a18a762162122c317010613fc89582448ee7185c30c8bc48ed30764a0c47338e6612a44df47338e6612b42598bc08e67269425289a68e5b541c2f4467b80e219ea395c04f0e551b7621f84bb0a2e409424bc4e5092d0ef624d80df27d907ee37c81fa84fb31c462f820318c107ee36e82fb03f627b410e8967151e067413e917b054a4f94415427d843a09cc2d3882a83f703cc1de86dd05f62a8c0fd864904fa4e043a0872d23a6122c06f94c325551cb617d874101e62a8c0fd864904fa2ab42508967057227b453887330c264aac39680b326ca10e43b686690b8a0d3c5534741a4061b8a396c0f3154609f45568aa913da29c42bf92ab0e5a4d942e28aa08e672aa455180f3086a18242bf872d06362a82396c5b709f60d6c9d8903d041e367c087921f154909f64f68aab29fe16d433285c30b8a52a45548aa1155a10d42c984fb0ae507ee4b38a7118f2192c0fd8633298209f455284a7021e3e42394cff11ef204bc6f346f985ee33fa1dec3bd151e1bde17d86dd857e181432643bd89921b744f691a114e20c542da89670b86171463c8aa9092a2aac2c98aa523a6079408783bd21fa32d40fc8f7e877b2a8427f83bd25ba2a9a36ec96701e613248d08a711b5a2a9c32b8a8f0db629f232bc2fb0cad1b6e0a68311033a240c79092568caf0afc302864e8bd7132432943bd909a213c30b8aa90c322a8c1de8aa10cae17b42f58aad0dba1bdc55386db029a29f237bc6191546140c32a861724422aa236dc3d90db51b762e786171552185455785d1247a2aaa36dc7690b550ef62e483bd06ee040c080913b0ac1125625f8c50875f10f4900846f009e0e0c018834b092a126c0c891d9023e0ebc3718faa8d930ab49ca46bda31e0b32355c2a90d551ac6209842e8d5b10a4a1f401188260042351c5b727ed1a461b794ec8d1f469c3e787090eca4ee4182467f862e0c4454641e9884a07a233ac61921e9175e0a88157031a13a22d6ce2b07de38a22c0c75d1f2d15de2bb8581148116a600e802f0209169e0518ce68b034a7c2bb8355146915fe0278cd48aef391494f457581a2023a2b9c35b273d159628e853089ab16b49608302890b0ab49fc93be88c3171c6d64419a2765312207c3112396240a203c1d9283d0f76070946887b703441e2c04701150ef6285837718d611d40ea81db22210e5e668864c872750b43718612872317042de8ad0871700bc00d81dc86f30c446a243458a16461218dc5c522490c062db92be85ff0bfc83f90490402394217fc8331bee083c81042dfa03a08246ee42d38b8e3a4a14ac35b0d59091e1bc83c4846b14f42b24229a97a52b2112c19d06561c7c27f866283fb150c2c141ef85aa07c490386e3285e32ba0f6c2ad295a0bd4a59833906760bac026846083d30d1c1f441e786222cca0f1c4fd01f6471a004c0091da63ac411a8ecc83c338540df8ef50272366a0dfc133025a36020d5c0b303ed061614f83388027017c009414f84d2248a08acf89117d044e18b85c10e81026618b85c1010613fc98d40678b96159a031c2cf08fa464a02bc2a9021e12b478e403f84360aa41878302804b075c08182c4801f0a04944400b81c246e2004c009210e08e48184009847608dc8144007819a33f2002c0090592018c72d80071ca60014005800f0dfa39646be8d68801f00fc0074009800e394c6ab803f1cae04bc00580bb0012009472f8e631cce39c41d694df251e1a243e08e54804b018c72d8005000e394c0058e63004a39746be8e59036e015a012ce6300c6396c01280071ca6355c01f8e57025e002c05d8009037e4a3c72a87b1007a3964123822880c7001c7298d57007e395c097800b0176018c72c8cf30d261d2c0028e6b01320782031c00504ca365a012c301004a398a01fc0050016035472f8e6304c639741328e5b0132001c7298d571cce018c3448c77029e120c01f8e6c80c7002c06a8e5f1cce001473182651cb6320c66c40059a4e0012007c0d70015001673180051cb6003c012c9291aae470c6d8400f800a396c73180071ca6002c0518d57004a003c0978e611cae0b64725400f801e001c729817b1caa398c004928e801f001472d831b000e394c00580bb1aae01549048003007a101c72c82c900cd00167318d57000e394c0028e61025e395c1988114800b0bfc00580bb001e397c0c28327052a0bfc00580bb1aae018c08980010009061673181158016028c01283208227002c0038e5302ee395c16980bb0226355a002c00f1cbe)) (q (ReplayFast.packedGroup 6 0x414a7a850901f6022c9644803886e1e7a3f8c2fb0ca51fb62c989128b17184480244d98a0648a2152cf811e7502be056809f034e027c057884f0fe20a9402f858b043a0af414884d900ba20fc6bf81290fda081c7b247ffa2de132430190048ffb485490d47fb8d763fb43fbcdcf04023fda3f8ce450f320c6c2e389050fe2213c05691ad09b201740138023002e041496388c11b161fdc26c80fb1f591fc63f8819d09b11fde26683cb0ed20e1a3f6c05d025204d46d544d9a6ea13643f2c4cd079d13663f6880326ea213c3f888110b3a23243d587b722321c7c8d394470a1a1f942e384d90ffa130493544d990221fb4401884f0b3a23243d591190f32469c28784d90ffd1fb69ba83cf26ea128426084cd098e1ff440887fb0c42462c3d6874f0fda03cc39384fb21ce1fda3f6d375099a204425087f109821ff4310918b0f6e1c7c42787690fca0a2c65287ec9197104c1c748a78b7e49b2427c821114e13044658821114e13343ef882d1086213c41348cb914e131c41048c58c2211d2460c05d114622a66c9812d1af5229e1e78820909b0c4c7c3910e8d071294341881b89fa34d22a6c54d23c11b962de8537293d162e453884d1036204437287fb0b161ff426388a927fa1faa2c5c507098e33746cf858b106a1fdc1a8930710111b96453881b1022229c42687f1015a017c02e8023118a1ff42528d8711821eb43db87090e9e1c7c18a84fd0fda0544194872702b636d492b8fc30dca3d82462c4c124d614347338d42918312946c387b70e3e0cac18687ec915302bc05682c9064622a245dc105021922be02f805d153a486a453c8a7115e3a8408648a7815a027c0d3884d00ba131c08a484d90361fc402e805311da22bc9ba8315033a229c426910b10d52136029949b1176197c189884d25b633fc0ec88e30396498446f48bb80a6017c1958719193e51b48c5861f11c522be056809f034d22a602e90af1f0611fc859481ba5de451405780ad0646017c02990b70c9a18c4a7388e28fe339940e5881b1196230402f88a9118a22bc30e87f110ba5184a1983cf117612847f44e658fe2017c42f881a919715ac457863f28161fc44658e649ccf12841e74e6580be37fa465c56b1195398e283852a919702c405785dc915f22a445788ca9b4313e4a584d35894a4bc2459c20b1be11fc63f888b3115213046d047f18fe222a4457c4cd1b411fc617e87f105ee232a3f8cd350f5a1d3c45480ad013e069c3f88e5d115e21f6283887c9a6b0bdc3f891171195166669a85991892167c5f245998b32164c5f04d359476299c2c88a6a902b2054724900921f5042630786050c1618442c49399021109e613c8d34902b3e6440a8e3a94df0c5c5374e618b26442272fc6010c06132c8b64e5d89fa03ec3934e5ba81e11946274e598a8206dc2b14d4f87de052a10ccefb1a9e4f8a03fc21900fe058c0ad8e84889f1404283844e9caf07343788d268d3705345bb44318d3610c203bc077224611340054e55829a332a210c4210729394e30b86191849394620883ef085a1a6e34d80849c9703ec6474e458b8e17a2720c4c71c7b141c23b4e33a22211d2704c4fb06b63a023aed3911c11113632a8613089711342258034869b0d349fc45818eba160473f83f31f4138be18a87be9c5710a42904417882e10ca712c5011da9387e29981870a55088e2de9158835f06bc134822282f750a4727417582ea05ec0bb8fae82eb3d8c0ba8f6a9633185458c4e15884e0f8a708d14b27e91ee603787b89c1f062c0764bef97762fbc1ac8c049c03444c88d929c957f12a42578abe9bff434493c90689bfb13f498b4979862e2a024bbc9771bfa25fc25289789bfb129c2598b1a92ef25dc58684ad162537ee0c78183067647b26fbc07104c648aa6fac5090bd21024069835e9bdb06749e8493b89f60d6c987829482a7054c49d84e108e137ae23d847d1f1d100e302860f0b090d7e204835f080537966f28c090b822b6a6f2c5bf0b7a2af26eed3af15b616ec6254dd58b7e16f416546bd8d7a0caa676cced22d5374630b93a89b97467448146fb80325372359c61f0b2e190a33dc263019619ea149c2a90c461bfc38b87ad0cb60b34167832b065234ac06582650d661bec1494dc9832e1efa24cc51f093137160798dc09b07360c0998ef69aef04c46bb425780ea095a139c32104e64be26dcc32b1b6f47044644db1823603c26d4cda90b3a16845bc4da9a6be28926d2c4fd029a10e46d1d17f24ad36861e788a88d1f053427c868e9b3f10f447c4d9b832e494a472c0fb11c934f625d8d3d1b81365e3de9235248217d46414d91a2324a326c0cf25293a3dba6becb950ba22e5a419c83322a135a628b933e9aaf495c286930c892f111424b887a89cb1234272887a9a7b409428b92ca9a6b18143058611291d0c0e92b830315a2479471f4d338bae13ba470c5bd11c1191627a86448f4318943d04d2d883e368244dc177113513b617d84ec902b0e9440a4d278b764212690c4f72599073e10581ce818f031ca6f4ab38a022aca686c4172955092610282489a0f104c6d44d038b9a46220fec63703f933f6125919499ef142c9dd4cf38b8a340a22bc0bd08ad33ae14f91ea99cf00e4a714ce18c6e52e266cc5c728a13346281911e999f01b4a674cbf887a53ca65ec02d2425) (q (ReplayFast.packedGroup 6 0x6744ba40dd81ba053c2508e331d660aa4149826516e6409c27e85a30b7a2dc499f8d690a1a1a3c5bb45a38c2a22fc2c78e8116f50996250847d032e1c9c1328bb30b7a13fc74c4265894211f40cb8727033e066c1548623094a13f474c85bd0b7e234c4678bb50b46495c38587110e12327c38087d50e2e196ca4c929d234e0ca413284232399168e0a1814d204a2eda23ec2a90c460cac6dc919727a246443d786bd0e2e163c2ce842308fa1e8c0a687090a2a53bc3b792491c7d0a4e154862309422f145bc84a509fa2f3c708819703361c9c74c8bb90b823ad492b870b0e1e1c443848c9f0e021b143ea87170526232432d9499253a469c194816f0ade168c21187891f093ad60a190251d09384615486231b72465c9e891910d7a15bc28685cf020e077c7088bdc9d6738cc30a8b43167a2cac27e8afb032e3a642de872716753a6630a8761226e48cc3e782830a1a4a7429685cf0cd2178a57dd1970f7e14342de933f1675053e06e84a11c662bf45718af7094a13f40a78afb0d1e143499f8af50b7a22fc6a1c59d13f9037606e8e988e4f142429940dd8c4638cc8a88d43223a1eb43d587b708461c243a7918d0e3e3ab4154925729de0b3c166806f01ba09a4759910b194a4b644d2904502be056c3934eb382864fac0a6902516ed3ab67198b2b25b2260a74ccafd15c62bac57b861d1a8613f4419850d06f2065c2de8e989d5716dca4b4ea9861e4d32750c9ab00ae2f3a74cc7c915e93a5e08782a91d2e461a748d11924823a448c94e978dfe1a043848e918a1a3a4492b4e95821e143c3404e93a32e1ebc2868e91828634a26a0c1cb1a8233041e98d329c03053427c8fd0829f12847128af881970aa430e8e012226442c3d687ab0f6e35240bc8709231a1c7c21194ef059a3294065814e9d132f1425989aa9d0f2cf425989829d0b05345eb4e818c521d8491a86ff0f9e143416682cf0cde077c08385cf1c2139fe27e84f917850c2610d83089ce7071c11744dd839a4982184c3d90876053418484dc9ce30a2c1224e6f8b2e2f72736c4ad167d39ae29c8b7c9cd310f448e4e6589f213fc5db4e6181e2091c01a4e5d89f22bea72dc4f9168138ce18a8311165535c60c181249adf029405a81a687e30fc46b783ef07da3b5a6b7d0bb07e63b62011c0231ae20fb41f98d6e87e33b6c86383f12179361e5f089ab095a2f3a6b5c4ad176935965ed89a9095a2f3269dd2df0e1534d69ae8cd099a716a41624cbd834a02e2657c0d3011d1b860e690f905161e0c3708e60802f005c72d4c4f802e38ca03bc01700ed113600b844c8897005c225475d802e1d7254ec017189d1cb600b872c880f005c2034419802e10620f7c01703dd1f5e00b87d6923b005c9e14393802e0e4a242c0170909243e00b8cae9217005c768400f802e003a476c017286923a600b913a852f005c14b48df802e3b2a364c0170d91236e00b942c91b3005ca0f48d7802e501a468c017278d224600b8890918b005c65e48bb802e4a0a457c0171a75223600b8cd29113005c8ba4881802e454a438c017226921ae00b91388173005c05c4035802e00d2421c017222120b600b9114865b0c540ce832c8d3f1a7c51c4225862a0892413c315062e2a3a410c2a923b920662df88188aa316f42db8bbc8a9f072c980454d85b62ada2a5c621086e0aa42a7854d0a9615443cf454f8c4210dc57886410f5a1d3c355854f25e1206e8f085f31a8920462e291889013167450644c5896613123fac089003e45523f5c5bf0b6e2ab23efc14d0c8a474492b4799861e517a382c59d0b1e28da2d6c3d9043113164708eac86cf2f2c9e48be0815f0d6c5b9405f8b8a451a02ec3670e09014e06f8120804f359409040238b5a35aa00bc0af004e0bec0138017004603f4a504023804e4bbc00b80270fd6133401384c507aa017c4389064802f005c01384c90fbd005e02980270046005c266864f0c0a412a029c7eb0046005c02987f511ae10dc02e88bb11ae1fd43cc85290cd616d4444831103c5017602e8023002e04140f047eb815e009c17d84a10fbf194c01341ff886e23f2056c1d90b9621b2013c027015a07fc1e783cb098e13041a888270fbe20b488b87ad0e9e206a30dc5c92249113e2de948a83ff009c42140ad9042009e01388ed004e07fc02980ad10d6113c7d684b322261eb43a78fad00a61e6418d88d109f603ec322845b11b649342809220889f1e64283866b1016014c01380ad10d64fa402985c311be4ef447440ad83fe009c30d844f00a623642568053015a008c6a1850d0a1e236c0a88d288c37009c0ff844f00ba10f431d849b24361284278c50d1a85113e7d6844f096602bc6a1850d05ea22ba227cfad0966014c46c8d870f5a1d3c72e41ff804e4dd2086c8c5058902c618888f0813f0c446d24027804e0b4c0574027815e017c0138023002e242c33484f30a02141c28483cf020a128426085290a46113c0ff83cb06a202c42ae94b3013e186c160810d09e2202442b87ea8c371e6415b86130c36462c3d6874f11024df4408488183664bc4487481186f2223204fc88110222474087809e816302c49c08e4683ff242c28481fe92171e6418d922103fd162e2c582c483ff009c00b81fe91c70414a5948c18872078a427c0fb1de1027e48580ad013e017401180170a5e) (ReplayFast.packedGroup 6 0xab4010810302021f5c31c8cb703fa34d425e83c69a7b332c156869b002618e469e8cb703fa10f425e8d0883fb21f436a80b70bb207f269ec69b002618344174d358c720ab4010810302021f5c65b836306da1194432928b0c2607c45eb4d098c26199c2384ccb8d3629cc0094cb78caa10fc3094bd7813648ea3fcc14d0ff12f3600e81d7058a011c6564bc5894243da57dc3cf09424472462c01f11891a6e009869b138f2f141e7469b8026047418f85e70bc219a42e386390dd247b4a2a91ad0a5e148496182ad0c72184c1e5834f0d4205420a9c2ad05b63424090411d89820f3a009c11d15f6271c009850d0b9e176428390f709422c0c0a9869b1c3e14825e0c4a9096a255a009c9c70a0e0ab431c863f00421ba42c381f10bc2199400949c795f604744e384f095f72bec5e08e63178b12844674bc1863e18e42c381f10dd22bec28382ad0c7e0084009c5830c1a150c432847528323c3c00948658206219257dc11d0c7e133c08e89c7119e544a2a8cbd70aa22f7a4e3cb410e6a16744dfcbcf094a2f1239aca31094a28ba0fec0a526a1047608e81fc8933166c50941fd893207f465f84bb1b3e1ba41c144998932047608e88ce8933047437485e10b6a36a48a8863f0c2a1eb43739165137e24bca8b43218c1a127a08ec4a10c722c0c5e685db023a10f457d84990a86338439a832105ca1b8c3ed411d96822f342ed85d90b9e12845818da90c2a271c5eb811d0a1a145c97d87cf22322f0427983150ec12f0658180210a6622ec91d872d1016209c5e0411d894204745e64bd78aa216e45dc4bcd89422f3428f85e10bce19a48d6853295f732fc57d4bcd8942544a5e1d4f108e12f062da8e650f790ca61958329032e0a0c664411d8bb617640108b450172047424e4b459f7e07060e0852a968316842cd84af14952c0e01086d38b8a1b4c99f4afb8706367a571ca9d08e924762ed80b891a717642c348cf8b9e44723bec2eb0efa0bba461c5171cf909162e0824490cb040401a4809851632920f1c43703c51f4628085328f5f13e472a47a3895a12944e1478983e251b23bec31902411dd622584848edf037c177470d996e5122373c3151e291a3e223891c8cb7393483d88c3163e42aa2d1c4ff1541152e27e84ff1765135618b8aaa88c311f44f641af80ae2c0c5f08b47035e13545ed8461155e16fc21f86550a0e0c443358d7917ce086ca77870d0dde1e446a0824289ab0c4427c814d24ae1c3c362815f19962f520afcdc10976367c079815e835f2f2c2a58bdb0a02195418882a9035e19ac4058d79155e2f9c10d853929de135438685cf0dde4c84120454b86220aa430b8629029a10e492b870b0efa14e45f343038f7e366c91a41af8b6e2f9a0a7c5010c2a1ef491992411aad03762e28fb880af03740a781af00ae128431187e90a0e0c0c2a585a30d1e196c32a843f1072040418d935d1a65196e250865b1cca1714369c72d0e4d1a3e18886150d1e118474887bd0b6a462440c468f8942168c32d850d10ca1a1a32dc2651ac9168e18886150d1e143c700850d0b7a099499f8bb48a97168c5eb84f90a95168e2838d3d1d41152e1888e8517ae332c3478bcf092f143413243038a0e12845a18303092e396c69e8e6d1305125e30a84970f5a202446444978ec216dc5a243038a0e0c5c53e8b450b8e19ac4048609235249ea02bd1510f5a1eac38483031a920c4492b850d1d2205344d48057179a0996283826486072d0c8a887ad060619542308a7d08fa0c6c27f8b3a860745443d587590f5a1dec5a08b450b6e14e44c188091946155459f8351052712ec6cf4265897614aa0d7c14f01ba06bc74384a11d12099473f84ff09fa2ecc6b48c7c84cb0aa425086230c2a09941498bc30a020c0c37f87cf00c6464c5e0850d092d0c0ea5885b717910a4e18886150d1e380428685bd267e2eca132c3110942185425984a5052652c48ef826485270aa431186150dfe1eb43e782cf059a232498491930cde167428685cf06064cfc7fc87111baa198a132c3110e12099492b41af829e0a4c8a887ad0e120c44a779257029a050c15487ab231a188c16681df1a9244742118f1d02fe143430a85a3035e140427584350c06183435585890a6e14e45f141af8622188c30a8e7f17860de4754854b0b6e06bc28a87750dcd168e1888bc51d0a477c78a4293a2a21eb43a78b43167a13f423e829314f911f618b934c852713f44c180fb0c8a116c5a0835b1a062cea0afc16b02ca05ba0a7cafd0c2a053c3d68d431191053e5718afd02be053ca58415f9cba13fc4088af4829f16dc58040dd81ba053c3118e330c2a141c2d184a105260aa40af8e630a1a1a3c3408b771a7a4faa0afc2a90942141c311865b08fa065c296850d0d0e19c42c7859d0f9e1f44384870129de495c166815f1d324d342db86d28cb7141c32d81970a5a1c9c28681530d1e2f5c34dc43f1df1196e3d78e931d090a4e2838e3316862cac32d81970a5a1c9c28682931675196e5a1919715f6143472d933f1a69168e71991510f5a1eac3848ead1d22495c34d91510f5a1c2492b87ab1d22442c0ce8265829a26a20a7ce3315fa2b8c575814f0942187430a850704ca50ec0cb87270a5a2bd428682938b7a13fc91a42658c2a1c5c38a9119234e143499f8af50b7a13fca58414f9066)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x350441c4af795ee2a842dc8aac95ef16ec2e08bbc957f065c54cc0f302e1032e0658cd689331fac55485bb17bd0fa62e68ce287530dac157886481970fa4a19805707d215ac169859b00260c742e385a1188e12646d4830d01960ea46988904810302047a690e31c4d2a5ea188e13075a43021f4c05707d2283e00985071403170c9c081d50cd630142ff92d6922313fc27c8b068e6b0ef46e044af95322eac10d8b34889b13e45ff43e980ae166c2d089f5188e29944ad85bb0c460c5c25a8d4509f213fc52d89111481051e4f689fd12a2188c54b40dd81f6001202bc0572866051c02b9381039636141a880130c2a03741f484a1089a409c581937d095e2a8c39a8e71176512be30a84a9157e0eec7468be887d3051c06e856b0c3a462c3db871f095e209c2d083e8895f004c25785a116e64ddc55144af943e28040658a0e81bb051c02b8013089a356c9fd9027094212bc2528b0301b911369c081d51b0a008429e863702120c7437186130892243a1f4c317062a27aa06ecaa50b7603720a3c0572702170c0098615089a35e41f48af715462f2459e8f6d0552086c94d81471d4535e6a19805687d3113402b85c3002618546ad84a507d24fec2f08af9154a2cfc27e85cf0b7654026adc0570b86233c2f0430985520c2269bc5011a651136226863f1a6b133c3cb4c058dfa540c0fa444d85a60fa602b853d0c6e160c9c08d8500a2008400981d5021211341f48d0107021b8c8e18ce087d3170c1b483e91be92d0625484af182503762508615094a2be45528c051769015e02b82d30ad62d0202bc0130c7e015c2d08d35188e292c24c82a914ca27d430a8d370e124a6c06e84fb148134de4fa8a65007e12625a0cb411b5134d6009863f0b36015a66bc013190318fc02b4c47802628142d08afc980b0c4c27d8dc91d312a5e18b8a969683004c31f80570b422d0424c8c05061a032a602c01313fa166c5024bc581be3252468d2a511a12ea6a07810495c710f429e9438947b138407849c786de0f1a471c4ff1479237e29f8c4682330b8408c802691a307dc1388258880f008443841ef87e228b2009c0130b8607bc4e385e083df004c2e1802103de141ca3d858911a2074c432840691a3004c2e185e10b9e49d42f4802103de51ec2838d9b22f614bc299850d1789146e28d852e8b13006c1be85891af11ff6516859717751626a3d80210ac21834303860115c512162a5859510010b2e3b095170b760b2a1d2c221075a0e946ad8d8883df07bc00981d903de004c0f885c3088f15a42b194230c1e013c91141f18dd232ec0f8829f284a0c6a0f8ccbb053e1ba46c293810bb20da418d8ba90dc507be0098739002607bc00f85c303e200c447182e483e718542d0859513ee3a3452141ef80261ce400981ef03e207cc66b8447090a459c1c0822923da0482242c01303e207cc66b86010c1e170c010937f10e2384417244478b86150472d86010c1e30141798739065e0b96a2a8e4683e7004c1fa81f1804218e46c2938100a207c4018834925ae3d1424285d90dc648eca3a9205198a0c6446841f19b0a4e04028853d0c72170c010858919ae235c0f886e9197637d422685d919320f920f7c0130b8607cc0f785e10bd234d4a2d41ef823618ec0108d85270214f446f805119c204140f782e5058107ce00981f30b86391c1fa851d0ff907ce31d85c3004236149c0853d0b0607cc2f488df19c2111c0f78c81093e0ab4908888928dd237e9c085c30bd232646c280510c7614f42c1802119ae237c69b8df49cbb1d3c3b0845b26f9396e0fb942726c538fe04d873883e718e42ed81f30b09384617a94b301be301266bc5c30e46335c2b14dd5857a4dfa3e6c18b0f99367e98c825a9b3752b4a59810110e1342631d843d1a1135e601085690ac60df44744d358c760bd415688dd02363012623c54110c9301617782ed1cb251025d4c5c30cce328413987390812093c8f64a6982420bb23d1c7a32a0a304a4e2ca69182a12b44e24a69896612944e74a6386aa17048f043f58dd217149828df4843f45cca0e4013802634d410f85cf0e0a187453189db07ea165c5d48ded16cd0fd630e8a13144a0c34337911d0faa12841fa4a638c3a163c2ce8a1512ba289c88e93d10966065c43e8a4c87eb1c7c194421f802634d437485e10bce16d42e3822d050618546628a69180a087c2cb8ba916ce311c1fa8ad6843f284c5318a65043e27d2534c6150b1e16745218a15144e29a44fb83f5994a0c3489b821b0e2e425437583f5048135a65d485971449359618a8311062e29ea6a1c033003e07725f6c4ff17d934d669a80130e0a0b4c0fe8d43296530862598c210b2e292a4edc95b0b2e276a69ac2f5030a34d26abc43d093d352669484251a8130166028597148134d617a94ad2966352419d94bf0c7631de93f82e88e0b31dc3828c771cde28d224cc4991419136626c90f31a51004e00982d31a6907f6010887d03fa29ca6a4c2ad05ea52b4a5f82ea9a8716a4a56822903b9350621f85031a7b34cc07084ee9a6b0084665d4ad04520e2ca5f87d728d92d16a5f815382a60bba3fac5c50fea37d248ec5b713f11a6e01085312a262d140d185d91239146601085010a56387c2998519034a02e4444947e8b0717642c141fd834a0ccc44685e680271a6c0098ccb1a7a) (ReplayFast.packedGroup 6 0xc5c1888a8a95cf0c545734981862a260257dc31715292606188898095cf0c445984add862e2a4a56bcad7094a12cc4c44ad7930e12b45a94ac5862a0c445964ac3862a0c4459b4abf896a12a44e84ab38b8e2412544d0db1c460e8486b4a7589fe26ea123c6110572091a52ecd4107c602d43b68d48949b009498e4a438c6e10f425e93ec947f184c3dd84652909289e5008c9a942b04ac7d14a1389f23042505c4fd09f22c3a123ccf7055e219412388da940f13e427f8c0094030dcc1b18865108620ba4ffc099117d11de2378477088221924f4c311062e27a24fbc311062e2a1a4f3c3171585276e188831516691626283858891ab130446a497b898e247687e886115662c1c1b183e291e310ec28788f091c7462c93787ad05061b04998825e846b076c11a444d89fe113246ac4450a2e4cb2467c4fd09fe222e27c8bea905b13fc27c8a3e903713f427f8bf08feb13fc52047b589fe2c223cdc3111c011bf6310862316291bb627f89b88d0712f48fb466f86e24dfa04cc01300ae0264169861f863a0ef628383298dc6202a0f5c19d1c5d026604c80570542391204cc05701320ca40f584a1160507ae16981eb07790ca6194809924320c6a04cc05705a602640f5c0130c7e02b204cc01300ae171c19481eb0c3a02d416980210dfa187c25085e11102173c298819727a2026230fc0570652004c0f582d3077b1bf430e918b0f6e1c7c7228283194a02620f5c0b70b8e176446985e703ea222c0f540ad85fa02b2194c3bd00ae187c30e85c70bc2173c31f911d0cde12849f987d50e3e0ca230fc2d300ad0ca618a832889e350cc72343bd80ae171c7238057002618fc31b810905a60bf416082bf0b52075c4168105077a037c25084f1093d165e2c789cc8a373c14a7486ed1f510f2e27e8bec8777187c4fb42cb8c1e0abc158814f91221c8a04cc0991426163c50a40998b3a165c5b3405780ae02641dd85c30bc2391c1fa84270b9e20ec009861d29fe0f3c71f84a109820f2c335835109e614040a782ca8777015c1da809907ea18741dd851b1842276a28dc58f0b3a2934259895c877718fc1dd851b05950eee1dd85970b1e1a0a1ddc3bb0b3a0c5c56b46fd9ad2163c2ce8a268d370c5c1888a8885974b4434d8597059629142e089f88d3729741658c0a8317383c0c5876d05811a0e1888a128b2b0b041b9836311b5162631b84bd087a0ef49db45839bf60cec0c9849e8aa70d6c3cf43238c2250220a3c4fd2629026602b83b5028e026427980130aa6170c2f4927523da0c8c37192208aa7026431f851b1606128446786e8828f015c1da809909e6004c31f81471402146e27e84ff22c914660d1851a828f00842e28146829f187487b865f06f20c5ca0986831505026604c85c30bc2173c57d805681330264009863f05fa053a257c7b126822eaa0a7c057029e0ed626383ce829f053c04c8d650bd2179c2da85cf0c2a1874918414f850602640098519063a08b46b286151a4a42241da814f095e154c89b414f8c3a18fc30a859d0b0638046a287b51446053c9f945838b7e16521dac3b50436162228cc01301320c746b286150a3244dc692855386362b6228cca0b0b3a2cd226ac2bf0a320b0204cc099062e0c4426a45198716235226ac9e90b3a2a1a04cc021013216d456c8147a31232ec3749275054617640a343e5855e334a0a3c1470171026604c861500421d843d683e50bd2179c33485d90bb64f14206c5331c3e32f21f2c6150ec21eb43118013004210341f286fd11a622240d1833b03264f1434d440d8c2a1d843e783351a8a128434d85330a1a4bf4a8843e58026042415f41f3a71220b20a3c5c51bea068c1f287f50f91026602b8099028e015c1da85890b760c5c47180830c2a1f0c36284c70b05051e2e28cbb0dd2338c285836d27820a8c2ec8ca1081a007c044409983e62b6402b83b50b12238c18b84d50026185428c8c07028e026228cc3170f36185400985530226206c1ec84a1096614644bd455386a2154c9ef8b1491c7004c4ff8b0883e71ba41da85890b9e0c5c2c485bb0b8a004c30a87bd0f1607cc6fa458390fa2afc41c887d14e620bc6e086d50c0618342c147fd958a2b0c2dd8c228da313f427f8b048d3f13f447145af89fe2e1a2d0c4ff14890f1e26383c68b2b24744fa4589802629d42ce89e6878f0db41e341f387a607ca26ac013225e2c421dac0131646167450341f388c616bc0a3c21b15cd015e1da859703e6165402b87fd0b122bdc5e485c30026051c9bc947b120a36b41f3869f0da10ed60f983b50b2a015c2c48af717922cf43fe858909aa13fc31182cb0c2a162426a87fd09fe1d843d68aab0106170c4d6911709662f449bc8cbf120a0244629459580ae16241fa41f380ae07cc2c4c0130c7e1c1405682d305f9121627f8a4283e730140f985950b42015c2838bc90b861624048848493ef18843118b16890b19ac4fb8a430106314a0f9c057180a121460281f281bb020c06e4a5d8b8216e456e41f38b2a168402b861526f227dc52181f307760d542e08113268a47841e98a5d086e347c52a4c0580ae0fd21ddc31713ed0ed602b8a390b2e2f8a0f9c3bb076a07ca165c61523160b2c3d64be99b3e09625e4c0570e092cf600989fd0b2e2bfa507c0d104b5032e27f8bbc80af015c50780ca960f)) (q (ReplayFast.packedGroup 6 0x179c10e80090b9e27bc4f989f50b5a27e22c5c0b70a0e0b1c0a987ef05f60bd42c582d30f2e14ac2998e1f28960cd492a872d01ae0d145e092210b6a07e420b821d0cad0b1e0a982fb05ea02dc16382bd0a0e11d43048b449a6352746d542c7816e054c3f782c70efb0bec17a877c81af179c2ec85db0172069406b4d1993d222fa639c507016d15061a28382858f15041634bc9865e1b8a255c61513d222fc255927b08992f061a2801d006632d4742846d244129164b08e6f141115062e185410acd0b1e2e185670c1e14fc1634657945a27b451d84ff062e22fa03fc07f0402146a255d27314890fc60e68244875313fc23e42c790ca0b120a9c153295a0b1c05b82d3002a0afc5e083a908d6195c0d7860b0c0a18441f8885f021212ac20b90cc978302dc0a982bf0c2223e426485070c1652b4327d2211ab10fc695a94f706710ec66398de682a70b4c0a98015016e141c1d880510c9e376c02885070fa6346469883f08c9f11ac5e082c10c1648821d8c153016e141c1d888f90c0618243278b45a4421df604081ae876302dc0a984c907622f240d74153816e141c16994b3020238dc0a9846b07e21f4c203d22106d6101c63843f18b8a36b46ad4153816e52cc08082ad0a0e054c9108d850bfe39e43be415385a602dc0a988f90c0618245a281ec83df2ff42878c0282a702dc26482d3296638dc02f82290a0e52fc6a18dbb02a6105c52e83e701020fc442e81ee87e331c468a8fb507e139e68de92a1067139c64e9850f13b138de64c925e9bb707541b588da978301442358d1889572f0425548db91b639c26acc3b1035d33ae83281331ef11b5e6ac86d7017a3b6a2b8cf711eee08e473c456d8ada15bc2b890c48adb417c2b6906a998f432c85f83f31dbd31ce82f83a720c52c266638a328cb7196c2cf805715b5138667591991ff102de58480b70dee52b42704b09816e1bdc2678c7d18e6170c2b494570c1e14fc162861b2909138626784e0854b0a944a449f1963e47ec19e48b391663fac6ed8205205d22ce82b88b3203522560278ba890af013c1c242a593ea27e46f189f0816f02dc16982a50fe2215c17a83350e72138242bc0b705a60a943f888950b86215a44ac0b705a60a943f88c7d0bd20ccc859485789aa0ab4270c797035d0a9626782fb0c9a14a42ff860524421352151c2a3040a0a92151cf3102563df205bc2a305f6133c66482a319320bec63e84cf016e14cc29884e111290a8e05b833f06760b0464c8e0f0c0a19342678c7d112902de15e804d05765384584873b0676041415184d50052170c75091c3016e194c08a872718fa52246c28e3710ad02de26783d5016e391a750c33b275a0c6426788810a61215e4a889ad1362215c4ba426d83ca2eea134c26904da425a74cd3fb187630a42518be693a3274428789d69d1b0c444784e898062007c082437986f20c5c4b14b0996120ab471f4153855a18e41758319055a18e40a94e8792160d1c0ea8384902b00ec01c8004834303140d0408181022052709c04f00a20b1a255c961095629623f7c2f50fdd07ce306860303e538364b08a59141238340878f9e9c1b29641c68a6a82cb373c0b28d748763384c74383bf07623832743ce19076642fa740cc350a1e310254bca971d013a1617a87ef11b13a0670c90cb074e430a5a2d4ad055a0c645a24e7d8c1e150c2a28e7190ca0b02737c10f14b139b60878b249cb730640878b129ca7291c1ec8a609bc713f407d8359261e378a722c21b158d02de05b923e8d47185c3514e3f857e0b040269148989f0dc411a8eed270619a415e8c4e9c5f0c443ef43f187e22ef2713c14d02a9384e8658e13077242f2711d25b03b22c5658a82c699ef0d6c67b493b8a6e24ea708c5331c3e46b22bcc4ff17062dc42bc8b8891171984a8b888a956313fc5584df58a124cfc6798e1f2449333628487271ab6387c66649cd896a12a44e64dc98b6e4c926d4c4ff09f22ad25a5c4ff09f22d2a6cfc4ff09f22e125a6c4ff1699366e27e8b8e9b131dec3c68efb271e4f8a6bcc4fd09f2306a6b4c4fd1825356e1ef933e89df10fc65e834709dd35268b087d711d934c692a8532989f07546274cf78ef61d3c2aa85f708b1338e03c807504b9335e2dc8b86815f0d5c057437b8b722d321b4c60f05620abc2b3836906f600d25a0c5b914fd043677f810d06fa23624dfcb41137d334e0ec8e8b24b60afc1b2837511b532fe29c950e997b10fc8998d289943065c9ec48358a0e20d2635c5bb0b7225a2623c1d906e210624dac9b50952268a611c5b70b7226e2610c6550a02202a522ca452916297a5e4c5c31791302e0f287a0980f0dac46d4c058b8618fc17e886c97e318fc17e8099063a42da5f6c1cd14fd2f26339890496cf086c2e893aa96a72e041ec8b90967b065c3e443238c0a0c8a39ac637087a12ec39a4599a3fe102c2cc47059d8e2a2a2ccc8df18d51066660841900ce183c01245198a021462190c6010641105e3828598819f033c20b4b3789863892008c0c500212cd630a8e52926b110467b40638c4e018a46ec05524110ebe31983ae8ae716f42b9411389fe044a27bc2ad11b909c61388934800f05e400344d789ee135a4e2c9c529c92cb627d8ca8964713ec60344199d16106258ac04f19bd25e618889789613474c9428122960b) (ReplayFast.packedGroup 6 0x13966e381331ed5054e4c98b39044a2d42011c153004604ac2c043db86c621921dcc46b09c109b61368d311b1d0e861ed83a0873f0e7c54443ad921e0b0a1cfc39f1c360eb4869439f87720e7c70e44e19d12215a255d4eb270e34f21cece1f034e14ca123c4ab073a091a26ccefb12262782255d0d31c360eac86a43b786fa301a1cec3b7073a3872140c4cf0501101e5b5821b15b508e6849903904723b821edc30f06262ce21d2c9a1061a264a1d0ca8d061a2a7a19fcc291c8a2d6219bc8191772170455442a5aa2a096214dc29b054a3092190c4fd09f2307a177cfd31e2e214a152c35506b2302214dc35706b22fca0a4c14910cd0a5e18a8adc850331f485942658c2e4c0a123ce21074243620f6cb59158e2fcc60f8e5b0106053473a41ad8cfe39c44ec897f139236944c9410d89fa3f8207fcc77066d037670c8fff025e3e3205bc4371659015e1698057048e015c05b80dd295a03fc19f810d0c760ab489381d9035a13dc71f84490d4d06b65268292821b015c07f8339016e037431d82ad045252cca56810d05de06dc0d694410a7a1f6c5d441ad81ba52b405b863b00ae0ab408694bf05dd043605b94ad0c760ab41148e3f087a0a4c7d581bd0aba077207fc0b701ba18ec15694ad00ae043419981a301fe07b4149912703b22932086c0dd00ae02dc19d8319050203fe31d82ad045252cca5684f7175238fc01482ef254214f419081ad0a3a0a5a06ec0ff0e720b4c02b80ff067e0c6c13281a301ba02dc3e98293021a1352132c05701fe0cfc0d180dd016e0afc086c6110c0a1a9a07fc057016e0a7c00a80ff0346222406e851d021a099491085290939099618d80fd0fa63562086c0b7053e005407f81a311121474132805701ba03f415f8b1527de14a432740ff821a015c19d831b053624fc02b82c1016e0a7c00a8281291221ac05a80ff0c021c8a14dc057053e02dc00a886b067618142c1893e821b0a7c18d810d0fa602dc02b80fd1ab1043605b8057053e0cec14d82bf021a18443028582850312eca6c4247a476182c15f82c11c6e314ca6586e323e6057462e41ad855a13520bacc4116d61e6c592417390e251ec3348efe81ff0a6c14f88891bf6160c45d849e81bb31bc3e240c19eb22854726405781820cbc371831b048e03fc0b9826900ae035e91181d90c1e407a02bc24702e609a407f84a101820cbc19a82830fde0bec17a80b710ea05d40e582b703b607542af81ad0cd6119c8b3850101ae055c1d2805701b9035e06b82811ea20a940b18ee482eb05cc123817501fd09a6235948882eb515c910860f0a7e119ca4282c482e703fca0b80c1065e03fc0b980b70fde0adc0ed82f5057a0cd465792210e46183430088e902ea315c74f4175947a127a0b9d37f01ff091c060877d06fe119c33580ff04a21f4a07fc0c1053e091c3be837f08d632d4060937305ea0bec0d782c5016e0cd44f88f0f0212105c43a846b058a1814233832f066a0bd468a80ff18ae4a04272811f21fe4a2c0b98d131aba3d441528135018a2054667807f0a3609a446e40ff887a114423c8d572926175c0ba83db080e357440a80ff1ea1101e7808fb71d050f6e1368280848f030419a87ef07b602da109c1cd155d035e06b82130c8e03765df8bcb1362037455742138f5a1ecc37586df0426101c1238471862e020c81544079556079453843db8a62147c28e888880ff01fc6ae43c19ca629b2192cf7304023fca060ccbb01810a9680683a7201509b61368d808503363c6ba81631b9d09b609a812f1e01030639c80c1057a02dc6e0837f0ef9091e1368af4835b14f40d2ce390d1e00d207fc0db01fd054e44e889f1e8d035e4f686570b8228b2060c0c101ae48ec30d40d78182035c162860f28ad035e06080b701ae12eca44937e81af030417a80b701ae31bc0a940d7816e030419e927d02a5030665d824707ca1fbc17d82f5016e030425081af09c208bc0d281a30aea179c06b8ab9082e087400482a4834b1384117837f064e27c40d2821d19c215dc20b81ac834b1384117837f064e27c410e857713d206b420b805711a6282450c896114a20f8c3ef8d1f14c1030612387ef05f60bd405b832701820b14308860b0c0a0ac40d78281034a068c63185e927de171c28e8e730aea02e42f3847104fe0872140c33d23b24fbc28f83250502179a060c24707ca0bec17a832705a612ac19e83db035e08bc23884d9080e00241e080c0880f25ac20344d99d5e196a238c37f0aee136423881ad9c62410c85481ad2135136671690a7208206b484c44ab86623322238c3c100ae03044fd4407958e12c44b94247816e12ec123831b0e4e0eee19886e2848f02dc14982f50dba0bec39a8cb5082e07e4169821d10ea2b641178246858f00c41c24247801227ec6d48d1882cb170c2b341539f62515a086d4ad064902de0a980b7058e043415e82b702ca119c22e8247080e488450b86e30a9a03c2123c0b702a60b1c086805105a61f4c52b834519761ba419a86ae82cb0b1c086805102a60af405b8c7308e21824220834524420e0a086c2c702a61fbc17d82f5016e3304283858b094211ac22e82c5021a0abc12384e1035e08bc08481f9082e05941a3928b270e146426c416590ea141c09183511a66175c2d6833502ca01fc56c8e0d0776190464f84aa8b5b))) (q (q (ReplayFast.packedGroup 6 0x1c4434293d302ea17b44bf9257246a050c286828085a32d645ae887313250a0628084ea82a70244157861102a6289c02b4153816e039404882b1063a379433f812305fa3e0c6919033148a147c0a981cd02ea29e42c1897283ff2fcc0418ac6816f07fc04880b7063a0bf4165828083ff024430783b702c907b64fa85c11481039604880e503da042456c81ff05a2200434f86d124c21b3c0e685ac85a31874168897908aa2932168cd451632163c4e241ff93ee0f2c3d192d083db02445f880570c220abc51340e58122301405bc2cb00ad024605b82d106f237f433f801b01220b1407980df27aa015c15f80e51bca1a840ff83b481cb015c06f80e100360244018802f045e170c9c0945703f214d4733937f06a203949e98dfd22420c241f381ed0f3e08742f08335065e391c32d84290782493c2b882a91636143c59043c187820b7e16f820f040637ca1e0c3c11c9e04bc7d241ed83da27221b3c4f306cd0de616880b700620b149ea83d101e60de407288ce86f318741bc445593d21a6c35492610d9e0d6c5f643d18132015c079861d28ae181c910937f09e60d4473386410f5a1d3c22d897926fa1152168ccc1016f02dc16282d10aa637f433f948101e6048c082804f270237941da857300ae07fe1e88b350cc607fc34285ec87a312841e841ff83fe19d444f8c348bdb272460c8909162515ce59a831d05fa147c8568f83299a0d6c3ed455385a20b1405b861d01e604149ea8057046a0de440d869f07964d0c203c4fd15610de604c86430f5a2b6458c897913ee33dc50a42d185a24f544bd805685a30b14091948105a20de433f8de502ea0ed6574899316d62d745468b511432043c0e680831ced05d62f993d302ea185c3de918d076a2c6c4788b20876b0aa470087df059d05d60ba8b2518823a042f6814d1b450de616282d127aa0afca40809915b2187432187ab0eb20ed45268a15295e0de21dac6430f5a1c2458c89111b522d2ca7782171e6e0cbc004437986f20c5c4b184ad15050de63308379062e2a146518a8285a302dc9ea8057189e0afa05bc63d076a195416280f32902193c3e283e502463a240fc822f0a8e184c21a85731bfa154c203862d0e6a02dc44e82d10b262db2316c4070c5a2b6459a89c512da25dc29b857110421df205bcad912761cd405b8a3c8aa729645288a1912c2129c2a94573912215cc40086d110360f2c9de86cf0b5915ce04c8ad9117e25e44fb8b050ae62852448c09915b21a7c68c47c58c7a0ed4162864f27aa224402b464f8caa1f121dac2c50c7a2a241da83e51d1207e432783e717ad0ed69ea83b500ad2a269ea8057151222461f2889126fd2a269ea866f00ad28a6145908293d727ac2dd8a2893c31eec35741f7838623a405481f691bb01e446e496b80ea32b246ec02100ea25aa3fbcc6b12bd0f061e087f711b925ae004821d294d22664ec83d913792136523808313f508fe189823f10334ecca2346af837a343a2a9ca09148e299c52c8a5114da0aa41ad884c85a30b445928593164d0b4631682a905a2312444c8c391032309a168c59303ca14ec16840b78aa62c2c5898b25165202dc58d4553966a18b41548553189a312444c8c3912d6309a2a9c2a9166a18b40f285530a760b444f0877d0ef246348b542d1966a309461a86af086e0b422a9cc0f189630ec2a98c28913b227462543c1943227ec1e08a6d0436427a540d311245929be31182a9257529361888a6e948707945b0489f913e306251ecb5916a232a45b545f389fe13e460144558c2a1e9457887510be61884311845516190f6e6d790fd07b620e250ac317062229fa4fcc1cd04c925fe58d887312fd27c617e8e2291b707e42e990588dcb0d6c372462f804a0afc0e888da8c5b18b458d862b164d18b6316862f187127865638abd14f22b7c5678ae106b618b42c9896b886e32fa49dcc29189a24ec607414f83aa053a2b8cb6d15d2264c2b88b5c880f312461a8b2513be101c0f2810f1eed23767f68f75025e377a44fc35b17f91df60e6889f0ef9234e27c84fd1491227e87c88988ae3043c0f28570861319fc18489fa829f23a40a7430994c213e45308a6d14b2282450c8309148d2276626859314d9222e9be85c10b7606cc60047358e6a277a32dc9bd1326276432d8972909f0794087884e9113040c734486b9982290a429c31506222ce2426c62f103310dc29c879e88bf1f5c22f47df985e043c4ec47db9cb62722327ce890b52193a207c4f9081d1f1e141930a8edb13fc60643679a7a0f8c9c380b50eda13aa14dc29b06cd06060c091ee8b2b185c3e34473897a10f42ca8472880f101c62547c594ba4a546a0473592fe264c15487348efb1564632853718991cd64bf89bd13c6274c4e4862d0aa714dc21b85528d5f39b461a465b8106196a353cd7f1e32370c0958f668d1f18545788641103613f444587ac836300f40d8465b829a3a3a32bc5352279039607285010955193e2a392388c8f18fc4e68d86852f0a5c18a84a515f5175e2f882648af714dc2bd45ad89fa2a022c5c4fd09f22b020a9cb6b16a216f40a945839d2e2b3a2c0c5bd0cc515be29b86170c521d8433192310dfe1c5c3889499109a15bc132454d87222ffa28fcc0913be08945d6451b8b7a16fc548451997ce2efc1ec8bda89cb139409d81311b39) (ReplayFast.packedGroup 6 0x36443bc414781220b4c0e5861d0cee190c29c87ad075229da048c0910012051c0f38b870aca004c46487b70e3e135c4dc819d28762d3226bc0910012051c0f38b870aca004c46487b70e3e1eb436082ad062a22fc2da8ad9058a03cc26b89b883cf079c0488009028e276a0f3c4ff01222fc400988bf01222fc4156809903ce051c004865f0b6a19742dc8ad911920b143d687b713ba03cc360871f09af067419687c702e1079e0a38091001216bc04c8bab0b72276c45f41478122051c5628147062a051c2b282ad058a135c08184ef0cbe004c0488d6513022b9ca4387ad0f1a2b0c29c85c701ca0a94019821714ba16c41ec81e681cb039414c44ef8aca051c009809109ae0a4c1a893ff1585135e0a38565002602444c084c5125d0ed628783b488b30a4c32b8faa82cf0d6c22c41478a36051c2b282ad0ae6004c048861d119222fc3d9878502ce009466084f909ae30842d689b689af22b46cf8b8b0caa10fc26b82311a92131c2bc4167802623243d686eb0ef622fc2b48db902ce0674277887f12a515a66cf8a91143a073487c85570ad22e2228dc5b70aca15cc0098091171616b44dd41478ae6159428d80130122232445f87b7028e1a7c27c84fd0e3e2fac2c18b488a3715cc2b280910026146c5c08db9033a26ca28dc61d0b7e19742da82ad0026146c2f682c501e623243d591190f5a1d3c30e8c210c5a12846dc8ca1234d18b687688e3033a26da2f6c0131b7206744b4451b8a36175e6108b850f96265a2d6c19d1b71090e0e682428b43020c43f45738aca13fc2b945839012308420345738b7a15c600988be8ad314d431c8cb68acb02445f8455381060f64774451f86ae2f1a277c4ff12d1135e25d88c289a73ce436944858a0613ba22dc50319790c8e1568322839315140e4441983b2106202ec44100b9115672f91ae80ef184403b4445926a398221dc3111b9510c61868d9683c7129c0f143f78c3238221e8d26329ad0f0e0668dd2876b10ec26b437d9ff2173c75543798b8e178a048c2d301210dbe2eb8b18812352b4048436786b6156a047ccaf287a023a048c0150c7e0242177d3cb1f7d0b9632a8daf087e23b2168c0c31ca10ace48d84a911d5039602380e484632c1c41c90fd068e29720e4c2b3039108be4da84b51ad507de214852a83db030c21841b3a15e42c41d38e0a82cb13fc1fb409b8c76184c24d82db0dc5002631f809b055a0024745860f00ce0edc165805713e1054e2dc82248137002416281650b32054c1f28cad0b964e04468856907fa026a0b2c009058a172c5e681d301ca32b20a9c05719b224c434883c481370c6ca12809b0bc9039615283c5014608c205bca0314be27cc01f8a1080134e049bf8153016e52b4072863f01320dd41b7887502ca12842e1945728ce08bc004837929060412004c96d05ca00220b2c153013202dca5680e506de515c306836506a2359430a861d06f203cc32087ad0e9e05941b38e5c82a74dfc05b94ad01ca0fd431f815282cb1a3c445937d03662ad42dc8ad282a75224a0c40e5a70202dc15680e5058a040c08094ad02ca0a4c0fb40e5816e0dc42cc94ad055a18fc07286390a7a07b416840e5816e52b46b2836b06e2166404c88c90f6e1c7c1e180e50942054c45f83b514ba20e20a9caf702a612d4635899f101225c2072c3c3013223243db871f016e52b46b2836b0b3218fc07288bf076a2974a0c40e58786026405b94ad06e20df41a88599055a0bbc0a980e507a2330447443d183da3eaa072c8c90f5644643d9873101ca469c419850d29a50f0e04c88c90f6e1c7c3d59119016e52b46b28599078622fc4f58153287606743fb43c3890a16841e0c5d125190ed66cf94471b5103961da85c1152a2a6c4b280e5151d0ed65c48b8316e203944cb4379a95a18fca0c41f7855a180447481f7014e042c82842d1947e50620f6c6e3198a48ea072c38d078502de05b863f01222fc43488056816f00545f84091812202dc04c8bf10c3a039402b88c90f5646340f682d1149a0de41da8cb1055218dc3438a6f059a173c286810703be127c306858c86f323243d6837912f20c5c53f88e10966258a1bcc65f11921eb43bd8057087a21ac34d87ed06130d4464d42d183da23243d6877b0c3a2b6458c82d10612244436e86d08613187458c84f311921eb4384877b24ae1a1c0a184d30a1a21ec27e8da92686211c1a8913f18390b465a582d1088a145c26086dd21f24cb440041ed91921eac30e89f703da2b6458c40e593d20c2404c80e48613015c32e84f30d3e1fd489f835110d61aa424242d189fe29fa0f6c44d169a0f2c74887b481cb18744648b190f5a07b49a685bd13dd02de0488c05016e0c2407280990c3a190c3d682d106f20ed445f86d10d9e20021daca4d0d9e1a6a1bcc30900ae185432f85b50cba519c165937f03f221b4162835101e6397410e84a1066a159472342d18c3a026432187b30f0a1eb40488c05016e0c24072861502a60b443b08a4d160a302c34d430980ae18dc29e92ff021208d43328ba905890b4602b8b5502eb130471241538e0a3b1c5a040e58d3e27a404c80570c3a185432188bf0f5a0b2c9bf937d058a0d440798e5d09661fda05bc83500ad024607280b702a6024433f8b351bca37f43e1875505a2184433f8b351bca37f43e187550cc6)) (q (ReplayFast.packedGroup 6 0xa4054810503ea31e423484ed11b9030615e82b900ae0bf40118631011e048c0608cc10206117a060c0c107720202091c2bd04d24e0a077c19d15d62dd45b88b770eb62df2060c057063a0c6c1dc83e5094203042f485e70b8e176ca3581fb290207d411c821d0aed03061f28b1f0182177c2c340c18506154402b8e330a961dcc8ea826a811f015c17e8c790047015c0118067863a1b8a011c08f057a0adc033805705fa0304324802300a20e7a011c4c900ae0c9418d85d300ae38cc18e812502460e2c40585c72a2217a464c8e9f01de0e5c8c1812918ae008a094c1f912a1048e02b8125063a0c6c2a587731c66174c091812d26460cdc1778291025247b40a88e9e825b171c61085e902ae326474f41259ade169c294880b266650aa060c08f00ce03040f5834501db2acc3e940c1811e0af471e808f057a015c17e80670636091c18e80c1071630840768c57024a02840c193191d3d03b6719856f0c9607e4a3e81810d1d030602b808f057a091c719831b00ce030499181230ade0c740fc868f025a346c75240c18246023c18d82bd0ba6015c03380ed184238cc2b78157063a07e409680c119323a920fcc9ab135a164c151408f80ae0bf40fc84c90f2e023a1cfc7bb06360e0a192c31d073d07e60478067063616b2076c067224e16b2047c08f01da07e416280570c0a019c17e880b224e30843258e330ee613cc2e384a10bd20a0c2a8826ba26e085e575899516562dcc7178b76840f04b47a041f981da023c61081f9145e25444fe8b09146107e60768e89011e30848a7805705fa0f9415c806703f2192468741f9811e171c89380ed07ca07e410e82a1078a097410b80671016087414184e123a6015c18e8e330d36081ca008deb04d50a8e4d589a5135a16c44d1426b95f209ac59f42078d4e149440b84e5064a3882076cab3011f023c03380ed03d70c6c1bf40ed80ae03b43ff82fc825b360c09c812d1b3903b6047806700ae0ee4270846d068a32d419b81f901da28d44a88a1b145a185c11240ed80ae08749998532811f015c033820705fa1ffc3b9808f146a28bc4a88a1b13da16fc27e81ea811f081c162831b18ea023c02b821d23da4ccc076807e840f015c17e82070c92019c0fd805722de017c3b9854b066e023c15185a903f2017c19b854b00ae209c10e831d05de4dcc11c9333105606742718b788adf28bc4a889fd146215dc08784a71f35081e10380570d420bf2177c9ab12ea26b44ca89670ade260a103c06700ae0bf430187730636152c19b82a300ce0c6c19b805705fa474c0fd86030a960f940fc8773104e087410391ed28aa14cc28082ef0a42487434d86a71bd613944d346038c96180c47c42a392a20a460f58a1a840f065c2d3917b11664cdca0040c185220304151812d027236641038d9485470a8c6f882071c0d0306060812d027236aa163c01b058d1b4627e89548d4f0b7c86f469b80ae0c7486e90d520764a8c710406780ce1a9c13480d70d351a9e02b82fd0b8635440ec869a8d430b14302864a84d3186c134469f814203b2033cdd500ce1a6e02b935328b61ce2123c31d048d019e91181d90c1e019a347cd8b2802228c0ce88a882531a9c1368291107e084410381291b29008e0118af5145a2ecc5dd884f1769188e3018622883f417c20f90668acb004c6584079a8c601e442288cd10ce28a40a4c149128d14ee5358a6d0a76159233bd40d0ced07fe5cc8bf3158e07fc14582451922331464446779476291c5288a5913f610dc531465f8516091232dc1d919fd195e72a8b6a81670ab431a81ab234604040598cfe8997132c8cf464f91ae00d43ae8a1705690cce1998a0f17d118f68f694550a41159652c8a4714c20ed453642b5856a15922d7d17721d9017e02f8cf9197515e64b08a5903c6294228dc10111110be631c857885db0b4ca5f42e985d249fc19d42eb8b5e21f2161c63523660be431a851a83570ab416191a30356074467f42c3855a0bac161838b016751248de929905da02cc09042eb8b5206ae0d594410ede51220d5c2ed05d606ac029462da7ce19c2311c60d0c221c322f6d26902cd16c630b84fb0dc9128e2c884a28b5f1cb453945ad86fe0202251c43709464d2a28fc54917de0d6c28f458b838e0a922c1c4f912b115e699c80df289115ce638831a8ad319543ba4565889236c228dc2ad0052029c0858a6889df513493882ea89c702bc5b8421986a20862203c0b3016a177212bc07904ad0db62df89f8816f2fc404c80b6828f0db40a344058a120db453984c71936390429984e324aa10121bec5cf1b110a7e2e6829f06f9051e8948c9a816f0b4c0a3881100ae171446487ad0e121dec30e8617224a101c18884ef1b4252c478a80b70a360f1c2c5451ba686211c60e8351079113be2db85bf1c4e2b4a203c1470a12171446487ad080e2c146c484d78b9e1ba2203c8c90f5a1c2430e840709f24d3445f85b71515101e5428b63268602da118c3111509051e2a4809917e20b4c04884d700ae051c0e584ef06de101c26383c906a208c450393dd122113be04881cb0c3a44c418b85391575101e368881b0d3e4ef420344d785a62b620a3cbf10132051a1e4c4c70791051e0a3862300ae16f404881cb0cee190c29c87ad0ef6156c1a884d706de0b4c58244d79036441450341e7924a) (q (ReplayFast.packedGroup 6 0xfbc1688c93046608dc20d8e02883b3cac1f2c3e520c1106e6a9904c87cb05747e180e121e10ef613d904c873f1ca409a848d178a3caa1cbc0531e550e162468f7886ff058c795436f9fe2379c394813518d23caa1a7ce5927090ce69a490f88667004c343431985ee19ca178c8710011091646b82f0842f181c10b41858dc62f5c903867282632db40c283190e2e1bac1228c0d14d604c45d7830d0516170404182410436313218cca6b02622ebc4048184848b09140c2c18515bd091612281cb14d604c45d7830d1012073438b8c490b32309c78a85bb189909165358131175e061456f880905161c5c3758d271899085e0ec9456830b134409891b7030907c60ec8446830b0ef461384fd030a312430b8131175e0c542e385e9050644dc2db8c4c830b1ce414185c723aa310c1198131175e07c45b68c0d194a1c5488c87170eca1c24186814d07f6320c2f785fb0bea06d4a8b92e3083a1c4a098c2d300ae091461c8217189220d46138185164e18a456f8b6d0552278c07d8175188638bc0a68319286e04c49594319829a240c7909436842f2b7c19c8216848b2b7c0c28b2716da0aa44f191870dfe1c2401f8c4c83730aa401f870b0e02461a0c2c1b9048a0bd42e381850e7603fc1994245a95a072ca5980f305ea06e43b68c0d16da0c4456f94810106323404185c10cc609143638283234a05c20dcc2f5037203fc6268b6d030a2b7c10d8d0b063506e618c80ff189a2db42e282d315be086c0dc85e5065e342c8c28505188647bc3ec41b9a57a50fc213850906bd03fe93882ad29660bd4a5681b924ce13bca26863b01fd085e119821707ea303210bca6b039a015c4f1887d184e13fc07d834f1886140410b8c4c869f309c21c85ed18990ce602b8adf032e278c1fa8c0d0672278c0cb8a6b039a16fc18b805707d6020c1a78c271c6a1f0407d8c391106389421c8c42869f13fc1f583c9189a0d4429c8559194e1e041ec86c5188605b40a184848673131c2608c270f8230e210bc53310fa12847258c2683570bdc31a805725ce0f5426581aa83db159c33286128383173c2958797079e070463c91a100ae38cc28081ed16ee286c5bd8b2b15d605348b592b924ad07b62988197062a0cac38a9119253a4a3457f41c18f2e07041e7852b0a022f6c7318bcb00ae2dfc2988197136203ec21d8b4683af068ca27833883831e5c29586690bd20704298933f0a56024410b86671cc63efc1e7805719d208cc0f381d103ae0dfc64080570c7e004c15681ed0d3a31f48d6914b014e1d720f6cedf219638648678cc7007210540f641c18a6207047df8797079e09d402b8ce903ce015c6408c97002643721a2cc1f18060d545ed4337807201046c742ef882a106c88142cd88ba0e120d2c07119c90566339923b02b21b8a084c02d0212069213fc05715d5082e31482cd2822464a0f3c1d9001105ee19b85cf02f615945f2417b866e173c0f3817b0aca28ea0f3c56517c105ee19b85cf039e189c20b853702f6079c87291310a1e1fac2db82ee83cf079c5f3417b80ae0cdc95e84070b9e073c3138417055a072c1628053069e2dfc5f3820b068a05ec13f84291fc5082e10582010f421e1c38f8ca5168d0d3e32190e50f6650a43c282010af50d1620382ad043a177c7238429058a014c0bd4337839e189c19b8345066e15921a2cb471362015c6f68b7e866f073c31384170422190c3d6877b066e2f7451b8be326863bec55585c718e21ba4482851e866f073c31384170422190c3d6877b0ba228e45ef90f9155a1a1c28782ef98422f620e7c1cf17a20cdc51881cf17a2015c1a7831d05de2f3c2c98345196202cc5ea41e78ba216dc0f3434f9462073c5e882ef179e164c1a290b685df0d1402b8a31039e2f44177865b11b62be40f2831d20b50bbe02b8b751462073c5e88aa506260a2c1778af919da2cfa177c05716ea28c40e78bd1288e1c649d68c9f05dd0d160e7881f01820bdc5ea80130c861eac88c8bd1251a073c5e883378ba22f4a192c2f701810bbe3598bd4839f073c2e782b717aa0ae604c8cb0856f18c4151d3ad05450a4604c8fbc839f073c15b805717e22f520e7cbd300ae2dd451893ad17aa0264464861d0f5a1edc3bd871f05722f3c9a19301154a072c2e389a70522073a15cc63900ae2dd4518853d286600242c28aa50396077c9b342b78c620a8e060864c85232cfc93893131949073e0e7832c84d72054032426992c225244a986150489091e2e185e1084e460c39191d5256108fe02b82fc84730314034421781a24c62108cbe50ba22f9a102c0df0f762a720fdd0a320e2081471041f986264d520fac01306dd07ce10d8d2723c64eaa0f5c619267906060e68a08826f25cc10d8992825b10441f686f2824b0e6c358412380e2121a077cd8b114603bc64381371b2503be4518d771af5030602b80670045023e0918e05041e40b2011c0c100ae0bf4011812501de14f43ff808e81df18c40f98396811f049415b805705fa008c31892650046015c17e8631011e049415b81f30c26150c18d861300ae0204077850123aa0d3c610838b1a6e054405a8f1a81df128471987731cfe154410b87bf01de260c0968974824b008c0848124825b1e6c4d44129851608fa092c0c10589048e10682111bb1030615e802300ae0bf4060802b0032) (ReplayFast.packedGroup 6 0x65c09d906505a204d47958729000633ec02382ad23a6022c15d8ba923fe11ac25e876710c606ba001c0a1000e003401e800b1d6e379c06990550006419c0068ff120c60ec4051904d008a092c7018dbf0471028e02a8071022d011600380a3008900f6156836e80170294795800d1fe200f4050815d00150296006804d82c63fc2006c007014a028405188af01aa3adc82a80e3001901160e2822a801b003434c80a1014602944578eb71bce00e401e90630176345c6a7808520ba41841f592b0801b011479580a1014602944578eb71bce000c83380070762489c923845702563de40748c6d08f2417ca52800c808b00f40019067000e0f747e1817d0576028405180a5115e3adc0368de70072035482a90630006419c20a83b10176380c80a8ce70dae08ec34582670d2e41ac6a780850362418201ec003000e1844831803d1f8613ac3348505008a3adc0ae81611fe23cac06a9055018e01340278e03202a097c82e823b07e627ba063c007007a3f0c0228eb702c23cac0018d290c1e181467d8ba8808b000c0038611007a13ac28286691f8603447f8815b1e56520415d82af01c900f634f8006801b003483040038006379a013c15b1f85000e003803d1fe2417c0bf80d320aa01540018f7902ee418c20980bb004e01149238df7209a09e482d4045800e0ec483180bb00ca021c01d80c68007001c00180a101d20ab40934027807a000c003860f0c0a028467d80270e5100f600180070c1e18140508cfb1bce011401e905d013a029405188bb20aa02844578eb71bce418c09683eb07de524c83040e3846608ec071412d8762115c3458697000e028c44380430466038e11b9015209a06ec115403d813a029405188bb20aa02844578eb71bce001c30286110762418c05d8cfb07e600f47e1812d110e0584119823b1e564054071804d153a32cc1a0854906c104b60508de70006001c307860519f60116013852719d500f605080a3014a22bc75b906307e6027445d90551bce0ec401e88870a4e04b4832403d800e181430880a3046608dc01e4011a3f2341c82f4003a0c60044001403d87a24132001d063000641946f380450785000e82d80070942379c001813b19d604e47f882e318de3caa001d05b000e379c0018f7905c64712001d0630006098c35a4003840a3fc40bb8479076202ec44d86cb0592000c18e83270079081623c80070762029405080a3115e3adc22b8689241608147bc8ad11c1e3f0a102c00705c603a4677412d8272347479540c785763caa022c39f20bd00f609d8cb91b65001e83180070023104c82f4007808a3adc06390651bce03447f8813b20c621e420d8479025a41740228eb701a23fc46f3800720c6027467d803b007a3cac80a905f00223de424984910409106e0228eb7018e034400387d12795098e3a58dee825b01141318eb6808b031c832906308424174096804520bd04b620e809d014a001c051812d1fe222ec82a8de70762106a210c41d013a029400380a3025a3fc445d90551bce0ec4210841b910e08cc11d823708364052210c41d013a029400380a3025a3fc445d8de7018e419483180a119f633ac09c8f2b00a6037c24984910f762a74217905e883b001c83183eb07de0fcc830949320b90f9667d866a825b379c01c80c720ca001c1d890631b661a4c3a5815d1f8604b482e83e507d60fbc21043e58762418c05d80a102c610b4795841107c904b66f380c720ca00e41d88db30d261d2c8318007014204b420e444782ba3f0a005c00b1f8510760b1841c885f415480a808724ba010a063c007018e417c0bf83c38a4e3fc20bfceb71bce418c20983b1017605fc3a383c320ba10b40ae83eb07de3f0c210d4d520c10f0e20983f3085d031e00383b101a603446f3905505a20f0c06390688787418c82f8413076202ec678439f88f212340088f78872f11e4a5242d19fe20e7c6f342639bce417c069905520c6104c1d890691bc234ba003d06720be001c75b82631fe2035400682d120c100366f3803901aa41540069063082a0ec405d8397085a324c3a28e030d2e052c119823707790e5e83180a507d60fcc9b7905c84f7491c124426384c6379a0d8c3eb07e606c2131c00d20c610541d880bb02fe1d1c21683eb07de0fcc83081b1a0ba0d1c70a417f8072065c1d890630142027467d9227248e115c6d98729026a0dbc8328f2b01be014c23c863b0916232c1a08a9d19fd0036835800d20aa379c06a8ff100b60ec4831817f0f3a1d1c2ea83b10142489c92384211a5a115c23c8f79026a0e5a0bfcff100da418c1d883c2801b01b402d9063082a0ec405d8267019e1d0c34687b902fe416c7e18f7901ce4a3a003d05f20ce001c833906100e603447f880d320aa016c83183b1001a413408bc263078500360699063001a021c1258f6c810f379c70181b12029001e003800d8d261d2c0064007a0c610541d880bb000e10ca006c3b120c61054223400781a23fc46f3805b20c610541d880bb0e8e1d0c9138087000e00043dc800d0e523f0c1c7847928b9021e0699055014a099c131906b209a021c1f180332331021e069905504c64134133906b1bce418c04383fd04f64174701811684930924673400180aa1d1c3a19247000e00040324447817610ca214c1391e550b466f3803920aa418c20a83b10146))))) (q (q (q (ReplayFast.packedGroup 6 0xaf407781ac807b170c01e402d81320234a0d401fa796220200bc0412726006400b851d0799005e31b8d850a7a4e0402085c3003e04740168dc128f6005a016c0510a7a0e0490a937b2872042200cce8b00824e4c049921f023a015c2e19463003201342f1401980ea00b400c8d85003e01f41c08ae317e1024e05580a70a4102362e79352808301fc3e485090b8602349c091d50cd6245430486070c16085c0f681e90081023603f87c90b8647541ef8c990bd1022e2e18272810f086c094407f8b8601fc2f48529010d01fe2e1807f0a4a17a4043c5e128ea345203fc5c300f501f60108867128e23fc2a9892c80f707042f040698c020a8a032c53f0acd013605480ab0bb9011603f80450441012e27f85c10f49011e2b68dfe808b04c452c838d147501062e2840906be034ca32403d9076015a01dc111105d00e604c927a804f0794000401f830a4e02008c541268d003e46d8000801b0c4c14592e28017142404840078d224dfc1ba83651a960f3a001c9e501f630a2000d06320d200347958de70076000483080070822032401c400180063fc4007905d20c6002c21280008017418c0018ff1001e417400f800d1e56002c0088479091a417c7bc84130736336c8ae8d2a8023002c0018ff1001a3cac013815b04de3f0a005c0031fe2418c007905d0003419c6f383b30001000e831905f000e003c82e8de72a1a1a4c3a5924701920154008803d1d6e007c0058f7918da01040c1801b1f8601bc001817d008d000e209800f20ba01ec001922b04c202e4213906b034a099c826812520aa0fac046400b803e00440058007001e41746f3950d0d12482c6b680468017003479580d901b6002a008c00f20ba001c00886892a1a379a008c479001e004482e403d807a01f46f380bd1bce11e4007905d003e0034795800720be218c135868923f2482c66d8097083e514c1c2403d801a3cac022801f00823de42939067001a3cac06d800f20ba001c831905f0736104c6b684830d6a1cbc66d400f807a003c75b40478a4e419a020c0e718d9007e00f804120cd007e00f80471d6e10041ff83e4803f012c00f93868097011c75b80030115011e0068f2b009a01048338187008e3f0c27391ee808f00340b08f2a808341940068f2b1bce00ec0038dd720c500f600183fd1a71003e8318de7007a003c7f8403d801a0dfa007c3b100f6000c01e8427001e416a01ed06b20b6001c0068f2b0082030c03286930e9647cc067905480730efc67a4027801a3cac0c3818d004e3fc2006d05f20c6003482e8413007a379a006d06320be011c832800700060e8c0068747248e00e4830804b1d6e115c6f3404b87fa0f12006d05f001a3a2402390650746104c6f380c9085a0fac1e794848073011c83283a3244e012ca52400da0be011c83283a30826000c01c834700ba418469c8eb701860fbc2168747001a489c1cb403980d20036228905f008e41941d18413000e00e40e784b7228a0dc43af906923f200341ca406988ca114482f804720ca0e8c209800708f212dc3af872123f21d1ca529061010e145c0344087a2c614c2034c42507c24adc1f58eb7018610b2023cde720be01a483183b10826032401e905d08d6021c1f5842d008e1d1a043c03d20ba032400380031a72521475b834708ae418434983ef1b7901a682f90630732379c20980c9008e23ca01ec007007a543436c86f280b72e742c98b9a809711e401c40018f3a05e406680070e8e1d2400092470d9a115c03492eb03423adc144901519324152023cde7000e491c22b80691d6e217464c885e807b000c1f583f3078a3ada01cc47b08fe419c5e28f78801b165c4e94007a0c6379c01c800d000e3fc400185290a1241941e284288073417c209800d000e3fc40018047034e00e46f383b1012600f400180071fe2011c0d38039012602541938cfb001a417c119866b04aa094c82a8e031916021a023c0071fe2060c7bc800d19f6379c09587a91e5500e682f8413001a001c7f881a31bce0ec40648039007b49542ba87371e560fac00d804b025610b482e8f790e8e0d0c090922708f20e3a01cccfb001a379c064832720be104c02d82550cd64054126825320aa380ca63904c801b00f40068ceb1bcd00360038ff1001a417401c803d1ef2379c0958f2b08d6013c67d85290cd6041466f855f04a20e2a01ec0071fe200f493f8f2b1d6e5174022403d9d6e001c7f88183007a31a47958c57008b05847e1403d807a001c7f88183000652cc0d3403d801a417401c80071fe233ec8348021007a0d241a59438807b013c8f98244807341a46f390551d6e001c7f8940300720efc12486930e960114293803c808b194c021c099147500e61cc90551d6e001c7f88de7280600e44a083cf0d26149c3a5803d883e24f2006c00d0766379a006c00d000e3fc48f9905a801b379c82a8eb704f60fcc34c87470296010c6868233046e40541de906a801731b47bc40079bce065c3948007031e416a003c00d032e04ec83282d1083e001c8338179026a3cac39480df018a015467d836f024218ec23c848b091e111c75b8075008e23a403a905f19f60afc0de8cfd1966093c487904d20aa4174431800b1bed00360cb81351e561ca406f818902a1001e15680068017489c66d4007800e3adc0cb872918ae111a003c60f0c0a) (ReplayFast.packedGroup 6 0x13e40a6846329960c6c026405580ae0064002805512ce01a44ca828b03e6260a00cc01900fa025e04b83d480fb01f436880d3000a256c4b080b70026036200cc07d0da2034c002895b12ba00644b0858f01b322fc2db895e8033257400c8095000a256c2c8807d12aa0d6436880d31ba2257a00cc95d00fa001462c895701b2253c002801912b501f6002895b01b6025403e859b11921edc38f87ab22321eb402b894f016e034c3f087dd129a15948d38db9194a143421181970336067c13387c9239a0ea44a9407d92c201f406d8057129e00144ad8c85056e037a03ec07d01b7036c06e896105f6253c263800512b6316463c80df92ae00644ae40dd81ba034c002895b016e004c45f85bd078e254a06dc00512b6037c4b080b70026036a06fc4c70ca5036e06e84c7000a256c05b82ad01b5037626384ff0b0621844a940db91921eb430e80d3000a256c3f18b19269a16f44a4895300ba18ba06cc2fb0c9a181416984d481ab004c05b40d38622253200cc7e30ad60c9c00c84ff0da2254c2648e6301aa1c9a00cc3150c2e00644a985bd10b21ef404a9119099a4f5c06393e1129500663f185c501a60e3400c809481a70c9c3f1862b0ad6034c06a91bb149e02544aa84a312bd03562d38d6f0b8a142429388bb28ca0e72069c509279a14cc3e4809509421324286892912a902ce17b80b281a317241b4400d8c520032067c3490599032627d8166818f0704a8940c58a8a1e22061c4f528e102f601884aa8177171466640b9861a3a4a055c1db029d02962588de28147014474340a1899a015a04bc2f7279e023204ac951012a28bc28380430992015c50d819d062a14ac2869197234227f204ac0571436010c07d8095039e2cdc519809713fa1b6c50640978086025c8d0409580ae286c0ce8094812f015c50d819d0086130c0e7809590e61d5c38f943b1419024e17b808da43e0302045c5eb00fb0bdc24a80c080f7072c048404380ae28ec50d807d008623243d6800500d2118427c84fd146628bc36e8a0d00f6073a03fc00500d101f651d807d002602dc0f3806880fb28ec30a88c90f5a079c0348c21141a28cc51c85b71b4101ee41b895080eb004c46440699686015c51a8b7900d22f840d7861d0026190c2b287b70b9e1c7c652944705060de4554406980d2487c15b406980ae2de403493ad15fa171c1868a3517ba45ac676868505061f549b4928c80d3015c5bc8a351552202438b870900d24eb457e40699e962f7a02ac9ab039a259a025c3170095009e46d802680830bdc31a82ad0ce6384c66a403d8202040c0a7866e803f14e42ca4019a91a1cb48dd40179ae22adc19e40058b86475400285c3002e00f402a94570032007c1ea863100824b5c90386e2803f005c9d68159003d010602085c307aa31e431884c925ae340416a891e803f0154a2b800500ae076400f4055802e487c0028068809b26a44d783d9134500f600b921f000a170c0348560805b22644f240178082005c2e1809918e2001402b8bf1055a079c01692152202007e2e1866b003e17a2016cc711091005e0028017008201fc2e194d10be6015c0f883a126da14c4250802d007a276460f834501f619d201ed36d074200f44d889c906aa4d1201ed36d074200f45cc8bcb158e2944145819d00c20cb462d8c66807b4db41d088c0805b26f460188c117e5007ea2d9510803351642b1400580fe010400b83990e72170c2f08275000a01ec2668cd3195e006429786670982007c0168e171dba213477e820f04123e2c81a80011bf6048407480eb1bf24a82016c07f0082005c2e1807b099a1304002873919a632bc1cc85e104ea006400f802d007a359a016c02100fe010400b83990e72170c2f08275000a21f403d84cd19a632bc00c84c1005a3a741658e711c7e04bc73d402d80fe010400b83990e72170c2f08275000a01ec2668cd3195e0064260803c803f3b7c01e90ce8033002404c9267219638648488fff1dbe433c066879d00aa10540bc87470e86491c0918457000242dc06e82e723cd001600b85c300f6133439c8041000a0b4c15081d30ed207641e28298800b005c03f852f09e6199c2e1807b098213342508739050621f42f08041195e001417e946323da516c15693810a7a361411a910103960af40a7811901160d4421a8fdf03be006404c826d24a209a200ccd6526da15e48f081fe800b170c00b807b099a01fc020887d0e72130465785e1065e0bd43f78247069e0b2c00280f3058a499c00c801f109a00f40b18dcc803f000c00f804d1ce200b407d833f1d3501367738ebf1ae60824729402d9ce203ec09a833f1ac5007e7758ea71aea04d4738401981323b9404c81632005001639c832f000a002415e801e800b01fc020801707321ce42e1807b099a13042f082f5069e091c65785cf000a0af48e99381235614ec00c94a3005a39c402686bb025e357c1018d60809b3ac476082011ae900b616f8eea803300f416f8fe502ba403a002ccaf000a0064016803d1b1a0824799403da49e020c0f7402d9eb63d5c7aa83ef03dd007e04c8f42803332bc002884d0132363c7ad8f571eaa0cdc177950a802f005c00c85c3003e00b42e180b509e100b600b802d0c7a1ce2016d353002e00b4715840700324f2c44686e3007a4e040c8807f2442148c19d8c7905ea)) (q (ReplayFast.packedGroup 6 0x4d49068097071104d6610811b024a231c4938933062a13e430b87c30b7a0c6c47d40438a0e010a096c6170b0104ae1fd88a0825322e41fd8892824f1334299872d018d049608c80a181421fc208dca170e49046608c89451a9a1e54388811a824701b403883170485046e452806f00e20c441834119800a24da014c029006218bc1c54117a75a04c208ac5bf117d036e06d91e8819b05ac3b18144814f17142f2409d800e187a027c02f00ad010e1f4802f25e60eba017c29306e212f4003802f0fd2487c04e80a7034e00a408f82fd022a204c05b8806805f00bc00381d105260d8c432847305a6010c17e402f85260dcc1b18007009e00bc46c404f813a02a412b8ce30fd21bd2017ccdd000e00bc02783c5245e001c43592bd1ff1013e0178007097a314466c82fc808718cc8d7402f897a0c8c15f4007800e006e25e83ce800f006c003812502460ab431d843d003a2784149401d882e31c200dc507055a006c003843d00ae007423a851b057a042c08b401d8036001c21e812526ae015c156916107063704235851b1b5e02ea00dc0070ce60af46e040078086001ca5684bd19ba0ab421e801b08de2f0c1b18cff005e3eac00e804f0a8a25aa017c63b0cca039415282270dc651bc16d849e803b337409282ad0c7610f47d585c7005d006e021800719ba18ec21e86690cce0072003c4bd19ba0494156863b087a4edc00d86831a1219a43338373000e338c734802e80870ab416285c700860a4c31d843d08d6126a027c43d02323522021cce3024a048c156863b087a11e408d829308d6013c0938fab0f7635241c18035038e070c12e87a9154e105c1f58797008601343fd907b027639247218e3b019a450200ec01d01c9049e33991d90dc504961569223055a085c7d585cb03b2338c46f4123897e18ec325402f8a8e1abc00ec01d0b15006e1b18682800f130408d8449111e046415a8a17043e001c08c8031003600a4017855d0c9d046608d863b296a130401880050202215a08bc021216d044629b859306d9042613b90ef04b1038614a85f70191032e1ad939b019101f661a86571881017600281110196042402e809901c222fc4e6807d078e045a070c0cb13b6032c4e6807d0212038408c81a313ee29cc7158ff88233273443e807c822f308c2dc84ad17ed044608484a1157e01f4065811106e223e422184410012046425681168233203c4384117923621c2065c10900ba02640658abf00fa045c08c84ad117e16f41e38bfa8233026445f85bd078e26ea08bc0cb157e01f407081090132045c25689d10d0d045e08b8315173d045e48d80b7094252b406f81d1062e2b32065c10901c2032c2508351079237d403e8357045d042602e8099182e00143d185b7117e305c00287a30a7216dc05b863f0522072ca5693f3061a2b5a070c0e1022e042404c88c90f5a1dec00287a300f701ec98040e1822e04242508daf107243f41a8848501c2046403e861d00722734004836b10e10466250891c822f128460b8abf123a01f2088cc33095a2772084c4a1021202640888505094218fc63e8117138e1e8a08bc61d00ba128404c80b70b6e14e446489ff22621ecc0e5811719760a7c7084117a95a0a5a088c4a1087e43f44308f3f06a201f49ff89cc8213305c55f886100f9032e30e803880fb013425681ce80bb1284065805d00fa04442528621021200e41a88df5119d042627c8c1c80fb0174065807d095a13e44eb84f90132188432187ad0ef612a42569301039602441e389a880fb032c27f84f917ea042425a807c82130f1c0e7405d81961284084811109fe13e45fa805d1855044627e8a128213032c25084ad095213e49f8810900ba0f1c034410989f213fc4db405d80ba102c79f844305e1032e250863f0222045c74c90fd0212032c2548c3306ee13fc5fd40cb80d20ddc0654109816e128431f8111022e3a6487e83511072013c21f82b30caa197404c861d00ea1eb43bd85550ab614d40e5809100ba042447684ad09b1045e08884a1022e187401c835121fa1cca08bc111022e00144df4117894243f427f822f06ee191a088c4a1022e12b4310811121fa21841a8837114ea00e437641118222046400283ca8223044408cc4a109a5045e250891d000a35a426981118cba024440d81cb0a720a42084c65d016e00e417286a9186d03be2838dc110fa29cc41784c703ee10fc36a408d85ee4c9c04640e783b20afa071c2f7235e12fc06040db862616fc37588250539036606d898101b202843f880d881b703643f2804d000a2634071898506ae036c27f8dd11321038e2b980db81b6006406c859f0b2601349e7898e81bf141c500847681b3001406c40dd855a0bd4a56863907160bb4a2440d9931a037c06e87ad0ef6264406c896329f2006206cc99301be03743d687ab22321d9406c89891842262c287936b1a42173c374898481bf02644c940dd9192264a06cc0d901b700144c640d9932602dc04c88c90f5a1dec06c8981295a072c980899081b3264c04c88c90f5a036c4c380d91e29036e4c980990c3a036458c84f90dba262a06cc5b71321034e0098642810f0ce4a23407d89f2272a026c9af009a173c268804d0b9e01f49a9806880fb015c4b38019039a26544c180558b76021a026c00500ae26544c1830d00aa171c03491d51352) (ReplayFast.packedGroup 6 0x74010ccff0022025402b874104f900760048c2128660ab416286f9002202544628ab30636215c04883e70a320a6c71490e9041e40fa004c6f900220024300863b0c72515c0bd40098082015c0088095055a0b1410e91ed198a0bcc02980d304fa1be4116800927020724034802b0052017c048400980220254156827d043a1be402b945b05fe08440098009119201a424c87ad0ef60c6c22c801d0041010637c8cff0022025402b82d9008a2dfc557828b008200a403485c3270209c2022c01318e20c6c0484041811e4292014c213004b2dfc5f38aaf00aa2d1a010c84712262aaa00ec51f21f2174455640118102007402286390022008416e92d6804314f431c82ad0ce644048d18465112900460228639055a031400886730f76028c01082bf00560eb401492648023011402080c50c72007415682dd28da181c1a580a900220092054c045003a0b74a36834b0f2e1cac303860d0c720ab402840a3a18638641d590cd0e560b02020c639055a0bdc02086510ce60b0c22e8e7d0c25011602280050145011600293ad003a0ab420b8c7123460b843dd8045268e0b12022c01d23460b7417093ad082e31c41568045000e10f4028d3b5058901163cb945d082e31c43dd8467101600441fa80911e1e21d4636804480230144008402b8f7621942bf40258f76015ca1994190afe4d6c43285cd19c50076012802b003a4e04051c3b90f2d00ae00e82ad0f2e00ac23582c480571e5c00e8a9705ee0ab40588c71058a0bdc267863b055a15fc30d9414804b114c00eca9705ee00742ff863b0c72001420b8797099e15cc076401d80ae009400e855f03b200ac8db8cc50bc500ae02b8a97004a0bdc00e802b0aba0ab4179929901521b8c3648d34805707542ae8051055a0dac01582f3253202a442183928057075415e82ad021605cc42180f1142e184a00ec025152e0bdc00e8051005632cc067879680570ab400e926500a21eec1f48382804b01441568005004a0b1c66a80a3030900960028a97057a0ab4015810903a20094074890b154e3c3c07880e10b9a015ca26925904b5042602880c503b903a654b800500560af415681d101d23c3c0c2890e81d30ab40128057088a038416c831b0c0e1f342c640e18dc60c6a015c05100561bec0ee850b0b9a4b4a069d46311b902c6002841680ef174c084407389921fc2012c0251085003e17d8695001d01c616b80e918c501be2fd848880db0014540406b829a1c1c559403d988e00f46d7840b10ce24b447f8149101900f601e83711c8100b601680d900d601b44e4809d13a6171c4f2800523aa277c4ec86170b6e3a32036c9e500de16dc036406f80de186403580d9005a26841d287bf032e171c8ea89d9087202c43fc850d0f9226f2037c06b09f613d44de8d0313b101ae035806d800a277a035c02d1342006406c8973039a01544f2402d803201ac4de800513be0b4c4b9802d039a272477e89e501b225cc18785bd026e4e9c771406b9022276406c814d29960c6a027c313022100b64ef801912e607344de861713ca14e418b8efd09fe197c4d08057098e0f2443e8351032e31946538781005a1b1454c88388087013c04e403580d6010c01a832717e204640378071006a010c193806d17e101ae0218035064e2fc4035806f00e201b603a87ad0e1204aa035c043006a0c9c5f8806b0f1e327c03a406b808600d41938bf100d617c42fc80d30f5a1c24002803500e2443444b406b808600d41938bf100d60e2403980710b66173c03680770f5a01d203bc03500de01c438483fb112d01b60218035064e3d145f8406b80e601c49064035808600d4002809900d601b4949887680db00d403a804280d700d40218075016d00d603687ad0ef61d3c3c6800500ee20440358d4d008602dca5980f3295a072c11480130caa23ec2de80e1006a249448381dd071210fc63d406b8e12010c038889700d621dc00982f501fe424203bc7ad0e12010c03b80b710ee01ac44b407780de01c417a94b301fe46ac7e7406b80de01c418540358236010c009806b00de01cc11482f5055a52b4a5981d1039624942ab83890a6a18e4309803500ee3f5201ac639281e0d3401a411980ea351c6a6406d80da046c18d406d808622ac00288bd016e16f400994af1109010e08c8129024a01b445884c9103a010c4258005026a31e445e838902464e9487c413582520494021884b0b76231a036c129024a010c425831700de01b43f980fb09fa05bc35f86c30ea20464039917d1a7e22e44398b37116904a60948043062a0464037806d0fce0674a5b87170d8205b40b484f909fa03cc42d873d10a904a60948135033a1f8209ac129062a0464037806d026a05b40b484f909fa03cc418873d105104d6362871d296d04a618a806f00da01c41458129026a090432e816d0d8a1c748f44129825206740e68005100904d6377871b23d104a6145831500da01c440c823c80873084037807300da01c409a87950f261b1c388876b028a001409484f91a7e137c26d850d00860c5490b8f9502da16e459e88f48087046408d81251162010c45a4129984204940378071025104d608c8c21026a0514002813a828b01bc039892709f234fc26f84db120e125c48c413b80de01cc0388d4d241a24841c48d3f0c6245bc4804135823201cc038876b000a))) (q (q (ReplayFast.packedGroup 6 0x171c30b892d001e17a41758283064244da026c0630012015c0308a61047e0132030c08b00ae0104002809301022e8c4ea8c1b033a018425880fb02824e74a5b40818116024c0478041001e020408689c10d46275a040c08b0126023c02b80410102002c0528ba481030104045809300c200240408a0b161e06741ac84b1124502060ce800f06561c7c8cb850d0116010404a84a109620204096933f17d5020699f8080812b003c19587190d6e0104045809300c2050409f80fb021e487c608409380ae01040028a5b144629244698019033a0d6425880fb272e52da047c05700820014007859f1746275460d819d096203ec03093350655020627e84ff17d5018e03184d70571018e031861d010236a44168005089a4d0c50340818102003c4ff408180c60014040406380c6024c169808f0b6e01d43db871f16c62e9447389d68127018c007857109e6023c03a87ad0ef6002400985c7101602541e3809306fa0c7a04ac0910a9e281a049c00f1e2a3072047c1e716be018c03a87b70e3e0b4c5d188e713a9018e0f3800f016e2c745af8a5b00fe1b3c02b8c3d0572173c03194ef011e27fc22681471af1018e154870b0e22327c38087d522a2464c25080630a1a23bc615408f8b4a30fa007c093062a0c445088b33011e2d940d5800f0d2a290c572408f8622024c5af831516660c5c05b94ad011e2d8a049c3150126079c0ec831116661bdc5b24093862e08c2047c0750f5a1dec04c81cb26022d7c0f38a84810f03ec61240818a9a0e442df8ab480ff0b245f84069807a0022032c31300ae28aa029c74b0041013e1868822809b00b4020800900c20c74705404180d201041ea804100a601a4339866b0a0e03f40e7804d00ae013c5bd8065178d01a6049804080cf073432f4065833a21cc8da94b680ab185c2df81f8809f015c02a804f0e2e2df4a5b819d0099015602787cf0781013e719800500d2185c004804f00aa15ac02987610aa216dc580809500ee07946309126809f0014026809500aa01a4032804f001229c40f28625001229c41938827033a1af41548a7c80cb015c0028069151e015404a882702210156279805500ca015c0048a71063a0ca2032c2c909e6014c02b80670cd5017e29b82a90c4a07942c9916b04161bfc38186ab0f0a12042be405580aa02540028069010e002413f4055812a01fc87c86e10ef246348b580571655014e02986650cd2202a029c09500be01a402b88270cd21994020918500aa2a3c5b88b7d16564eb40e6805304362bac632886f29dd01563348665230a025402f80690c2e015c41385b500aa2a845568081154613ec0f5835b164601943bf820d1df5020602093ad14e218a43348665230a16d426485a3060501563348665230a025402f80690c2e073402a865f1779015604a805f00d207343348665230a185c02a865f167501560e6805480cb017c034861700ae209c2da91370cc62a3c5be8e571655017e33486652441014e02b8b7d0a720fac2a4866900820d4405783af0992073c63c90fd28f20ed45bb4041801200140d7403999ae2eaa015c96f0b762772014c4f90ec1003600680391862172c48b81d903ce04c40158419188e00a41db83250c5d00ae60a8619139e00ac5ce804117f2054c61b4041807230c4006891703b2079c068813101ce1a441924039807216dc61b403980562e7430b8041275a00e4098886916b61eac64f830d1b7244643d2862d008b065c2798c9c80832c5c00685c70c2e4754616879b16b500e603a8116801b00e45658005186216fc30b802b173a0c4c9d68a55162e0a2ca2392e5001a44dc38b850d0b9e01042cf81cf0dd22fe427d8a73182901063bd8acb000a30c4a7c8c36807304c40028c31159600e44348db6807329540158b9d10122d6a015c0a1005500d626687f0805704c40028c31016e01d400987ad0ef652b40e59301186d002e0028b9300562e5401c8b990b1e00d42e3804115da01d43d6878d008a072c0058c21172e35f42db931f1b122d4a022c0391732010457680750f5a1dec0028b9300562e542c79301172d010601c8b99000a2e4c16480b6807326640028b9300562e5450f8593006a171c90f8b8f184202cc5c88aed29fe143c0f2810f20fa3bcc7bf4035800a2a4c5c9802b172a287c87c8779231a00d40048aed22d62cba01ac005006a1f945cc403597262a4c2df802b172a137450f402b800a2e4c04b8b99143e18740158a9326862e5a015c097173200145c9802b001202da015cc211722171c04b8b99000a2e4c50f859d11921eac88c861d0bc22e5c2e7803926d60d449ef8b8e80530dac0324025806a0a3a010c0350d49007601a86788023303c55e821b16a1002600481cb0022015c9d6801d03b201a4610802118e215cc5598e65004a2dfc5df829b062a088a012c01d004231c45598573184200440268025176e23945d9402580220134004801d03b201a4010857318e22acc02b8c211cca072c26285bd16e60c540fa4021803a3084008800903b201a430b93ad009a015c0098b7f17ce2f6c0ce83150b6e13e43df401d800a4eb400481cb0022015c0348499003a0a447358011012a01d414887ad0f6e14e438f80db1559007602b802501290026004801d00421be40088057000a2acc18d8069082e02445bf8131177e2f2c18a85b0803b) (ReplayFast.packedGroup 6 0x1160098b2916de162426088d51852003c04f80398a1a031a01bc01314d900c621f800e805700c40558d42805352b4a5994bf05d1004e00280128033131c1ed4013810200ac00c8013078e02446a18029006e116a014c02901320f1c56c844d117d00de0098019078e02441c59477002600641e38091071600dc6688156806f004c00c83c70122350c1c583e3016a0542015c013005227da00cc013005227dc0158019013200a445f80371af100ae00c801301321ff446487ad0e9e00a401584b30c8a003c01bc175010100660098029003227dc01b80450116012a01bc05d01323d7401480371af10066009809900ba00a437e86410f561d6400c89c313ce1ff46098b11194622fc007803790220f2a00cc0990052017437e86410f5a1d3c04c802909fa006418b88bf005616ec4398c3280332b24439896e8027004c1698bf080270b4c2e391d50026020404891d5001e187401483c70032025c5ab4019a3aa003c30e802900c2002c3e5899c802700a44ed80990026072c01b844d117e0064023403791921ecc36f831b006e085414180a70b9e32c200cc029003200e2025c019095d011e1bd8b68808b2da42dd8a868027011c002801280330c3403085b50089004e0148a2500320c540ce807f140a004c6dc4047800a00a4040809914ca23243d68c9f008e0b4c4fa40478b7600a430a831700963c5452083c7149500a604780b7002601d43d6877b012602440e59301193e011c03d843f001e00a430a8ac3089d01ee05b8047005216f400980750f5a1dec04080930122072c184855a805302dc00980930122072c03a87ad0ef64c04014807b05a62e2a03dc32717e2024c014807b169e171c030407b81aa23243d6877b012601ea023c0b70052023c02380950b7a01d464f86151842003c497948a812b023c023800b0052171c04980611691011e0148093011e025400980750f5a1dec0e580470c3a175c30e80290b8e30840078061012f1f2c06c40958122024e05b80130ae5023e1698029805202dc2a4808b810252b41c5805b0a1a0cca043c1cb295901f6274800e80b70bd453984f6805302dc6b2808100b60f1c2638091039601f403a87ad0ef6004c30a855b06a243f4014800e80fb152456c405b816e359403e805b0b7e0116009804480b702dc03e80131aca016c32e804480b701f403a87ad1aca185402d876080fb01d43d68615001613f403e8a7b0f6252c203ec0131aca045202dc5b50b6e018454540459b7222fc0228686808f16f41b3402f80fa011c007805b175a015c5b5802d09f20c440a684c1005e2c9431482a924ae1c2c38787010d8a0b3c0af8107184a1274286809e805f015c31d82ad29660bd4a56822923563f646618db5005e04cc71f8f6080fb011c5b5805b175a30d4740807d164a52cc17a802d01e6003c27c8311029a46ac7ed80cd178a3d840978db480fb2dac1548047186a003c74a802c808f01f461a8047164a47542da89df16d60c4474b81e31849011e32a805b175a52cc17a94ad010e04c473c82e90316188c14086ad008d021e02d8bad045252b417a94b3055a195449c850105f206dca5f844b0ad2449c05e407d80b62eb40ba8056804f0b24013813080b7016c007802d033a2dac03e8087087501f602d800f09f22dac03e8dc5087501de388879880b72dac03b8c351842016c5338adb0e2e0a2c47b850d011610fc6128ddd0dcd022e02d87170e122b6c1408143248a312a03bcb6b18422b6c812814300b61c5c3848175286e0024592405b94ce20246108ada801b2b9c04580950116016c04b800c80b728840478005173614dc2c9805b152a16fc049405b944207940028b9b0b2615ac164805b0b8a01dc682912680b700145cd8b830b7a023c30b808b275a288457787a70f4a1e143a88b9f00b618c41ea8c7901461284071899b10a2002a02dc00d00b6302a051c35b06ae002c8d78040812b4eb4577409393f22882047c08f09fe2e0a047c08b116e024c0478040812717142798126811f13cc045800517360e649d682b7064a288418e8aef001a2cc4692916b22861bfc0478a9481172e84045899a811f1dec0e690f9001a1dec047859d012e2e82045c0930c3a022a049c093010300240404093878e02445c18bf100ea1eb43bd8c9f0026072c30a804b152a079c5cd808fa6022e7a045c63f0016366c9f987cb22a2003c3d6808b000a2e6a045c47d18422a52017c02f087a32ca040c05717e1018e30b88a680c301d43db871f2676329202ac35106ae0f24020405380120302026c3590081003e00787e50099003e031804d00a6003c2f983c70641014e0318005188216dc622400f80c601545d38a61000a3104026800f00c20a0c0408ad5050a0a340298cbb1805014e53081cd005a24b402985930bd2179c09886690bb61764622840d0942131c7258c1e80a7020c53081cd12560e640458c1f06b603ec42383f901961e042fb86c5194e05c4208819900a610ca045c08314c20734495892d073221f41e4819706a22804622884707f237240d4878108220f5c362843302e21d1c07c80f500390206031805505a62e9a030c06300aa2e9c1698063000a31045308ad5039a185c007912d16ca086c622405580c629840028c410c2e01340308ad5039a197c601840506420152030c063000a31040268c450b6e)) (q (ReplayFast.packedGroup 6 0xd6c1fb81130822009401087710e96294c00480fd009611e48c9879b0a2901060e981d901ca035a01cc5b90005007e002802f0b6e000a00dc5390005001e25d8006802f007c001400780361254002802f002e0254020807f000e012c31480030086018403286172a2e1f3c01c867080832c0c00bc01b092a001c02b82fd0081001e003801708aa002200bc069000f18ec003843d0092040c028806f295a00bc003843d0c760124081805101c610f4003863b055a01240048103020201bc25e8051078e03640018071002e1f5c04d8cfe802f041430b80190f7a1e2c3d28777002e44fc1a887ed00c22d9c0404071821601e2037d4451965014618c8cb30df1012631d8007087a0ab400493b70d06199c0284017820a185c279866901e2005c2de8625265248c200bc05f002e141c28480c7016a008c016819d087500d6112802c802f041428480810b2603c404985b10a0e023a009c0910106024a007c07301e6012402b8035003201f401694b3014a005c26080d1021e004c00785291ae219ac2da808f062224246559508801f004c02b803500e601f400b84c101a2128400780f32966029401680190a5e017c287900102b64e8a009c057006a01cc03e80f32966029400b800f008e004c01684c101a2043c250852f00be143c0374013a96600d419891f30582004c0eb94fb0805005e0078057006a01cc016807d01e6005c044807101a202bc19881e0815f00d4296805f0f5e023a038d3ef00e1022600b800f01e652cc0c7811f056201c616083310a61005e0078057006a01cc03e80f32966029401680470112068c0578335002e081c0388c63058a03ac99681050ba607940fd81391bd1005e04480f300e6015c01a807d034602bc19a800f2966029401680d1002e043c7c9850f00be14aa057c02d05820ac41918121216606fc7c140898a62003e007852500ae00d40398089067a0a0c03e8509018e011c00282d3005e2cd41f8809e8113003c291852501e6064c0448cc8801f143403e807300ae00d407994b3014a00b400c80490cd616d40478311015e0344007814d24ae368c3888d54815f023c154810f0d0101be0378680811352cc49f407d80ae00d4011403f9a7600fa024c0490c1603cc16083bb142e31fa024c0f305a652cc4be8049193220f404491c5067901ce03980f31b8200b403e8057098e20bc5398443192a078203ec0f300ae21f4077807c8077015c43e80ef007601f619a85e680db01b403e4041a196386402090c281530e64215409d8732034a020c3a70081025e1df8040812b167c020400f8a2e003a036c503001d017e280800e80b7016c02b4045898e037a01ec455007900de27d85ec804703ec0164019804601b427f80bd01ea00dc02f8661003200b40628e970089006621f8655001231ec00c4023806e0f1c27c800f00da195402080570012008c18e81b280db00dc36e806c80bf00dc04a80f50dba001427f8095008a00bc01b80f5020a196405e807f00be03144bd8008812b00dc08284f30c4a0014017806d0b8a041404a850d26520f1c02085910cda1f3c6c48002812b10fc1e380410b2214bc6688d2907a634740018da70ba20862036c4f9001d011627f8092806f036c40880e8800701b40078045012a00dc00184f91caa0274054406d984200de04b806d016e13fc02280b306260014017812d0de2168401b406d815e000c02283c70e4e065c03680a90dba02ea057c0450166000c26384bb005a02a40ce806d800a00bc30b80e7008a02cc04b8313000601b40078095017202ba036c4f925b9000e0368003020d02be00480ae80db01b4001809680db02c402280b30dce1c5c022806d0165000e00180ab9842003a001c0030156041e00280e6815701140598003012e0c4c05884f50c321d8438b806d806e202404a400380060252013c19d0059000e11980b1029a009c036800302aa0c6a001c0b10466009c036850909ea3954054800927b601140598197000610ea013c14d008a02cc18684f50c3202ac21886e70f7a144c288871724820fec18281b5226e19eca1d40138026009a017c013005d0196009806480d3004c034406d802601b2008c013002100f6009803c805b004c01640038026000a082c013026103fe009884c81fb004c33b40f98026060203cc01300f103d600985f281e3004c42940ed80260cfa074c0130641039e0098ddc81c7004c1d040e1802619fa06dc0131bf903660098de481ab004c48640d3802612e2068c0131831033e0098b1a819b004c5ae40cb80262ce2063c01317e503160098b0a8183004c55e40bd80262ff205bc013181d02d60098b8c8167004c5d840b1802630a2057c013165102ae00989428153004c61d40a780262bca052c0131625028e0098840813f004c563409980262a7a04bc01315c102560098b6e8127004c5a8409180262a32047c01316b1022e0098a788103004c50c407f8026291a03dc013159d01d60098a5880c3004c4fd405d802628aa025c0131411011e0098a50808b0b4c002801314da015c5b78ae1064e00bc0e68045026243e43bc8783231a1bc48b58b29295a08a4a5982f501fe295c1c581051c6e00041e38c0f010611c476281951acd011600989471996004c5b78b29055200b402b8ae1061e011461d91870dfe1c243a7925710e60534614897b001d) (q (ReplayFast.packedGroup 5 0x1ba414185cf25c60172004c00b00020f1c0038009063a014c85b400f806201b2005c001000e015c1e3803d005e002ca5682f503960b4c06e80d9020a14dc01481fd01c20064132400b80020b4c02b803d078e00540228033007647241e44001802e002c169800100ae1304002832309a9000600b8005005e002c1698021000200b400c84d50c160a9c18d800f06b6000c16493d30a72008c2538802801f02f4060801f0125000600b8021000a00bc005800f05a60004067802d0032135495782a70e9a006c0094001802e0004339831a8003002c1698005295a350c1148dbb296646040018017297e000402c81a90716016c0438021005e0e1c008807b019a02f410d835b211500460018005005e002c0078437006e10dc002802f000614e459a800b00ae005c1698387270e0304008809321164234313908f06ba0d4c20880a90e8e007415580770bf900860058057000a0b4c06a80d100420294a568229005636ec1c5805b01da423c685831b018e0e1c9c3908b07da4232010c00b05a6027c001808f037200b200bc00b00ae0b4c17a802d002e027c052811d01a2023c00fc1b90005005e010800b005a0b4c0078003002e0094a25801f0cd200fc05e80c10372024a01fc005005e13ec1ad8023021e129c95780f70eae143435c813d0a5d008e03a807b019a073401f401f800a00bc005800f003e19ac2f0805f0b9e01041ad8022808300bc29c80c30ea61e442d583d90047008c05e402580160c6c5e48cba802f002c0018005005e003c17a82d3011603e44bb8c8f018a005c18d4023894e16bc65140218016047402b401798be511462a40138c3210dc313867c8017007c0098017005e2cd4005808f003203c43e1875500420d44026835b0126008c05590ed094233cc284933f1c3e10949ef8d108043007c3e18755011e008c06180aa8017004c00b8b3500420094078801f00321d8438b8041008e002a020ce8d029a1f0c3aa86c50012005c01782330872008c20780c3019205bc47e8197017e0d7404284a10d321c8404e819d0e4e02d2012c013002e00840788b35003e00643b087170f36011c05340218156004a00bc0ad002e439c00440178b8e0102009c005166a004c071801f0032009c3df4013804a026400980e30196000c10d801909ae0c02009c01f004200640718005005e2cd40218013016a02641ad81cd002d004e00f80e30032001459a87610e2e008401780130122011e473802c8027198c37887610e2e2024009887e8087031c04f806700150096002802e8043011c30c801f00ba0184189807f09f61d843e780a301fe020402794fd033e066c1438005005e) (ReplayFast.packedGroup 3 0x400383cf000300040028002800300040014005800a014a000c08d0001001e2668000800b18cc000400380060284000400380060c7470580052162025c85b4005a28a0002001d3ad0003001400c802f0c2e002c000800700120034078800f019a024c01c87bd22fa02ac9768002801f003400080ab1566285c035400d8012004406c800b01c6006401786170002001c3d3873f0026003405a862725ba020c91a850d00aa003c1e9816480270064017802700c5004606c800b005e185c04c8035018100260048001078e00bc04a80110002001c03a4011801603c4313800b1976)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32231 : (runProg 6 (evenMask 217) (s32231,get4 s32231 0) p32231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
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
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h28 h31 h63 h64 h68 h76 h84 h90 h93 h94 h99 h104 h112 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u112 Z3304 112) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32231 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4020 u76 76),(R Z7458 u31 31),(R u1 Z4 1)⟩,⟨Z973,(R Z5092 u84 84),Z973,Z973⟩,⟨Z1960,(R Z5728 u117 117),Z1960,Z1960⟩,⟨(R u121 Z2955 121),(R Z6826 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u14 Z265 14),Z4362,(R Z7633 u28 28),(R u14 Z265 14)⟩,⟨(R u71 Z1175 71),(R Z5225 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2200,Z6044,Z2200,Z2200⟩,⟨Z3333,(R Z6912 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u90 Z476 90),Z4567,(R Z7834 u104 104),(R u90 Z476 90)⟩,⟨Z1464,(R Z5450 u117 117),Z1464,Z1464⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6428,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3575,(R Z7051 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4813 u76 76) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1760,Z5598,Z1760,Z1760⟩,⟨Z2657,(R (R Z6738 u28 28) u68 68),Z2657,Z2657⟩,⟨Z3782,Z7244,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4142 u84 84),Z7500,(R u65 Z24 65)⟩,⟨Z1044,(R Z5118 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1996 7),Z5774,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3021 57),(R (R Z6852 u31 31) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4407 u93 93) u117 117),(R (R Z7695 u28 28) u116 116),(R u71 Z320 71)⟩,⟨(R u120 Z1224 120),Z5247,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2242,(R Z6136 u31 31),Z2242,Z2242⟩,⟨Z3385,(R Z6939 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R Z541 u76 76),Z4627,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5486,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2453 u127 127),Z6532,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3620,Z7076,Z3620,Z3620⟩⟩,⟨⟨(R Z783 u48 48),(R Z4836 u76 76),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1822,Z5623,Z1822,Z1822⟩,⟨Z2686,(R (R Z6757 u68 68) u99 99),Z2686,Z2686⟩,⟨Z3835,(R Z7278 u104 104),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4181 u84 84),Z7542,(R u1 Z40 1)⟩,⟨Z1100,(R Z5142 u84 84),Z1100,Z1100⟩,⟨(R u121 Z2117 121),Z5826,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3092 u64 64),(R Z6871 u68 68),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4450,(R (R (R Z7749 u28 28) u99 99) u104 104),(R u7 Z337 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5269,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u112 Z2273 112),Z6252,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3452,(R Z6969 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R Z572 u28 28),Z4704,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1659,(R Z5524 u93 93),Z1659,Z1659⟩,⟨(R u121 Z2542 121),(R (R Z6636 u99 99) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3677,(R Z7141 u31 31),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z851 65),(R Z4860 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1838,Z5663,Z1838,Z1838⟩,⟨(R u62 Z2792 62),(R Z6781 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3875,Z7320,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z161,Z4235,(R Z7591 u28 28),Z161⟩,⟨Z1129,(R Z5170 u84 84),Z1129,Z1129⟩,⟨Z2167,(R Z5980 u68 68),Z2167,Z2167⟩,⟨(R u62 Z3193 62),(R Z6891 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4492,(R (R Z7798 u99 99) u104 104),(R u65 Z418 65)⟩,⟨Z1377,(R Z5308 u117 117),Z1377,Z1377⟩,⟨Z2325,Z6340,Z2325,Z2325⟩,⟨Z3515,(R Z7001 u31 31),Z3515,Z3515⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4766 u76 76) u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1735,(R Z5561 u93 93),Z1735,Z1735⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6718 u68 68),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3727,(R Z7178 u28 28),Z3727,Z3727⟩⟩,⟨⟨Z919,(R (R Z4894 u76 76) u117 117),Z919,Z919⟩,⟨Z1919,Z5696,Z1919,Z1919⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z6805 u68 68),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩,⟨(R (R Z3979 u76 76) u84 84),(R (R Z7381 u99 99) u116 116),(R (R Z3979 u76 76) u84 84),(R (R Z3979 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4030 u76 76),(R (R Z7469 u99 99) u104 104),(R u1 Z12 1)⟩,⟨Z980,(R Z5100 u84 84),Z980,Z980⟩,⟨(R Z1974 u104 104),Z5741,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2959 121),(R (R Z6837 u68 68) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4374 u93 93),(R (R Z7643 u28 28) u31 31),(R Z294 u78 78)⟩,⟨Z1187,(R Z5230 u93 93),Z1187,Z1187⟩,⟨Z2212,Z6057,Z2212,Z2212⟩,⟨Z3351,Z6920,Z3351,Z3351⟩⟩,⟨⟨Z494,(R Z4576 u117 117),Z494,Z494⟩,⟨(R Z1472 u61 61),Z5458,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6452,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3591,(R Z7059 u31 31),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4817 u76 76) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1764,Z5603,Z1764,Z1764⟩,⟨(R (R Z2663 u99 99) u116 116),(R (R Z6743 u68 68) u104 104),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3800,(R Z7253 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4151 u84 84),(R Z7510 u116 116),(R u65 Z28 65)⟩,⟨(R Z1070 u93 93),(R (R Z5123 u84 84) u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2023 71),(R Z5784 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6857 u68 68),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z325 71),Z4422,(R Z7710 u116 116),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),Z5252,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2250,(R Z6196 u28 28),Z2250,Z2250⟩,⟨Z3413,Z6947,Z3413,Z3413⟩⟩,⟨⟨Z547,(R Z4636 u117 117),Z547,Z547⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5504 u117 117),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u112 Z2493 112),(R Z6548 u28 28),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3645,Z7096,Z3645,Z3645⟩⟩,⟨⟨Z811,(R Z4841 u76 76),Z811,Z811⟩,⟨Z1826,Z5638,Z1826,Z1826⟩,⟨Z2735,(R Z6761 u68 68),Z2735,Z2735⟩,⟨Z3854,Z7294,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4200 u93 93),(R Z7566 u116 116),(R u65 Z67 65)⟩,⟨Z1105,(R Z5149 u84 84),Z1105,Z1105⟩,⟨(R u121 Z2125 121),Z5855,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3107,(R (R (R Z6876 u68 68) u104 104) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z341 7),(R Z4456 u117 117),(R (R Z7757 u28 28) u116 116),(R u7 Z341 7)⟩,⟨Z1341,Z5279,Z1341,Z1341⟩,⟨(R u112 Z2280 112),Z6272,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3469,Z6976,Z3469,Z3469⟩⟩,⟨⟨(R u14 Z605 14),(R (R Z4751 u76 76) u84 84),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u65 Z1694 65),(R Z5532 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z6660,Z2560,Z2560⟩,⟨Z3692,(R Z7147 u104 104),Z3692,Z3692⟩⟩,⟨⟨Z859,(R Z4866 u76 76),Z859,Z859⟩,⟨(R (R (R Z1866 u68 68) u99 99) u104 104),(R Z5668 u117 117),(R (R (R Z1866 u68 68) u99 99) u104 104),(R (R (R Z1866 u68 68) u99 99) u104 104)⟩,⟨(R u126 Z2815 126),(R (R Z6786 u68 68) u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3879,Z7326,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z166,(R Z4316 u93 93),(R (R Z7595 u28 28) u116 116),Z166⟩,⟨(R u7 Z1141 7),(R (R Z5183 u84 84) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2175,(R (R Z5996 u31 31) u68 68),Z2175,Z2175⟩,⟨(R u126 Z3207 126),Z6895,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4498 u117 117),(R Z7806 u116 116),(R u65 Z427 65)⟩,⟨Z1388,(R Z5429 u93 93),Z1388,Z1388⟩,⟨Z2342,Z6360,Z2342,Z2342⟩,⟨Z3527,(R Z7025 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u14 Z673 14),(R Z4773 u76 76),(R u14 Z673 14),(R u14 Z673 14)⟩,⟨Z1744,(R (R Z5573 u93 93) u117 117),Z1744,Z1744⟩,⟨(R (R Z2612 u116 116) u122 122),(R (R Z6722 u31 31) u68 68),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3738,(R Z7192 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z940,(R (R Z5059 u84 84) u93 93),Z940,Z940⟩,⟨(R Z1923 u117 117),Z5708,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R Z6809 u31 31) u68 68),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩,⟨(R Z3984 u76 76),Z7399,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4042 u76 76),Z7489,(R u1 Z16 1)⟩,⟨Z989,(R (R Z5107 u84 84) u93 93),Z989,Z989⟩,⟨(R u7 Z1981 7),Z5753,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),(R (R Z6842 u28 28) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4388 u93 93),(R (R Z7650 u28 28) u116 116),(R Z298 u78 78)⟩,⟨Z1203,Z5236,Z1203,Z1203⟩,⟨Z2228,(R Z6065 u31 31),Z2228,Z2228⟩,⟨Z3357,(R Z6925 u99 99),Z3357,Z3357⟩⟩,⟨⟨Z514,Z4592,Z514,Z514⟩,⟨(R u62 (R u14 Z1510 14) 62),Z5467,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R u63 Z2415 63),Z6484,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3596,Z7064,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,Z5609,Z1788,Z1788⟩,⟨Z2669,(R Z6748 u68 68),Z2669,Z2669⟩,⟨Z3806,(R Z7261 u31 31),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4159 u84 84),(R Z7520 u116 116),(R u65 Z32 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5129 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R Z2054 u48 48) u56 56),Z5802,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u121 Z3046 121),(R (R Z6861 u68 68) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4431,(R (R (R Z7736 u28 28) u31 31) u104 104),(R u71 Z329 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5258,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2257,Z6212,Z2257,Z2257⟩,⟨Z3427,(R Z6957 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z553,Z4676,Z553,Z553⟩,⟨Z1638,(R Z5512 u93 93),Z1638,Z1638⟩,⟨(R (R u112 (R Z2505 u104 104) 112) u128 128),(R (R Z6576 u31 31) u99 99),(R (R u112 (R Z2505 u104 104) 112) u128 128),(R (R u112 (R Z2505 u104 104) 112) u128 128)⟩,⟨Z3656,Z7103,Z3656,Z3656⟩⟩,⟨⟨(R u1 Z825 1),(R Z4847 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1830,(R Z5648 u117 117),Z1830,Z1830⟩,⟨(R Z2744 u61 61),(R Z6766 u68 68),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3861,(R Z7300 u99 99),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4210,(R Z7576 u116 116),(R u65 Z71 65)⟩,⟨Z1115,(R Z5155 u84 84),Z1115,Z1115⟩,⟨Z2136,(R Z5918 u31 31),Z2136,Z2136⟩,⟨(R (R Z3121 u116 116) u122 122),(R (R Z6883 u68 68) u116 116),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z362 71),Z4470,(R (R Z7768 u28 28) u116 116),(R u71 Z362 71)⟩,⟨(R Z1365 u28 28),Z5286,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2295,Z6300,Z2295,Z2295⟩,⟨Z3498,Z6988,Z3498,Z3498⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z4756 u76 76) u84 84),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1712,(R Z5540 u93 93),Z1712,Z1712⟩,⟨Z2572,(R (R Z6684 u104 104) u116 116),Z2572,Z2572⟩,⟨Z3710,(R (R Z7156 u99 99) u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u90 Z895 90),(R (R Z4872 u76 76) u117 117),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z5675,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u63 Z2836 63),(R Z6793 u68 68),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3883,(R Z7334 u31 31),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4334,(R Z7601 u31 31),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),Z5210,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2185 u122 122),(R (R Z6012 u68 68) u104 104),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z6899 u116 116),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z436,Z4516,(R Z7813 u116 116),Z436⟩,⟨Z1392,(R Z5439 u117 117),Z1392,Z1392⟩,⟨Z2347,Z6392,Z2347,Z2347⟩,⟨Z3534,Z7040,Z3534,Z3534⟩⟩,⟨⟨(R u14 Z678 14),(R (R Z4780 u76 76) u117 117),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨Z1752,Z5587,Z1752,Z1752⟩,⟨Z2623,(R (R Z6726 u68 68) u104 104),Z2623,Z2623⟩,⟨Z3754,Z7202,Z3754,Z3754⟩⟩,⟨⟨Z958,(R Z5063 u84 84),Z958,Z958⟩,⟨Z1931,(R Z5713 u117 117),Z1931,Z1931⟩,⟨(R u57 Z2939 57),(R Z6814 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z3998 u76 76),(R Z7413 u28 28),(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4136 u84 84) u93 93),Z7495,(R u65 Z20 65)⟩,⟨Z1028,(R (R Z5113 u84 84) u93 93),Z1028,Z1028⟩,⟨(R u7 Z1990 7),Z5759,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R (R Z6846 u28 28) u68 68) u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4400 u93 93),Z7663,(R u7 Z316 7)⟩,⟨(R u120 Z1212 120),Z5241,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2238,Z6104,Z2238,Z2238⟩,⟨Z3375,Z6933,Z3375,Z3375⟩⟩,⟨⟨Z531,(R Z4607 u117 117),Z531,Z531⟩,⟨Z1585,(R Z5477 u117 117),Z1585,Z1585⟩,⟨(R u112 Z2429 112),(R Z6508 u99 99),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3616,Z7071,Z3616,Z3616⟩⟩,⟨⟨(R u14 Z759 14),(R Z4828 u76 76),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨Z1818,Z5615,Z1818,Z1818⟩,⟨Z2676,(R Z6753 u68 68),Z2676,Z2676⟩,⟨Z3824,(R Z7267 u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4171 u84 84),(R Z7531 u31 31),(R u1 Z36 1)⟩,⟨Z1082,(R (R Z5134 u84 84) u117 117),Z1082,Z1082⟩,⟨(R u57 Z2089 57),Z5809,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),(R (R Z6866 u68 68) u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4439,(R (R Z7740 u28 28) u31 31),(R u71 Z333 71)⟩,⟨(R u90 Z1317 90),Z5263,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2267 u48 48),Z6240,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3439,(R Z6962 u31 31),Z3439,Z3439⟩⟩,⟨⟨Z561,Z4688,Z561,Z561⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5519 u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u57 Z2512 57),(R (R Z6596 u31 31) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3671,(R Z7108 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z843 65),(R Z4853 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1834,Z5657,Z1834,Z1834⟩,⟨(R u62 Z2780 62),(R Z6771 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3866,Z7308,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4220,(R Z7586 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5163 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2161,(R Z5968 u68 68),Z2161,Z2161⟩,⟨(R u62 Z3189 62),Z6887,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z387,Z4478,(R (R Z7778 u31 31) u99 99),Z387⟩,⟨Z1372,(R Z5299 u117 117),Z1372,Z1372⟩,⟨(R Z2318 u61 61),(R Z6316 u31 31),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3505,(R Z6995 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4760 u76 76) u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1726,(R Z5549 u93 93),Z1726,Z1726⟩,⟨Z2585,(R Z6714 u68 68),Z2585,Z2585⟩,⟨Z3716,(R Z7168 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u90 Z908 90),(R Z4881 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1879,(R Z5683 u117 117),Z1879,Z1879⟩,⟨(R u120 Z2857 120),(R (R Z6797 u31 31) u68 68),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3914,(R Z7358 u28 28),Z3914,Z3914⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4348,(R (R Z7625 u104 104) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),Z5220,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2189,(R Z6028 u68 68),Z2189,Z2189⟩,⟨Z3321,Z6904,Z3321,Z3321⟩⟩,⟨⟨(R u14 Z451 14),Z4535,(R (R Z7824 u99 99) u104 104),(R u14 Z451 14)⟩,⟨Z1427,Z5445,Z1427,Z1427⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6408,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3548,(R Z7046 u99 99),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z714 7),(R Z4804 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1756,Z5592,Z1756,Z1756⟩,⟨Z2634,(R Z6732 u68 68),Z2634,Z2634⟩,⟨Z3775,(R Z7217 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5069 u84 84) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1950,Z5720,Z1950,Z1950⟩,⟨(R u57 Z2946 57),(R Z6818 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4008 u76 76),(R Z7442 u116 116),(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4026 u76 76),(R (R Z7459 u31 31) u116 116),(R u1 Z5 1)⟩,⟨Z974,(R Z5094 u84 84),Z974,Z974⟩,⟨(R Z1971 u104 104),Z5730,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2956 121),(R (R Z6829 u28 28) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u14 Z267 14),Z4364,(R Z7634 u31 31),(R u14 Z267 14)⟩,⟨Z1182,(R Z5226 u93 93),Z1182,Z1182⟩,⟨Z2207,Z6049,Z2207,Z2207⟩,⟨Z3337,(R Z6915 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u90 Z486 90),Z4570,(R (R Z7835 u104 104) u116 116),(R u90 Z486 90)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5452,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u126 Z2380 126),Z6440,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3577,Z7054,Z3577,Z3577⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4814 u76 76) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1761,Z5599,Z1761,Z1761⟩,⟨(R (R Z2660 u99 99) u116 116),(R (R Z6739 u31 31) u68 68),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3783,(R (R Z7248 u28 28) u31 31),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4144 u84 84),Z7501,(R u65 Z25 65)⟩,⟨Z1046,(R Z5119 u84 84),Z1046,Z1046⟩,⟨(R u7 Z1997 7),(R Z5775 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),(R (R (R Z6854 u31 31) u68 68) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4408 u93 93) u117 117),(R Z7701 u31 31),(R u71 Z321 71)⟩,⟨(R u120 Z1228 120),Z5248,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2244,Z6156,Z2244,Z2244⟩,⟨Z3386,Z6940,Z3386,Z3386⟩⟩,⟨⟨(R Z543 u76 76),Z4628,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1604 u127 127),(R Z5495 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u112 Z2481 112),(R (R Z6533 u28 28) u31 31),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3633,Z7078,Z3633,Z3633⟩⟩,⟨⟨(R u112 Z794 112),(R Z4838 u76 76),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1823,Z5626,Z1823,Z1823⟩,⟨(R Z2689 u56 56),(R Z6758 u68 68),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3837,(R Z7288 u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4182 u84 84),(R Z7544 u116 116),(R u1 Z41 1)⟩,⟨Z1101,(R Z5143 u84 84),Z1101,Z1101⟩,⟨(R u121 Z2119 121),Z5830,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6872 u68 68) u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4452,(R (R (R Z7752 u28 28) u99 99) u116 116),(R u7 Z338 7)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5271,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u112 Z2274 112),(R Z6256 u28 28),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3454,Z6971,Z3454,Z3454⟩⟩,⟨⟨Z599,(R Z4713 u117 117),Z599,Z599⟩,⟨(R u1 Z1663 1),(R Z5526 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),(R Z6644 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3689,(R (R Z7143 u31 31) u116 116),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z853 65),(R Z4862 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1842,Z5664,Z1842,Z1842⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6782 u68 68),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3876,(R Z7322 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z162,Z4236,(R (R Z7592 u28 28) u104 104),Z162⟩,⟨(R u7 Z1132 7),(R Z5178 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2169,(R Z5984 u68 68),Z2169,Z2169⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6892 u31 31),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4494,(R Z7799 u99 99),(R u65 Z421 65)⟩,⟨Z1379,(R Z5419 u93 93),Z1379,Z1379⟩,⟨Z2332,(R Z6344 u116 116),Z2332,Z2332⟩,⟨Z3519,(R Z7005 u31 31),Z3519,Z3519⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4770 u76 76) u93 93),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1740,(R (R Z5562 u93 93) u117 117),Z1740,Z1740⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6719 u68 68),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3733,(R Z7179 u31 31),Z3733,Z3733⟩⟩,⟨⟨Z922,(R Z4896 u76 76),Z922,Z922⟩,⟨(R Z1920 u117 117),(R Z5698 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6806 u68 68),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨(R (R Z3980 u76 76) u84 84),(R Z7386 u116 116),(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4031 u76 76),(R (R Z7472 u99 99) u116 116),(R u1 Z13 1)⟩,⟨Z982,(R (R Z5102 u84 84) u93 93),Z982,Z982⟩,⟨Z1975,(R Z5743 u117 117),Z1975,Z1975⟩,⟨(R u121 Z2960 121),(R (R (R Z6839 u28 28) u31 31) u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4380 u93 93),(R Z7644 u28 28),(R Z295 u78 78)⟩,⟨Z1193,(R (R Z5231 u93 93) u117 117),Z1193,Z1193⟩,⟨Z2219,Z6060,Z2219,Z2219⟩,⟨Z3352,Z6921,Z3352,Z3352⟩⟩,⟨⟨Z496,Z4582,Z496,Z496⟩,⟨(R (R Z1473 u31 31) u61 61),Z5462,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u126 Z2391 126),(R Z6456 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3593,(R Z7061 u99 99),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4818 u76 76) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1768,(R Z5604 u117 117),Z1768,Z1768⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6744 u68 68),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3801,(R Z7254 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4152 u84 84),(R Z7512 u28 28),(R u65 Z29 65)⟩,⟨(R Z1072 u117 117),(R Z5125 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2051 u48 48) u56 56),Z5790,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u57 Z3032 57),(R (R Z6858 u68 68) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4427,(R Z7728 u116 116),(R u71 Z326 71)⟩,⟨(R u57 Z1254 57),Z5253,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2251,(R Z6197 u31 31),Z2251,Z2251⟩,⟨Z3422,(R Z6950 u31 31),Z3422,Z3422⟩⟩,⟨⟨Z548,Z4641,Z548,Z548⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z5509 u93 93),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R Z6552 u28 28) u104 104),(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,⟨Z3647,(R Z7097 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z814 1),(R Z4843 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1827,(R Z5639 u117 117),Z1827,Z1827⟩,⟨(R Z2740 u61 61),(R (R Z6762 u68 68) u116 116),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3858,Z7295,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4203,Z7567,(R u65 Z68 65)⟩,⟨Z1108,(R Z5151 u84 84),Z1108,Z1108⟩,⟨(R u121 Z2126 121),(R Z5858 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z6878 u68 68),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4462,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u7 Z342 7)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5280,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2282,Z6280,Z2282,Z2282⟩,⟨Z3471,Z6978,Z3471,Z3471⟩⟩,⟨⟨(R u14 Z606 14),(R (R Z4753 u76 76) u84 84),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u65 Z1695 65),(R Z5534 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2561,Z6664,Z2561,Z2561⟩,⟨Z3696,Z7148,Z3696,Z3696⟩⟩,⟨⟨Z864,(R Z4868 u76 76),Z864,Z864⟩,⟨(R (R (R (R Z1867 u68 68) u99 99) u104 104) u116 116),Z5670,(R (R (R (R Z1867 u68 68) u99 99) u104 104) u116 116),(R (R (R (R Z1867 u68 68) u99 99) u104 104) u116 116)⟩,⟨(R u126 Z2816 126),(R Z6789 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3880,(R Z7327 u104 104),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z194,Z4322,(R Z7596 u28 28),Z194⟩,⟨(R u7 Z1145 7),(R Z5185 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,(R Z6000 u68 68),Z2177,Z2177⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R Z6896 u104 104),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4500 u117 117),(R Z7808 u104 104),(R u65 Z428 65)⟩,⟨Z1389,Z5431,Z1389,Z1389⟩,⟨Z2344,(R Z6364 u28 28),Z2344,Z2344⟩,⟨Z3528,(R Z7034 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u14 Z675 14),(R Z4774 u76 76),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1746,(R Z5575 u93 93),Z1746,Z1746⟩,⟨Z2613,(R Z6723 u68 68),Z2613,Z2613⟩,⟨Z3739,(R Z7193 u31 31),Z3739,Z3739⟩⟩,⟨⟨Z941,(R Z5060 u84 84),Z941,Z941⟩,⟨Z1924,Z5709,Z1924,Z1924⟩,⟨(R u57 Z2935 57),(R Z6810 u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R Z3990 u76 76),Z7407,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4044 u76 76),Z7490,(R u1 Z17 1)⟩,⟨(R Z992 u28 28),(R (R Z5109 u84 84) u93 93),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1984 7),Z5755,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R (R Z6843 u28 28) u68 68) u104 104),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4391 u93 93),(R Z7652 u31 31),(R u7 Z304 7)⟩,⟨(R Z1205 u56 56),Z5237,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2234,(R Z6068 u31 31),Z2234,Z2234⟩,⟨Z3359,Z6926,Z3359,Z3359⟩⟩,⟨⟨Z515,Z4602,Z515,Z515⟩,⟨(R u62 Z1515 62),Z5471,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u63 Z2417 63),(R Z6488 u116 116),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3613,Z7068,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4824 u76 76) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1789,Z5611,Z1789,Z1789⟩,⟨Z2670,(R Z6749 u68 68),Z2670,Z2670⟩,⟨Z3808,(R Z7262 u31 31),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4160 u84 84),(R (R Z7522 u28 28) u31 31),(R u65 Z33 65)⟩,⟨Z1076,(R Z5130 u84 84),Z1076,Z1076⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z5803 u117 117),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u121 Z3047 121),(R (R Z6863 u68 68) u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4434,(R (R Z7737 u28 28) u31 31),(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),Z5259,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2258,Z6224,Z2258,Z2258⟩,⟨Z3428,Z6959,Z3428,Z3428⟩⟩,⟨⟨Z555,(R Z4679 u117 117),Z555,Z555⟩,⟨Z1640,(R Z5513 u93 93),Z1640,Z1640⟩,⟨(R (R u112 (R Z2506 u104 104) 112) u128 128),(R Z6580 u31 31),(R (R u112 (R Z2506 u104 104) 112) u128 128),(R (R u112 (R Z2506 u104 104) 112) u128 128)⟩,⟨Z3663,Z7104,Z3663,Z3663⟩⟩,⟨⟨(R u1 Z827 1),(R Z4849 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1831,Z5653,Z1831,Z1831⟩,⟨(R Z2745 u61 61),(R Z6767 u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3862,Z7301,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z88,Z4212,Z7577,Z88⟩,⟨Z1118,(R Z5157 u84 84),Z1118,Z1118⟩,⟨Z2157,(R Z5956 u68 68),Z2157,Z2157⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z6884,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4471,(R (R Z7769 u31 31) u99 99),(R u71 Z363 71)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5288 u117 117),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2299,Z6304,Z2299,Z2299⟩,⟨Z3500,(R Z6990 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4757 u76 76) u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1720,(R Z5542 u93 93),Z1720,Z1720⟩,⟨Z2576,(R Z6704 u116 116),Z2576,Z2576⟩,⟨Z3712,(R Z7158 u104 104),Z3712,Z3712⟩⟩,⟨⟨Z897,(R Z4874 u76 76),Z897,Z897⟩,⟨Z1871,(R Z5676 u117 117),Z1871,Z1871⟩,⟨Z2837,(R Z6794 u68 68),Z2837,Z2837⟩,⟨Z3885,Z7347,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4336,(R Z7602 u31 31),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),Z5211,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2186 u122 122),(R Z6016 u68 68),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3317,Z6900,Z3317,Z3317⟩⟩,⟨⟨Z440,Z4524,(R (R Z7818 u99 99) u104 104),Z440⟩,⟨Z1393,Z5441,Z1393,Z1393⟩,⟨Z2348,(R Z6396 u116 116),Z2348,Z2348⟩,⟨Z3545,Z7042,Z3545,Z3545⟩⟩,⟨⟨Z705,(R Z4782 u76 76),Z705,Z705⟩,⟨Z1753,Z5588,Z1753,Z1753⟩,⟨Z2629,(R Z6728 u68 68),Z2629,Z2629⟩,⟨Z3756,Z7211,Z3756,Z3756⟩⟩,⟨⟨Z961,(R Z5065 u84 84),Z961,Z961⟩,⟨Z1937,Z5715,Z1937,Z1937⟩,⟨(R u57 Z2940 57),(R Z6815 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z3999 u76 76),Z7419,(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4138 u84 84),Z7497,(R u65 Z21 65)⟩,⟨Z1032,(R Z5115 u84 84),Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z5762,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3018,(R (R Z6848 u31 31) u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z317 7),(R Z4403 u93 93),(R Z7665 u116 116),(R u7 Z317 7)⟩,⟨(R u120 Z1217 120),Z5242,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2239 u99 99),Z6108,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3380,Z6934,Z3380,Z3380⟩⟩,⟨⟨Z535,(R Z4608 u117 117),Z535,Z535⟩,⟨(R Z1600 u93 93),Z5479,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u112 Z2431 112),Z6512,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3617,(R Z7072 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u14 Z761 14),(R Z4829 u76 76),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1819,Z5619,Z1819,Z1819⟩,⟨Z2680,(R (R Z6754 u28 28) u68 68),Z2680,Z2680⟩,⟨Z3825,Z7268,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4172 u84 84),(R Z7535 u31 31),(R u1 Z37 1)⟩,⟨Z1088,(R Z5136 u84 84),Z1088,Z1088⟩,⟨(R u57 Z2095 57),(R Z5812 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3060 121),(R (R (R Z6867 u68 68) u99 99) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z334,Z4446,(R Z7742 u28 28),Z334⟩,⟨(R u90 Z1322 90),(R Z5264 u117 117),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u112 Z2269 112),Z6244,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3443,(R Z6964 u99 99),Z3443,Z3443⟩⟩,⟨⟨Z564,(R Z4695 u117 117),Z564,Z564⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5521 u93 93),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u57 Z2518 57),(R Z6600 u31 31),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3672,Z7124,Z3672,Z3672⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4855 u76 76) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1835,Z5658,Z1835,Z1835⟩,⟨(R u62 Z2781 62),(R (R Z6772 u68 68) u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3868,Z7309,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4223,(R (R Z7588 u28 28) u31 31),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5166 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2162,(R Z5969 u68 68),Z2162,Z2162⟩,⟨(R u62 Z3190 62),Z6888,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4482,(R (R (R Z7780 u31 31) u99 99) u116 116),(R u1 Z389 1)⟩,⟨Z1373,Z5301,Z1373,Z1373⟩,⟨(R Z2319 u61 61),(R Z6324 u99 99),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3506,(R (R Z6996 u28 28) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4762 u76 76) u84 84),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1729,(R Z5554 u93 93),Z1729,Z1729⟩,⟨Z2586,(R Z6715 u68 68),Z2586,Z2586⟩,⟨Z3719,(R Z7170 u116 116),Z3719,Z3719⟩⟩,⟨⟨(R u90 Z910 90),(R Z4889 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1893,Z5685,Z1893,Z1893⟩,⟨(R u120 Z2858 120),(R Z6802 u68 68),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3966,(R Z7359 u28 28),Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4351,(R Z7628 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5222 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2194,Z6029,Z2194,Z2194⟩,⟨Z3322,(R Z6907 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u14 Z453 14),(R Z4539 u117 117),(R (R (R Z7825 u99 99) u104 104) u116 116),(R u14 Z453 14)⟩,⟨(R u90 Z1433 90),Z5446,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2365 62),(R Z6412 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3550,Z7047,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z716 7),(R Z4805 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1757,Z5593,Z1757,Z1757⟩,⟨Z2635,(R Z6733 u68 68),Z2635,Z2635⟩,⟨Z3776,(R Z7218 u31 31),Z3776,Z3776⟩⟩,⟨⟨(R Z968 u84 84),(R Z5071 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1956,(R Z5721 u117 117),Z1956,Z1956⟩,⟨(R u57 Z2947 57),(R (R Z6819 u28 28) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4010 u76 76),(R Z7449 u28 28),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4027 u76 76),(R Z7461 u99 99),(R u1 Z6 1)⟩,⟨Z976,(R Z5096 u84 84),Z976,Z976⟩,⟨(R Z1972 u104 104),Z5738,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2957 121),(R (R Z6830 u31 31) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z270,(R Z4371 u93 93),Z7639,Z270⟩,⟨Z1183,(R Z5227 u93 93),Z1183,Z1183⟩,⟨Z2209,Z6052,Z2209,Z2209⟩,⟨Z3339,Z6918,Z3339,Z3339⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4571,(R (R Z7844 u104 104) u116 116),(R (R Z488 u76 76) u78 78)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5454,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u126 Z2382 126),(R Z6444 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3579,Z7055,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4815 u76 76) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1762,Z5600,Z1762,Z1762⟩,⟨(R Z2661 u116 116),(R Z6740 u68 68),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3789,(R (R Z7250 u28 28) u99 99),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4148 u84 84),(R Z7503 u31 31),(R u65 Z26 65)⟩,⟨Z1047,(R Z5121 u84 84),Z1047,Z1047⟩,⟨(R u71 Z2018 71),Z5777,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z6855 u31 31) u68 68),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4415 u93 93),(R (R Z7703 u31 31) u116 116),(R u71 Z322 71)⟩,⟨(R Z1229 u84 84),Z5249,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2245,Z6172,Z2245,Z2245⟩,⟨Z3388,Z6942,Z3388,Z3388⟩⟩,⟨⟨(R Z544 u76 76),Z4631,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5497,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u112 Z2484 112),(R (R Z6536 u28 28) u31 31),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3642,(R Z7080 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u112 Z804 112),(R Z4839 u76 76),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1824,(R Z5628 u117 117),Z1824,Z1824⟩,⟨Z2723,(R (R Z6759 u68 68) u104 104),Z2723,Z2723⟩,⟨Z3840,(R Z7290 u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4184 u84 84),(R (R Z7547 u99 99) u104 104),(R u1 Z42 1)⟩,⟨Z1102,(R (R Z5144 u84 84) u117 117),Z1102,Z1102⟩,⟨(R u121 Z2121 121),(R Z5833 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6874 u68 68) u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4454 u117 117),(R (R Z7753 u28 28) u99 99),(R u7 Z339 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5273 u117 117),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2276,(R Z6260 u31 31),Z2276,Z2276⟩,⟨Z3456,(R Z6972 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u14 Z602 14),(R Z4715 u117 117),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u1 Z1672 1),(R (R Z5528 u93 93) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),(R Z6652 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3690,(R Z7145 u99 99),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z854 65),(R Z4863 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1844,Z5666,Z1844,Z1844⟩,⟨(R u126 (R u120 Z2812 120) 126),(R (R Z6783 u28 28) u68 68),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3877,(R Z7323 u31 31),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z163,(R Z4240 u117 117),(R Z7593 u28 28),Z163⟩,⟨(R u7 Z1135 7),(R (R Z5179 u84 84) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2171,(R Z5988 u68 68),Z2171,Z2171⟩,⟨(R u126 Z3197 126),Z6893,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4495,(R Z7800 u99 99),(R u65 Z422 65)⟩,⟨Z1381,(R Z5423 u93 93),Z1381,Z1381⟩,⟨Z2334,Z6348,Z2334,Z2334⟩,⟨Z3522,(R (R Z7007 u31 31) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u14 Z666 14),(R Z4771 u76 76),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1741,(R Z5564 u93 93),Z1741,Z1741⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6720 u68 68),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3735,Z7189,Z3735,Z3735⟩⟩,⟨⟨Z926,(R (R Z4899 u76 76) u117 117),Z926,Z926⟩,⟨(R Z1921 u117 117),Z5700,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6807 u68 68),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,⟨(R Z3982 u76 76),(R Z7395 u116 116),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4032 u76 76),(R (R Z7481 u104 104) u116 116),(R u1 Z14 1)⟩,⟨Z983,(R (R Z5103 u84 84) u93 93),Z983,Z983⟩,⟨(R Z1976 u104 104),Z5745,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2961 121),(R (R Z6840 u28 28) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z296,(R Z4382 u93 93),(R Z7646 u28 28),Z296⟩,⟨Z1194,(R Z5233 u93 93),Z1194,Z1194⟩,⟨Z2222,(R Z6061 u28 28),Z2222,Z2222⟩,⟨Z3353,(R Z6922 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z499,Z4584,Z499,Z499⟩,⟨(R u62 Z1504 62),Z5464,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2401,(R Z6460 u31 31),Z2401,Z2401⟩,⟨Z3594,Z7062,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4820 u76 76) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1773,Z5606,Z1773,Z1773⟩,⟨(R Z2665 u99 99),(R Z6745 u68 68),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3803,(R (R Z7255 u28 28) u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4154 u84 84),(R Z7513 u31 31),(R u65 Z30 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5127 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2052 u48 48),Z5791,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3033 57),(R Z6859 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4428,(R (R Z7733 u28 28) u31 31),(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5254 u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2252,(R Z6200 u31 31),Z2252,Z2252⟩,⟨Z3424,Z6953,Z3424,Z3424⟩⟩,⟨⟨Z550,Z4644,Z550,Z550⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5510 u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R u112 Z2503 112) u128 128),(R Z6560 u28 28),(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,⟨Z3649,(R Z7100 u99 99),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z817 1),(R Z4844 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1828,Z5641,Z1828,Z1828⟩,⟨(R Z2741 u61 61),(R Z6764 u68 68),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3859,Z7296,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4206,(R Z7568 u28 28),(R u65 Z69 65)⟩,⟨Z1112,(R Z5152 u84 84),Z1112,Z1112⟩,⟨(R u121 Z2128 121),(R Z5864 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z6879 u68 68) u116 116),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4464,(R (R Z7764 u28 28) u116 116),(R u7 Z343 7)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5281 u117 117),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u112 Z2285 112),(R Z6288 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3472,(R Z6980 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u14 Z609 14),(R (R (R Z4754 u76 76) u84 84) u93 93),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u65 Z1703 65),(R Z5536 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2563,Z6672,Z2563,Z2563⟩,⟨Z3707,(R (R Z7153 u99 99) u104 104),Z3707,Z3707⟩⟩,⟨⟨Z877,(R Z4870 u76 76),Z877,Z877⟩,⟨(R (R (R Z1868 u68 68) u99 99) u116 116),Z5672,(R (R (R Z1868 u68 68) u99 99) u116 116),(R (R (R Z1868 u68 68) u99 99) u116 116)⟩,⟨(R u126 Z2818 126),(R Z6790 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3881,Z7332,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4328,(R (R Z7598 u31 31) u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5188 u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2180,(R (R Z6004 u68 68) u99 99),Z2180,Z2180⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6897,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4506,(R Z7809 u104 104),(R u65 Z430 65)⟩,⟨Z1390,Z5433,Z1390,Z1390⟩,⟨Z2345,(R Z6368 u31 31),Z2345,Z2345⟩,⟨Z3530,Z7037,Z3530,Z3530⟩⟩,⟨⟨(R u14 Z676 14),(R Z4775 u76 76),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1749,(R Z5579 u93 93),Z1749,Z1749⟩,⟨Z2619,(R (R Z6724 u68 68) u99 99),Z2619,Z2619⟩,⟨Z3741,Z7198,Z3741,Z3741⟩⟩,⟨⟨Z942,(R Z5061 u84 84),Z942,Z942⟩,⟨Z1925,Z5711,Z1925,Z1925⟩,⟨(R u57 Z2936 57),(R (R Z6811 u68 68) u99 99),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R (R Z3994 u76 76) u93 93),(R Z7409 u116 116),(R (R Z3994 u76 76) u93 93),(R (R Z3994 u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4124 u84 84),(R Z7491 u28 28),(R u1 Z18 1)⟩,⟨(R Z996 u28 28),(R (R Z5110 u84 84) u93 93),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1986 7),Z5756,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6844 u28 28) u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4392 u93 93),(R (R Z7655 u31 31) u104 104),(R u7 Z314 7)⟩,⟨(R Z1207 u56 56),Z5238,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2236 u99 99),Z6080,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3372,Z6928,Z3372,Z3372⟩⟩,⟨⟨Z518,Z4603,Z518,Z518⟩,⟨(R u62 (R u14 Z1516 14) 62),Z5475,(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨(R Z2423 u48 48),Z6492,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3614,Z7069,Z3614,Z3614⟩⟩,⟨⟨Z754,(R Z4826 u76 76),Z754,Z754⟩,⟨Z1790,Z5612,Z1790,Z1790⟩,⟨Z2674,(R Z6751 u68 68),Z2674,Z2674⟩,⟨Z3809,(R Z7265 u99 99),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4168 u84 84),(R Z7528 u28 28),(R u65 Z34 65)⟩,⟨Z1077,(R Z5132 u84 84),Z1077,Z1077⟩,⟨Z2083,Z5805,Z2083,Z2083⟩,⟨(R u121 Z3048 121),(R (R (R Z6864 u68 68) u99 99) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4435,(R (R Z7738 u28 28) u31 31),(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),Z5260,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2262,(R Z6228 u116 116),Z2262,Z2262⟩,⟨Z3430,Z6960,Z3430,Z3430⟩⟩,⟨⟨Z557,(R Z4680 u117 117),Z557,Z557⟩,⟨Z1649,(R Z5515 u93 93),Z1649,Z1649⟩,⟨Z2507,(R (R Z6584 u31 31) u104 104),Z2507,Z2507⟩,⟨Z3665,(R Z7105 u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u1 Z828 1),(R Z4850 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1832,Z5654,Z1832,Z1832⟩,⟨Z2772,(R (R Z6769 u28 28) u68 68),Z2772,Z2772⟩,⟨Z3863,Z7303,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4215,(R Z7578 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1121,(R Z5160 u84 84),Z1121,Z1121⟩,⟨Z2159,(R Z5960 u68 68),Z2159,Z2159⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6885,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4472,(R Z7772 u31 31),(R u71 Z368 71)⟩,⟨Z1369,Z5290,Z1369,Z1369⟩,⟨Z2310,Z6308,Z2310,Z2310⟩,⟨Z3501,(R (R Z6992 u28 28) u31 31),Z3501,Z3501⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4758 u76 76) u84 84),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1723,(R Z5543 u93 93),Z1723,Z1723⟩,⟨Z2581,Z6708,Z2581,Z2581⟩,⟨Z3713,(R Z7161 u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u90 Z899 90),(R Z4877 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1876,Z5678,Z1876,Z1876⟩,⟨(R u63 Z2843 63),(R Z6795 u68 68),(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3886,(R Z7356 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4340,(R (R Z7613 u99 99) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),Z5216,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2187 u122 122),(R Z6020 u68 68),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3318,Z6901,Z3318,Z3318⟩⟩,⟨⟨(R u14 Z441 14),Z4531,(R Z7820 u99 99),(R u14 Z441 14)⟩,⟨(R u90 Z1421 90),Z5443,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 Z2354 62),Z6400,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3546,(R Z7043 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z707 7),(R Z4801 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1754,Z5589,Z1754,Z1754⟩,⟨Z2632,(R (R Z6729 u68 68) u116 116),Z2632,Z2632⟩,⟨Z3757,(R Z7213 u116 116),Z3757,Z3757⟩⟩,⟨⟨(R Z964 u84 84),(R Z5067 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1939,Z5717,Z1939,Z1939⟩,⟨(R u57 Z2941 57),(R (R Z6816 u68 68) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4002 u76 76),Z7420,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4139 u84 84),Z7498,(R u65 Z22 65)⟩,⟨Z1038,(R Z5116 u84 84),Z1038,Z1038⟩,⟨(R u7 Z1993 7),(R Z5764 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R (R Z6849 u31 31) u68 68) u99 99),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4404 u93 93),(R Z7672 u99 99),(R u71 Z318 71)⟩,⟨Z1222,(R Z5243 u117 117),Z1222,Z1222⟩,⟨(R Z2240 u99 99),Z6112,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3382,(R Z6936 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z538,Z4614,Z538,Z538⟩,⟨(R (R Z1601 u93 93) u127 127),Z5482,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u112 Z2432 112),(R Z6516 u104 104),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3618,(R Z7073 u31 31),Z3618,Z3618⟩⟩,⟨⟨(R u14 Z770 14),(R Z4832 u76 76),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1820,Z5620,Z1820,Z1820⟩,⟨Z2681,(R (R Z6755 u31 31) u68 68),Z2681,Z2681⟩,⟨Z3830,(R (R Z7273 u99 99) u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4174 u84 84) u117 117),(R (R Z7537 u31 31) u116 116),(R u1 Z38 1)⟩,⟨Z1097,(R Z5138 u84 84),Z1097,Z1097⟩,⟨(R u121 Z2112 121),Z5823,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3069 u127 127),(R (R Z6868 u68 68) u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4447,(R (R Z7743 u28 28) u104 104),(R u7 Z335 7)⟩,⟨(R u90 Z1328 90),Z5266,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2270,Z6245,Z2270,Z2270⟩,⟨Z3446,Z6965,Z3446,Z3446⟩⟩,⟨⟨(R Z569 u28 28),(R Z4696 u117 117),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5522 u93 93),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2535 121),Z6620,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3674,(R Z7126 u116 116),Z3674,Z3674⟩⟩,⟨⟨(R u65 Z847 65),(R Z4857 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1836,(R Z5659 u117 117),Z1836,Z1836⟩,⟨(R u62 Z2789 62),(R Z6779 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3873,(R Z7311 u31 31),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4224,(R Z7589 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5167 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2164,(R Z5972 u68 68),Z2164,Z2164⟩,⟨(R u62 Z3191 62),Z6889,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4484,(R (R Z7792 u31 31) u116 116),(R u1 Z398 1)⟩,⟨Z1375,(R Z5303 u117 117),Z1375,Z1375⟩,⟨(R Z2320 u61 61),Z6328,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3508,(R Z6998 u28 28),Z3508,Z3508⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4763 u76 76) u84 84),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1732,(R Z5557 u93 93),Z1732,Z1732⟩,⟨Z2596,(R Z6716 u68 68),Z2596,Z2596⟩,⟨Z3722,Z7174,Z3722,Z3722⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4890 u76 76) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1897,Z5693,Z1897,Z1897⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6803 u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R (R Z3977 u76 76) u84 84),(R Z7366 u31 31),(R (R Z3977 u76 76) u84 84),(R (R Z3977 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨Z247,Z4352,(R Z7630 u116 116),Z247⟩,⟨(R u71 Z1172 71),(R Z5223 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2196,Z6032,Z2196,Z2196⟩,⟨Z3323,Z6909,Z3323,Z3323⟩⟩,⟨⟨(R u14 Z458 14),(R Z4540 u117 117),(R (R Z7828 u99 99) u116 116),(R u14 Z458 14)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5448,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6416 u31 31),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3572,(R Z7048 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4809 u76 76) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,(R Z5594 u117 117),Z1758,Z1758⟩,⟨Z2637,(R Z6735 u68 68),Z2637,Z2637⟩,⟨Z3778,Z7223,Z3778,Z3778⟩⟩,⟨⟨Z969,(R Z5090 u84 84),Z969,Z969⟩,⟨Z1957,Z5723,Z1957,Z1957⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z6820 u31 31) u68 68),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R Z4014 u76 76),(R Z7450 u28 28),(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4028 u76 76),(R Z7463 u104 104),(R u1 Z7 1)⟩,⟨Z977,(R (R Z5098 u84 84) u117 117),Z977,Z977⟩,⟨(R Z1973 u104 104),(R Z5739 u117 117),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2958 121),(R Z6835 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z289,(R Z4372 u93 93),(R Z7641 u116 116),Z289⟩,⟨Z1184,(R Z5229 u93 93),Z1184,Z1184⟩,⟨Z2210,Z6056,Z2210,Z2210⟩,⟨Z3341,Z6919,Z3341,Z3341⟩⟩,⟨⟨Z493,(R Z4575 u117 117),(R (R Z7846 u104 104) u116 116),Z493⟩,⟨(R (R Z1471 u31 31) u61 61),Z5456,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6448,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3589,Z7056,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4816 u76 76) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1763,Z5602,Z1763,Z1763⟩,⟨(R (R Z2662 u99 99) u116 116),(R (R Z6741 u68 68) u99 99),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3792,(R (R Z7252 u28 28) u104 104),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4150 u84 84),Z7508,(R u65 Z27 65)⟩,⟨Z1050,(R Z5122 u84 84),Z1050,Z1050⟩,⟨(R u71 Z2019 71),Z5781,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z6856 u68 68) u99 99),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4416 u93 93),Z7708,(R u71 Z324 71)⟩,⟨Z1235,Z5250,Z1235,Z1235⟩,⟨Z2246,Z6176,Z2246,Z2246⟩,⟨Z3390,(R Z6944 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z545,(R Z4635 u117 117),Z545,Z545⟩,⟨Z1606,Z5501,Z1606,Z1606⟩,⟨(R u112 Z2487 112),(R (R Z6544 u28 28) u99 99),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3644,Z7095,Z3644,Z3644⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z4840 u76 76),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1825,Z5630,Z1825,Z1825⟩,⟨Z2729,(R Z6760 u68 68),Z2729,Z2729⟩,⟨Z3841,Z7293,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4196,(R Z7562 u116 116),(R u65 Z66 65)⟩,⟨Z1103,(R Z5146 u84 84),Z1103,Z1103⟩,⟨(R u121 Z2123 121),(R Z5853 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z6875 u68 68) u104 104),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4455 u117 117),(R (R Z7754 u28 28) u104 104),(R u7 Z340 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5275,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u112 Z2279 112),(R Z6268 u99 99),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3458,(R Z6973 u31 31),Z3458,Z3458⟩⟩,⟨⟨(R u14 Z603 14),(R Z4716 u117 117),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u65 Z1692 65),(R Z5530 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2556 u117 117),(R Z6656 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3691,Z7146,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4864 u76 76) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z5667,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z6784 u31 31) u68 68),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3878,(R Z7325 u99 99),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z164,Z4248,(R Z7594 u28 28),Z164⟩,⟨(R u7 Z1139 7),(R Z5181 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2173,(R (R Z5992 u28 28) u68 68),Z2173,Z2173⟩,⟨(R u126 Z3198 126),(R Z6894 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4496,(R (R Z7801 u99 99) u116 116),(R u65 Z424 65)⟩,⟨Z1384,(R Z5425 u93 93),Z1384,Z1384⟩,⟨Z2336,Z6352,Z2336,Z2336⟩,⟨Z3525,Z7024,Z3525,Z3525⟩⟩,⟨⟨(R u14 Z667 14),(R Z4772 u76 76),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1743,(R Z5572 u93 93),Z1743,Z1743⟩,⟨(R Z2611 u122 122),(R (R Z6721 u28 28) u68 68),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3737,Z7191,Z3737,Z3737⟩⟩,⟨⟨Z938,(R Z5058 u84 84),Z938,Z938⟩,⟨(R Z1922 u117 117),(R Z5703 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R Z6808 u28 28) u68 68),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩,⟨(R Z3983 u76 76),Z7398,(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4036 u76 76) u117 117),(R Z7486 u116 116),(R u1 Z15 1)⟩,⟨Z986,(R (R Z5105 u84 84) u93 93),Z986,Z986⟩,⟨Z1977,(R Z5748 u117 117),Z1977,Z1977⟩,⟨(R u121 Z2962 121),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4384 u93 93),(R (R Z7647 u28 28) u104 104),(R Z297 u78 78)⟩,⟨Z1196,Z5235,Z1196,Z1196⟩,⟨Z2225,(R Z6064 u28 28),Z2225,Z2225⟩,⟨Z3355,(R Z6923 u31 31),Z3355,Z3355⟩⟩,⟨⟨Z503,Z4590,Z503,Z503⟩,⟨(R u62 Z1509 62),Z5465,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u63 Z2413 63),Z6472,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3595,(R Z7063 u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4821 u76 76) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1787,Z5608,Z1787,Z1787⟩,⟨Z2668,(R (R Z6746 u68 68) u116 116),Z2668,Z2668⟩,⟨Z3805,(R (R Z7258 u31 31) u99 99),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4156 u84 84),Z7518,(R u65 Z31 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5128 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2053 u56 56),Z5794,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3034 57),(R Z6860 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4430,(R (R (R Z7734 u28 28) u31 31) u99 99),(R u71 Z328 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5256,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2256,(R Z6208 u99 99),Z2256,Z2256⟩,⟨Z3425,Z6955,Z3425,Z3425⟩⟩,⟨⟨Z551,Z4675,Z551,Z551⟩,⟨Z1637,(R Z5511 u93 93),Z1637,Z1637⟩,⟨(R (R u112 (R Z2504 u104 104) 112) u128 128),(R Z6572 u31 31),(R (R u112 (R Z2504 u104 104) 112) u128 128),(R (R u112 (R Z2504 u104 104) 112) u128 128)⟩,⟨Z3651,Z7101,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4845 u76 76) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1829,Z5645,Z1829,Z1829⟩,⟨(R Z2743 u61 61),(R Z6765 u68 68),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3860,(R Z7298 u31 31),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4208,(R Z7571 u99 99),(R u65 Z70 65)⟩,⟨Z1114,(R (R Z5153 u84 84) u117 117),Z1114,Z1114⟩,⟨Z2131,Z5890,Z2131,Z2131⟩,⟨(R (R Z3120 u122 122) u128 128),(R (R Z6881 u68 68) u116 116),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4469,(R (R Z7766 u28 28) u116 116),(R u7 Z344 7)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5283,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2292 u76 76),Z6292,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3489,(R Z6983 u31 31),Z3489,Z3489⟩⟩,⟨⟨Z625,(R (R Z4755 u76 76) u84 84),Z625,Z625⟩,⟨(R u65 Z1704 65),(R (R Z5538 u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2566,(R Z6680 u104 104),Z2566,Z2566⟩,⟨Z3708,(R Z7154 u99 99),Z3708,Z3708⟩⟩,⟨⟨(R Z885 u26 26),(R Z4871 u76 76),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R (R (R Z1869 u68 68) u99 99) u104 104) u116 116),Z5674,(R (R (R (R Z1869 u68 68) u99 99) u104 104) u116 116),(R (R (R (R Z1869 u68 68) u99 99) u104 104) u116 116)⟩,⟨Z2825,(R (R Z6791 u68 68) u116 116),Z2825,Z2825⟩,⟨Z3882,(R Z7333 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4332,(R Z7599 u31 31),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5208 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2183 u122 122),(R Z6008 u68 68),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z6898,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4508,(R (R Z7810 u104 104) u116 116),(R u65 Z431 65)⟩,⟨Z1391,Z5434,Z1391,Z1391⟩,⟨Z2346,Z6380,Z2346,Z2346⟩,⟨Z3531,Z7038,Z3531,Z3531⟩⟩,⟨⟨(R u14 Z677 14),(R Z4778 u76 76),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1750,(R (R Z5582 u93 93) u117 117),Z1750,Z1750⟩,⟨Z2620,(R Z6725 u68 68),Z2620,Z2620⟩,⟨Z3753,(R Z7200 u116 116),Z3753,Z3753⟩⟩,⟨⟨Z943,(R Z5062 u84 84),Z943,Z943⟩,⟨Z1928,Z5712,Z1928,Z1928⟩,⟨(R u57 Z2937 57),(R (R Z6813 u68 68) u104 104),(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨(R (R Z3996 u76 76) u93 93),Z7412,(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4132 u84 84),(R Z7494 u99 99),(R u65 Z19 65)⟩,⟨Z1023,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1023,Z1023⟩,⟨(R u7 Z1987 7),(R Z5757 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6845 u28 28) u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4399 u93 93),(R Z7659 u31 31),(R u7 Z315 7)⟩,⟨Z1210,Z5239,Z1210,Z1210⟩,⟨(R Z2237 u99 99),Z6092,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3373,Z6932,Z3373,Z3373⟩⟩,⟨⟨Z519,Z4604,Z519,Z519⟩,⟨(R u62 (R u14 Z1520 14) 62),Z5476,(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R u112 Z2428 112),(R Z6500 u31 31),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3615,Z7070,Z3615,Z3615⟩⟩,⟨⟨Z758,(R Z4827 u76 76),Z758,Z758⟩,⟨Z1791,(R Z5613 u117 117),Z1791,Z1791⟩,⟨Z2675,(R Z6752 u68 68),Z2675,Z2675⟩,⟨Z3823,Z7266,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z35,(R Z4170 u84 84),(R (R Z7529 u28 28) u116 116),Z35⟩,⟨Z1079,(R Z5133 u84 84),Z1079,Z1079⟩,⟨(R u57 Z2086 57),(R Z5807 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3058 121),(R (R Z6865 u68 68) u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4436,(R (R (R Z7739 u28 28) u31 31) u116 116),(R u71 Z332 71)⟩,⟨(R u90 Z1316 90),Z5262,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2264 u48 48),Z6236,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3434,(R Z6961 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z559,Z4687,Z559,Z559⟩,⟨(R Z1653 u94 94),(R (R Z5517 u93 93) u117 117),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u57 Z2509 57),(R Z6592 u31 31),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3670,Z7107,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z840 65),(R Z4851 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1833,Z5655,Z1833,Z1833⟩,⟨(R u62 Z2777 62),(R (R Z6770 u31 31) u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3864,(R Z7305 u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4216,Z7584,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1123 u94 94),(R (R Z5161 u84 84) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2160,(R Z5964 u68 68),Z2160,Z2160⟩,⟨(R u62 Z3188 62),Z6886,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4474,(R (R Z7774 u31 31) u116 116),(R (R Z386 u68 68) u104 104)⟩,⟨Z1370,Z5298,Z1370,Z1370⟩,⟨(R Z2316 u61 61),(R Z6312 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3503,(R Z6993 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4759 u76 76) u84 84),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1724,(R Z5545 u93 93),Z1724,Z1724⟩,⟨Z2582,(R Z6713 u68 68),Z2582,Z2582⟩,⟨Z3715,(R (R Z7165 u104 104) u116 116),Z3715,Z3715⟩⟩,⟨⟨(R u90 Z907 90),(R (R Z4879 u76 76) u117 117),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1877,Z5681,Z1877,Z1877⟩,⟨(R Z2848 u56 56),(R (R Z6796 u28 28) u68 68),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R Z3895 u76 76),(R (R Z7357 u28 28) u104 104),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4347,(R Z7614 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5218 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2188 u122 122),(R (R Z6024 u68 68) u116 116),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3319,Z6903,Z3319,Z3319⟩⟩,⟨⟨(R u14 Z447 14),Z4532,(R (R Z7823 u99 99) u104 104),(R u14 Z447 14)⟩,⟨(R u90 Z1424 90),Z5444,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2356 62),Z6404,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3547,(R Z7044 u31 31),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z710 7),(R Z4803 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1755,Z5590,Z1755,Z1755⟩,⟨Z2633,(R Z6731 u68 68),Z2633,Z2633⟩,⟨Z3763,Z7215,Z3763,Z3763⟩⟩,⟨⟨(R Z966 u84 84),(R Z5068 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1949,Z5719,Z1949,Z1949⟩,⟨(R u57 Z2945 57),(R Z6817 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4006 u76 76),(R Z7421 u116 116),(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4140 u84 84),(R Z7499 u116 116),(R u65 Z23 65)⟩,⟨Z1041,(R Z5117 u84 84),Z1041,Z1041⟩,⟨(R u7 Z1995 7),Z5766,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),(R (R Z6850 u31 31) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4406 u93 93) u117 117),(R Z7676 u116 116),(R u71 Z319 71)⟩,⟨(R u120 Z1223 120),Z5245,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2241 u99 99),(R Z6132 u28 28),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3384,(R Z6937 u31 31),Z3384,Z3384⟩⟩,⟨⟨(R Z540 u76 76),Z4616,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5484 u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u112 Z2434 112),Z6524,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3619,(R Z7075 u99 99),Z3619,Z3619⟩⟩,⟨⟨(R u14 Z772 14),(R (R Z4834 u76 76) u117 117),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1821,(R Z5621 u117 117),Z1821,Z1821⟩,⟨Z2682,(R Z6756 u68 68),Z2682,Z2682⟩,⟨Z3833,(R (R Z7276 u99 99) u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4176 u84 84) u117 117),Z7540,(R u1 Z39 1)⟩,⟨Z1098,(R Z5140 u84 84),Z1098,Z1098⟩,⟨(R u121 Z2115 121),(R Z5824 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,(R (R Z6869 u68 68) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z336 7),Z4448,(R (R Z7746 u28 28) u116 116),(R u7 Z336 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5268,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2271,Z6248,Z2271,Z2271⟩,⟨Z3451,Z6968,Z3451,Z3451⟩⟩,⟨⟨(R Z571 u28 28),Z4703,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5523 u93 93),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2541 121),(R Z6632 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3675,(R Z7133 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z849 65),(R Z4859 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1837,Z5661,Z1837,Z1837⟩,⟨(R u62 Z2790 62),(R Z6780 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3874,Z7314,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4232,(R (R Z7590 u28 28) u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1128 u94 94),(R (R Z5168 u84 84) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2166,(R Z5976 u68 68),Z2166,Z2166⟩,⟨(R u62 Z3192 62),Z6890,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4490,(R (R Z7794 u31 31) u116 116),(R u65 Z415 65)⟩,⟨Z1376,Z5305,Z1376,Z1376⟩,⟨(R Z2321 u61 61),(R Z6332 u104 104),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3512,(R (R Z6999 u28 28) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u14 Z656 14),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1734,(R Z5560 u93 93),Z1734,Z1734⟩,⟨Z2605,(R Z6717 u68 68),Z2605,Z2605⟩,⟨Z3725,Z7175,Z3725,Z3725⟩⟩,⟨⟨Z917,(R Z4892 u76 76),Z917,Z917⟩,⟨Z1898,(R Z5694 u117 117),Z1898,Z1898⟩,⟨(R u120 Z2908 120),(R (R Z6804 u68 68) u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨(R (R Z3978 u76 76) u84 84),(R (R Z7378 u99 99) u104 104),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u14 Z262 14),(R Z4356 u117 117),(R Z7632 u116 116),(R u14 Z262 14)⟩,⟨(R u71 Z1174 71),(R Z5224 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2198,Z6040,Z2198,Z2198⟩,⟨Z3326,Z6911,Z3326,Z3326⟩⟩,⟨⟨(R Z464 u26 26),Z4548,(R (R Z7830 u99 99) u116 116),(R Z464 u26 26)⟩,⟨Z1455,Z5449,Z1455,Z1455⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6424 u99 99),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3574,Z7049,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z723 7),(R Z4811 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1759,Z5596,Z1759,Z1759⟩,⟨Z2652,(R Z6737 u68 68),Z2652,Z2652⟩,⟨Z3780,(R Z7225 u116 116),Z3780,Z3780⟩⟩,⟨⟨Z971,(R Z5091 u84 84),Z971,Z971⟩,⟨Z1959,Z5726,Z1959,Z1959⟩,⟨(R u121 Z2954 121),(R Z6823 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4018 u76 76),(R (R Z7451 u28 28) u116 116),(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32231 ok32231)
